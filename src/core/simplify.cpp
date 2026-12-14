#include "keel/core.h"
#include "keel/algo.h"
#include "keel/math.h"
#include "stem/cas/core/simplify.h"

#include "stem/cas/integrate/ratint.h"
#include "stem/cas/linalg/symmatrix.h"
#include "stem/cas/poly/zassenhaus.h"

#include "keel/string.h"
#include "keel/array.h"

#include "cas_internal.h"

using namespace keel;

namespace stem::cas {

namespace {

bool checkSimplifyBudget(const Ctx &c, Budget *budget)
{
    if (!budget)
        return true;
    return budget->step() && budget->record_arena_bytes(c.node_count() * 32);
}

// Compare two valid non-null candidates by (exprCost, leafCount).
Expr pickBest(const Ctx &c, Expr a, Expr b)
{
    if (a.is_null())
        return b;
    if (b.is_null())
        return a;
    if (a == b)
        return a;
    const keel::usize costA = c.expr_cost(a);
    const keel::usize costB = c.expr_cost(b);
    if (costB < costA)
        return b;
    if (costA < costB)
        return a;
    const keel::usize leafA = c.leaf_count(a);
    const keel::usize leafB = c.leaf_count(b);
    if (leafB < leafA)
        return b;
    return a;
}

// Check if `e` has a negative leading coefficient (`-u` or `-k*u` with k > 0),
// returning `true` and setting `posOut = -e` if so.
bool extractNegativeArg(Ctx &c, Expr e, Expr &posOut)
{
    if (e.is_null())
        return false;
    if (c.kind(e) == NodeKind::Number && c.number_value(e).signum() < 0) {
        posOut = c.neg(e);
        return true;
    }
    if (c.kind(e) == NodeKind::Mul && c.child_count(e) >= 2 &&
        c.kind(c.child(e, 0)) == NodeKind::Number &&
        c.number_value(c.child(e, 0)).signum() < 0) {
        posOut = c.neg(e);
        return true;
    }
    return false;
}

enum class SqTrigKind
{
    None,
    Sin2,
    Cos2,
    Sinh2,
    Cosh2,
};

struct SqTrigTerm
{
    SqTrigKind kind = SqTrigKind::None;
    Expr arg;
    Expr cofactor;
    bool exactSq = false;
};

// Check whether a single factor `f` is sin(u)^k, cos(u)^k, sinh(u)^k, or cosh(u)^k
// with integer k >= 2, splitting off fn(u)^2 and returning fn(u)^(k-2) as residual.
bool matchSqTrigFactor(Ctx &c, Expr f, SqTrigKind &kindOut, Expr &argOut,
                       Expr &residualOut, bool &exactSqOut)
{
    if (c.kind(f) != NodeKind::Pow)
        return false;
    const Expr base = c.child(f, 0);
    const Expr exp = c.child(f, 1);
    if (c.kind(base) != NodeKind::Func || c.kind(exp) != NodeKind::Number)
        return false;
    const Rational &re = c.number_value(exp);
    keel::i64 k = 0;
    if (!(re.den() == BigInt(1)) || !detail::fits_i64_into(re.num(), k) || k < 2)
        return false;

    const keel::StringRef fn = c.func_name(base);
    if (fn == "sin") {
        kindOut = SqTrigKind::Sin2;
    } else if (fn == "cos") {
        kindOut = SqTrigKind::Cos2;
    } else if (fn == "sinh") {
        kindOut = SqTrigKind::Sinh2;
    } else if (fn == "cosh") {
        kindOut = SqTrigKind::Cosh2;
    } else {
        return false;
    }
    argOut = c.child(base, 0);
    exactSqOut = (k == 2);
    residualOut = (k == 2) ? c.one() : c.pow(base, c.number(k - 2));
    return true;
}

keel::Array<SqTrigTerm> analyzeSqTrigTerm(Ctx &c, Expr term)
{
    keel::Array<SqTrigTerm> out;
    SqTrigKind k = SqTrigKind::None;
    Expr u;
    Expr residual;
    bool exactSq = false;
    if (matchSqTrigFactor(c, term, k, u, residual, exactSq)) {
        out.push_back(SqTrigTerm{k, u, residual, exactSq});
        return out;
    }
    if (c.kind(term) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(term); ++i) {
            if (matchSqTrigFactor(c, c.child(term, i), k, u, residual, exactSq)) {
                keel::Array<Expr> rest;
                if (residual != c.one())
                    rest.push_back(residual);
                for (keel::usize j = 0; j < c.child_count(term); ++j)
                    if (j != i)
                        rest.push_back(c.child(term, j));
                const Expr cof = rest.empty() ? c.one() : c.mul(rest);
                out.push_back(SqTrigTerm{k, u, cof, exactSq});
            }
        }
    }
    return out;
}

Expr simplifyFuncNode(Ctx &c, Expr e);

// Simplify an Add node using Pythagorean, hyperbolic, and logarithmic rules.
Expr simplifyAddNode(Ctx &c, Expr e)
{
    if (c.kind(e) != NodeKind::Add)
        return e;

    keel::Array<Expr> terms;
    terms.reserve(c.child_count(e));
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        terms.push_back(c.child(e, i));

    bool changed = true;
    while (changed) {
        changed = false;
        const keel::usize n = terms.size();
        keel::Array<keel::Array<SqTrigTerm>> info(n);
        for (keel::usize i = 0; i < n; ++i)
            info[i] = analyzeSqTrigTerm(c, terms[i]);

        // 1a. Exact Pythagorean identity: A*sin(u)^2 + A*cos(u)^2 -> A and
        //     B*cosh(u)^2 - B*sinh(u)^2 -> B (works for any cofactor A, including trig powers).
        for (keel::usize i = 0; i < n && !changed; ++i) {
            for (const SqTrigTerm &ti : info[i]) {
                for (keel::usize j = i + 1; j < n && !changed; ++j) {
                    for (const SqTrigTerm &tj : info[j]) {
                        if (!(ti.arg == tj.arg))
                            continue;
                        const SqTrigTerm *pA = &ti;
                        const SqTrigTerm *pB = &tj;
                        if ((ti.kind == SqTrigKind::Cos2 &&
                             tj.kind == SqTrigKind::Sin2) ||
                            (ti.kind == SqTrigKind::Cosh2 &&
                             tj.kind == SqTrigKind::Sinh2)) {
                            keel::swap(pA, pB);
                        }
                        if (pA->kind == SqTrigKind::Sin2 &&
                            pB->kind == SqTrigKind::Cos2 &&
                            pA->cofactor == pB->cofactor) {
                            terms[i] = pA->cofactor;
                            terms.remove_at(j);
                            changed = true;
                            break;
                        }
                        if (pA->kind == SqTrigKind::Sinh2 &&
                            pB->kind == SqTrigKind::Cosh2 &&
                            pA->cofactor == c.neg(pB->cofactor)) {
                            terms[i] = pB->cofactor;
                            terms.remove_at(j);
                            changed = true;
                            break;
                        }
                    }
                }
                if (changed)
                    break;
            }
        }

        // 2. Complement rules: C - C*sin(u)^2 -> C*cos(u)^2, C - C*cos(u)^2 -> C*sin(u)^2,
        //    C + C*sinh(u)^2 -> C*cosh(u)^2, -C + C*cosh(u)^2 -> C*sinh(u)^2.
        for (keel::usize i = 0; i < n && !changed; ++i) {
            for (const SqTrigTerm &ti : info[i]) {
                const Expr u = ti.arg;
                const Expr cof = ti.cofactor;
                const Expr negCof = c.neg(cof);
                for (keel::usize j = 0; j < n && !changed; ++j) {
                    if (i == j)
                        continue;
                    if (ti.kind == SqTrigKind::Sin2 && terms[j] == negCof) {
                        terms[keel::min(i, j)] = c.mul(
                            {negCof, c.pow(c.func("cos", u), c.number(keel::i64{2}))});
                        terms.remove_at(keel::max(i, j));
                        changed = true;
                    } else if (ti.kind == SqTrigKind::Cos2 && terms[j] == negCof) {
                        terms[keel::min(i, j)] = c.mul(
                            {negCof, c.pow(c.func("sin", u), c.number(keel::i64{2}))});
                        terms.remove_at(keel::max(i, j));
                        changed = true;
                    } else if (ti.kind == SqTrigKind::Sinh2 && terms[j] == cof) {
                        terms[keel::min(i, j)] = c.mul(
                            {cof, c.pow(c.func("cosh", u), c.number(keel::i64{2}))});
                        terms.remove_at(keel::max(i, j));
                        changed = true;
                    } else if (ti.kind == SqTrigKind::Cosh2 && terms[j] == negCof) {
                        terms[keel::min(i, j)] = c.mul(
                            {cof, c.pow(c.func("sinh", u), c.number(keel::i64{2}))});
                        terms.remove_at(keel::max(i, j));
                        changed = true;
                    }
                }
                if (changed)
                    break;
            }
        }

        // 1b. Double-angle cosine/cosh rules for pure degree-2 squares:
        //     B*cos(u)^2 - B*sin(u)^2 -> B*cos(2*u), B*cosh(u)^2 + B*sinh(u)^2 -> B*cosh(2*u).
        for (keel::usize i = 0; i < n && !changed; ++i) {
            for (const SqTrigTerm &ti : info[i]) {
                if (!ti.exactSq)
                    continue;
                for (keel::usize j = i + 1; j < n && !changed; ++j) {
                    for (const SqTrigTerm &tj : info[j]) {
                        if (!tj.exactSq || !(ti.arg == tj.arg))
                            continue;
                        const SqTrigTerm *pA = &ti;
                        const SqTrigTerm *pB = &tj;
                        if ((ti.kind == SqTrigKind::Cos2 &&
                             tj.kind == SqTrigKind::Sin2) ||
                            (ti.kind == SqTrigKind::Cosh2 &&
                             tj.kind == SqTrigKind::Sinh2)) {
                            keel::swap(pA, pB);
                        }
                        if (pA->kind == SqTrigKind::Sin2 &&
                            pB->kind == SqTrigKind::Cos2 &&
                            pA->cofactor == c.neg(pB->cofactor)) {
                            terms[i] = c.mul(
                                {pB->cofactor,
                                 c.func("cos", c.mul({c.number(keel::i64{2}), ti.arg}))});
                            terms.remove_at(j);
                            changed = true;
                            break;
                        }
                        if (pA->kind == SqTrigKind::Sinh2 &&
                            pB->kind == SqTrigKind::Cosh2 &&
                            pA->cofactor == pB->cofactor) {
                            terms[i] = c.mul(
                                {pB->cofactor,
                                 c.func("cosh", c.mul({c.number(keel::i64{2}), ti.arg}))});
                            terms.remove_at(j);
                            changed = true;
                            break;
                        }
                    }
                }
                if (changed)
                    break;
            }
        }

        // 3. Logarithm combination: log(u) + log(v) -> log(simplifyRationalExpr(u*v)),
        //    log(u) - log(v) -> log(simplifyRationalExpr(u/v)) when cost decreases.
        for (keel::usize i = 0; i < terms.size() && !changed; ++i) {
            Expr uLog;
            keel::i32 signI = 0;
            if (c.kind(terms[i]) == NodeKind::Func &&
                c.func_name(terms[i]) == "log") {
                uLog = c.child(terms[i], 0);
                signI = 1;
            } else if (c.kind(terms[i]) == NodeKind::Mul &&
                       c.child_count(terms[i]) == 2 &&
                       c.kind(c.child(terms[i], 0)) == NodeKind::Number &&
                       c.number_value(c.child(terms[i], 0)) ==
                           Rational(keel::i64{-1}) &&
                       c.kind(c.child(terms[i], 1)) == NodeKind::Func &&
                       c.func_name(c.child(terms[i], 1)) == "log") {
                uLog = c.child(c.child(terms[i], 1), 0);
                signI = -1;
            }
            if (signI == 0)
                continue;

            for (keel::usize j = i + 1; j < terms.size() && !changed; ++j) {
                Expr vLog;
                keel::i32 signJ = 0;
                if (c.kind(terms[j]) == NodeKind::Func &&
                    c.func_name(terms[j]) == "log") {
                    vLog = c.child(terms[j], 0);
                    signJ = 1;
                } else if (c.kind(terms[j]) == NodeKind::Mul &&
                           c.child_count(terms[j]) == 2 &&
                           c.kind(c.child(terms[j], 0)) == NodeKind::Number &&
                           c.number_value(c.child(terms[j], 0)) ==
                               Rational(keel::i64{-1}) &&
                           c.kind(c.child(terms[j], 1)) == NodeKind::Func &&
                           c.func_name(c.child(terms[j], 1)) == "log") {
                    vLog = c.child(c.child(terms[j], 1), 0);
                    signJ = -1;
                }
                if (signJ == 0)
                    continue;

                Expr combinedArg;
                keel::i32 outSign = 1;
                if (signI == 1 && signJ == 1) {
                    combinedArg = simplify_rational_expr(c, c.mul({uLog, vLog}));
                } else if (signI == 1 && signJ == -1) {
                    combinedArg = simplify_rational_expr(c, c.div(uLog, vLog));
                } else if (signI == -1 && signJ == 1) {
                    combinedArg = simplify_rational_expr(c, c.div(vLog, uLog));
                } else {
                    combinedArg = simplify_rational_expr(c, c.mul({uLog, vLog}));
                    outSign = -1;
                }
                if (combinedArg.is_null())
                    continue;
                Expr merged = c.func("log", combinedArg);
                Rational r;
                if (detail::eval_exact_into(c, merged, {}, r))
                    merged = c.number(r);
                if (outSign < 0)
                    merged = c.neg(merged);
                const Expr pairSum = c.add({terms[i], terms[j]});
                if (c.expr_cost(merged) <= c.expr_cost(pairSum)) {
                    terms[i] = merged;
                    terms.remove_at(j);
                    changed = true;
                }
            }
        }

        // 4. Error-function complement identities:
        //    k*erf(u) + k*erfc(u) -> k,
        //    k - k*erf(u) -> k*erfc(u),
        //    k - k*erfc(u) -> k*erf(u).
        auto matchErfTerm = [&](Expr t, Expr &coefOut, keel::StringRef &fnOut,
                                Expr &argOut) -> bool {
            if (c.kind(t) == NodeKind::Func &&
                (c.func_name(t) == "erf" || c.func_name(t) == "erfc")) {
                coefOut = c.one();
                fnOut = c.func_name(t);
                argOut = c.child(t, 0);
                return true;
            }
            if (c.kind(t) == NodeKind::Mul) {
                keel::Array<Expr> others;
                keel::StringRef fn;
                Expr arg;
                for (keel::usize k = 0; k < c.child_count(t); ++k) {
                    const Expr ch = c.child(t, k);
                    if (fn.empty() && c.kind(ch) == NodeKind::Func &&
                        (c.func_name(ch) == "erf" || c.func_name(ch) == "erfc")) {
                        fn = c.func_name(ch);
                        arg = c.child(ch, 0);
                    } else {
                        others.push_back(ch);
                    }
                }
                if (!fn.empty() && !others.empty()) {
                    coefOut = others.size() == 1 ? others[0] : c.mul(others);
                    fnOut = fn;
                    argOut = arg;
                    return true;
                }
            }
            return false;
        };
        for (keel::usize i = 0; i < terms.size() && !changed; ++i) {
            Expr coefI, argI;
            keel::StringRef fnI;
            if (!matchErfTerm(terms[i], coefI, fnI, argI))
                continue;
            const Expr negCoefI = c.neg(coefI);
            const keel::StringRef compFn = (fnI == "erf") ? "erfc" : "erf";
            for (keel::usize j = 0; j < terms.size() && !changed; ++j) {
                if (i == j)
                    continue;
                Expr coefJ, argJ;
                keel::StringRef fnJ;
                if (j > i && matchErfTerm(terms[j], coefJ, fnJ, argJ) &&
                    fnJ == compFn && argI == argJ && coefI == coefJ) {
                    terms[i] = coefI;
                    terms.remove_at(j);
                    changed = true;
                    break;
                }
                if (terms[j] == negCoefI) {
                    terms[keel::min(i, j)] =
                        c.mul({negCoefI, c.func(compFn, argI)});
                    terms.remove_at(keel::max(i, j));
                    changed = true;
                    break;
                }
            }
        }

        // 5. Euler dilogarithm reflection identity:
        //    k*dilog(u) + k*dilog(v) -> k*((1/6)*pi^2 - log(u)*log(v)) when u + v == 1.
        auto matchDilogTerm = [&](Expr t, Expr &coefOut, Expr &argOut) -> bool {
            if (c.kind(t) == NodeKind::Func &&
                (c.func_name(t) == "dilog" || c.func_name(t) == "Li2" ||
                 c.func_name(t) == "polylog2")) {
                coefOut = c.one();
                argOut = c.child(t, 0);
                return true;
            }
            if (c.kind(t) == NodeKind::Mul) {
                keel::Array<Expr> others;
                Expr arg;
                bool hasDilog = false;
                for (keel::usize k = 0; k < c.child_count(t); ++k) {
                    const Expr ch = c.child(t, k);
                    if (!hasDilog && c.kind(ch) == NodeKind::Func &&
                        (c.func_name(ch) == "dilog" || c.func_name(ch) == "Li2" ||
                         c.func_name(ch) == "polylog2")) {
                        hasDilog = true;
                        arg = c.child(ch, 0);
                    } else {
                        others.push_back(ch);
                    }
                }
                if (hasDilog && !others.empty()) {
                    coefOut = others.size() == 1 ? others[0] : c.mul(others);
                    argOut = arg;
                    return true;
                }
            }
            return false;
        };
        for (keel::usize i = 0; i < terms.size() && !changed; ++i) {
            Expr coefI, argI;
            if (!matchDilogTerm(terms[i], coefI, argI) || c.is_zero(argI))
                continue;
            for (keel::usize j = i + 1; j < terms.size() && !changed; ++j) {
                Expr coefJ, argJ;
                if (!matchDilogTerm(terms[j], coefJ, argJ) || c.is_zero(argJ) ||
                    !(coefI == coefJ))
                    continue;
                const Expr sumMinus1 = simplify_rational_expr(
                    c, c.add({argI, argJ, c.number(keel::i64{-1})}));
                if (!sumMinus1.is_null() && c.is_zero(sumMinus1)) {
                    const Expr pi2Over6 = c.mul(
                        {c.number(Rational(keel::i64{1}, BigInt(6))),
                         c.pow(c.symbol("pi"), c.number(keel::i64{2}))});
                    const Expr eulerVal = c.add(
                        {pi2Over6,
                         c.neg(c.mul(
                             {c.func("log", argI), c.func("log", argJ)}))});
                    terms[i] = c.mul({coefI, eulerVal});
                    terms.remove_at(j);
                    changed = true;
                    break;
                }
            }
        }

        // 6. Polygamma integer-shift recurrence reduction:
        //    In any Z-coset of digamma or trigamma terms with >= 2 distinct arguments
        //    separated by integers |m| <= 16, shift all arguments down to the minimum
        //    argument v0 of the coset:
        //      digamma(v0 + m)  -> digamma(v0)  + sum_{k=0}^{m-1} (v0 + k)^(-1),
        //      trigamma(v0 + m) -> trigamma(v0) - sum_{k=0}^{m-1} (v0 + k)^(-2).
        auto matchPolygammaTerm = [&](Expr t, Expr &coefOut, keel::StringRef &fnOut,
                                      Expr &argOut) -> bool {
            if (c.kind(t) == NodeKind::Func &&
                (c.func_name(t) == "digamma" || c.func_name(t) == "psi" ||
                 c.func_name(t) == "trigamma")) {
                coefOut = c.one();
                fnOut = (c.func_name(t) == "psi") ? keel::StringRef("digamma") : c.func_name(t);
                argOut = c.child(t, 0);
                return true;
            }
            if (c.kind(t) == NodeKind::Mul) {
                keel::Array<Expr> others;
                keel::StringRef fn;
                Expr arg;
                for (keel::usize k = 0; k < c.child_count(t); ++k) {
                    const Expr ch = c.child(t, k);
                    if (fn.empty() && c.kind(ch) == NodeKind::Func &&
                        (c.func_name(ch) == "digamma" || c.func_name(ch) == "psi" ||
                         c.func_name(ch) == "trigamma")) {
                        fn = (c.func_name(ch) == "psi") ? keel::StringRef("digamma") : c.func_name(ch);
                        arg = c.child(ch, 0);
                    } else {
                        others.push_back(ch);
                    }
                }
                if (!fn.empty() && !others.empty()) {
                    coefOut = others.size() == 1 ? others[0] : c.mul(others);
                    fnOut = fn;
                    argOut = arg;
                    return true;
                }
            }
            return false;
        };
        for (keel::usize i = 0; i < terms.size() && !changed; ++i) {
            Expr coefI, argI;
            keel::StringRef fnI;
            if (!matchPolygammaTerm(terms[i], coefI, fnI, argI))
                continue;
            struct CosetMember {
                keel::usize termIdx;
                Expr coef;
                Expr arg;
                keel::i64 offset; // arg - argI
            };
            keel::Array<CosetMember> coset;
            coset.push_back({i, coefI, argI, 0});
            keel::i64 minOff = 0;
            keel::i64 maxOff = 0;
            Expr minArg = argI;
            bool hasDistinctShift = false;
            for (keel::usize j = i + 1; j < terms.size(); ++j) {
                Expr coefJ, argJ;
                keel::StringRef fnJ;
                if (!matchPolygammaTerm(terms[j], coefJ, fnJ, argJ) ||
                    fnJ != fnI)
                    continue;
                const Expr diffJI =
                    simplify_rational_expr(c, c.add({argJ, c.neg(argI)}));
                keel::i64 m = 0;
                if (!diffJI.is_null() && c.kind(diffJI) == NodeKind::Number &&
                    c.number_value(diffJI).den() == BigInt(1) &&
                    detail::fits_i64_into(c.number_value(diffJI).num(), m) &&
                    keel::abs(m) <= 16) {
                    coset.push_back({j, coefJ, argJ, m});
                    if (m != 0)
                        hasDistinctShift = true;
                    if (m < minOff) {
                        minOff = m;
                        minArg = argJ;
                    }
                    if (m > maxOff)
                        maxOff = m;
                }
            }
            if (hasDistinctShift && (maxOff - minOff) <= 16) {
                keel::Array<Expr> totalCoefTerms;
                keel::Array<Expr> rationalTailTerms;
                for (const auto &cm : coset) {
                    totalCoefTerms.push_back(cm.coef);
                    const keel::i64 shift = cm.offset - minOff;
                    if (shift > 0) {
                        keel::Array<Expr> stepTerms;
                        for (keel::i64 r = 0; r < shift; ++r) {
                            const Expr denomBase =
                                r == 0 ? minArg
                                       : simplify_rational_expr(
                                             c, c.add({minArg, c.number(r)}));
                            const Expr step =
                                (fnI == "digamma")
                                    ? c.pow(denomBase, c.number(keel::i64{-1}))
                                    : c.neg(c.pow(denomBase,
                                                  c.number(keel::i64{-2})));
                            stepTerms.push_back(step);
                        }
                        const Expr sumSteps = stepTerms.size() == 1
                                                  ? stepTerms[0]
                                                  : c.add(stepTerms);
                        rationalTailTerms.push_back(c.mul({cm.coef, sumSteps}));
                    }
                }
                Expr combinedCoef =
                    simplify_rational_expr(c, c.add(totalCoefTerms));
                if (combinedCoef.is_null())
                    combinedCoef = c.add(totalCoefTerms);
                keel::Array<Expr> replacementTerms;
                if (!c.is_zero(combinedCoef)) {
                    replacementTerms.push_back(
                        c.mul({combinedCoef, c.func(fnI, minArg)}));
                }
                for (const Expr &rt : rationalTailTerms)
                    replacementTerms.push_back(rt);
                terms[coset[0].termIdx] =
                    replacementTerms.empty() ? c.zero() : c.add(replacementTerms);
                for (keel::usize idx = coset.size() - 1; idx >= 1; --idx) {
                    terms.remove_at(coset[idx].termIdx);
                }
                changed = true;
                break;
            }
        }
        if (changed)
            continue;

        // 7. Legendre's complete elliptic integral relation:
        //    ellipticE(m)*ellipticK(1 - m) + ellipticE(1 - m)*ellipticK(m)
        //      - ellipticK(m)*ellipticK(1 - m) -> 1/2*pi
        //    (and for m = 1/2: 2*ellipticE(1/2)*ellipticK(1/2) - ellipticK(1/2)^2 -> 1/2*pi).
        auto matchEllipticPair = [&](Expr t, Expr &coefOut, keel::StringRef &fn1Out,
                                     Expr &arg1Out, keel::StringRef &fn2Out,
                                     Expr &arg2Out) -> bool {
            if (c.kind(t) == NodeKind::Pow &&
                c.kind(c.child(t, 0)) == NodeKind::Func &&
                c.child_count(c.child(t, 0)) == 1 &&
                c.kind(c.child(t, 1)) == NodeKind::Number &&
                c.number_value(c.child(t, 1)) == Rational(keel::i64{2})) {
                const keel::StringRef fn = c.func_name(c.child(t, 0));
                if (fn == "ellipticK" || fn == "ellipticE") {
                    coefOut = c.one();
                    fn1Out = fn;
                    arg1Out = c.child(c.child(t, 0), 0);
                    fn2Out = fn;
                    arg2Out = arg1Out;
                    return true;
                }
            }
            if (c.kind(t) == NodeKind::Mul) {
                keel::Array<keel::Pair<keel::StringRef, Expr>> ellFactors;
                keel::Array<Expr> others;
                for (keel::usize i = 0; i < c.child_count(t); ++i) {
                    const Expr ch = c.child(t, i);
                    if (c.kind(ch) == NodeKind::Func && c.child_count(ch) == 1 &&
                        (c.func_name(ch) == "ellipticK" ||
                         c.func_name(ch) == "ellipticE")) {
                        ellFactors.push_back({c.func_name(ch), c.child(ch, 0)});
                    } else if (c.kind(ch) == NodeKind::Pow &&
                               c.kind(c.child(ch, 0)) == NodeKind::Func &&
                               c.child_count(c.child(ch, 0)) == 1 &&
                               (c.func_name(c.child(ch, 0)) == "ellipticK" ||
                                c.func_name(c.child(ch, 0)) == "ellipticE") &&
                               c.kind(c.child(ch, 1)) == NodeKind::Number &&
                               c.number_value(c.child(ch, 1)) ==
                                   Rational(keel::i64{2})) {
                        const keel::StringRef fn = c.func_name(c.child(ch, 0));
                        const Expr a0 = c.child(c.child(ch, 0), 0);
                        ellFactors.push_back({fn, a0});
                        ellFactors.push_back({fn, a0});
                    } else {
                        others.push_back(ch);
                    }
                }
                if (ellFactors.size() == 2) {
                    coefOut = others.empty()
                                  ? c.one()
                                  : (others.size() == 1 ? others[0] : c.mul(others));
                    fn1Out = ellFactors[0].first;
                    arg1Out = ellFactors[0].second;
                    fn2Out = ellFactors[1].first;
                    arg2Out = ellFactors[1].second;
                    return true;
                }
            }
            return false;
        };

        for (keel::usize i = 0; i < terms.size() && !changed; ++i) {
            Expr cI, a1I, a2I;
            keel::StringRef f1I, f2I;
            if (!matchEllipticPair(terms[i], cI, f1I, a1I, f2I, a2I))
                continue;
            // Normalize so if one is E and one is K, f1I == "ellipticE" and f2I == "ellipticK".
            if (f1I == "ellipticK" && f2I == "ellipticE") {
                keel::swap(f1I, f2I);
                keel::swap(a1I, a2I);
            }
            if (!(f1I == "ellipticE" && f2I == "ellipticK"))
                continue;
            const Expr sumArgs = simplify_rational_expr(
                c, c.add({a1I, a2I, c.number(keel::i64{-1})}));
            if (sumArgs.is_null() || !c.is_zero(sumArgs))
                continue;

            const Expr halfPi = c.mul(
                {c.number(Rational(keel::i64{1}, BigInt(2))), c.symbol("pi")});
            if (a1I == a2I) {
                // Symmetric m = 1/2 case: look for -1/2 * cI * ellipticK(1/2)^2
                for (keel::usize j = 0; j < terms.size(); ++j) {
                    if (j == i)
                        continue;
                    Expr cJ, a1J, a2J;
                    keel::StringRef f1J, f2J;
                    if (!matchEllipticPair(terms[j], cJ, f1J, a1J, f2J, a2J))
                        continue;
                    if (f1J == "ellipticK" && f2J == "ellipticK" &&
                        a1J == a1I && a2J == a1I &&
                        c.is_zero(simplify_rational_expr(
                            c, c.add({cI, c.mul({c.number(2), cJ})})))) {
                        const Expr scale = c.neg(cJ);
                        terms[i] = c.mul({scale, halfPi});
                        terms.remove_at(j);
                        changed = true;
                        break;
                    }
                }
                continue;
            }

            // General m != 1 - m case: look for E(a2I)*K(a1I) with coef cI
            // and K(a1I)*K(a2I) with coef -cI.
            keel::usize idxEK2 = terms.size();
            keel::usize idxKK = terms.size();
            for (keel::usize j = 0; j < terms.size(); ++j) {
                if (j == i)
                    continue;
                Expr cJ, a1J, a2J;
                keel::StringRef f1J, f2J;
                if (!matchEllipticPair(terms[j], cJ, f1J, a1J, f2J, a2J))
                    continue;
                if (f1J == "ellipticK" && f2J == "ellipticE") {
                    keel::swap(f1J, f2J);
                    keel::swap(a1J, a2J);
                }
                if (f1J == "ellipticE" && f2J == "ellipticK" && a1J == a2I &&
                    a2J == a1I &&
                    c.is_zero(simplify_rational_expr(c, c.add({cJ, c.neg(cI)})))) {
                    idxEK2 = j;
                } else if (f1J == "ellipticK" && f2J == "ellipticK" &&
                           ((a1J == a1I && a2J == a2I) ||
                            (a1J == a2I && a2J == a1I)) &&
                           c.is_zero(simplify_rational_expr(c, c.add({cJ, cI})))) {
                    idxKK = j;
                }
            }
            if (idxEK2 < terms.size() && idxKK < terms.size()) {
                terms[i] = c.mul({cI, halfPi});
                const keel::usize hi = keel::max(idxEK2, idxKK);
                const keel::usize lo = keel::min(idxEK2, idxKK);
                terms.remove_at(hi);
                terms.remove_at(lo);
                changed = true;
                break;
            }
        }
    }

    // 7. Bernoulli and Euler polynomial shift identities:
    //    bernoulliB(n, x + 1) - bernoulliB(n, x) -> n * x^(n - 1)
    //    eulerE(n, x + 1) + eulerE(n, x)         -> 2 * x^n
    {
        auto matchBEPoly = [&](Expr t, Expr &coefOut, keel::StringRef &fnOut,
                               Expr &nOut, Expr &xOut) -> bool {
            keel::Array<Expr> facs;
            if (c.kind(t) == NodeKind::Mul) {
                for (keel::usize i = 0; i < c.child_count(t); ++i)
                    facs.push_back(c.child(t, i));
            } else {
                facs.push_back(t);
            }
            Expr fnNode;
            keel::Array<Expr> rest;
            for (const Expr &f : facs) {
                if (fnNode.is_null() && c.kind(f) == NodeKind::Func &&
                    c.child_count(f) == 2 &&
                    (c.func_name(f) == "bernoulliB" ||
                     c.func_name(f) == "eulerE")) {
                    fnNode = f;
                } else {
                    rest.push_back(f);
                }
            }
            if (fnNode.is_null())
                return false;
            coefOut = rest.empty() ? c.one() : c.mul(rest);
            fnOut = c.func_name(fnNode);
            nOut = c.child(fnNode, 0);
            xOut = c.child(fnNode, 1);
            return true;
        };

        bool beChanged = true;
        while (beChanged && terms.size() >= 2) {
            beChanged = false;
            for (keel::usize i = 0; i < terms.size() && !beChanged; ++i) {
                Expr cI, nI, xI;
                keel::StringRef fnI;
                if (!matchBEPoly(terms[i], cI, fnI, nI, xI))
                    continue;
                for (keel::usize j = 0; j < terms.size(); ++j) {
                    if (j == i)
                        continue;
                    Expr cJ, nJ, xJ;
                    keel::StringRef fnJ;
                    if (!matchBEPoly(terms[j], cJ, fnJ, nJ, xJ) ||
                        fnJ != fnI || !(nJ == nI))
                        continue;
                    const Expr xDiff =
                        simplify_rational_expr(c, c.add({xI, c.neg(xJ)}));
                    if (xDiff != c.one())
                        continue;
                    if (fnI == "bernoulliB" &&
                        c.is_zero(simplify_rational_expr(c, c.add({cI, cJ})))) {
                        terms[i] = c.mul({
                            cI, nI,
                            c.pow(xJ, c.add({nI, c.number(keel::i64{-1})}))});
                        terms.remove_at(j);
                        beChanged = true;
                        break;
                    }
                    if (fnI == "eulerE" &&
                        c.is_zero(
                            simplify_rational_expr(c, c.add({cI, c.neg(cJ)})))) {
                        terms[i] =
                            c.mul({c.number(keel::i64{2}), cI, c.pow(xJ, nI)});
                        terms.remove_at(j);
                        beChanged = true;
                        break;
                    }
                }
            }
        }
    }

    // 8. Dirichlet eta - Riemann zeta relation:
    //    dirichletEta(s) = (1 - 2^(1 - s)) * zeta(s) when both appear in a sum.
    {
        bool hasEta = false, hasZeta = false;
        auto scanEtaZeta = [&](auto &self, Expr node) -> void {
            if (node.is_null())
                return;
            if (c.kind(node) == NodeKind::Func && c.child_count(node) == 1) {
                if (c.func_name(node) == "dirichletEta")
                    hasEta = true;
                else if (c.func_name(node) == "zeta")
                    hasZeta = true;
            }
            for (keel::usize i = 0; i < c.child_count(node); ++i)
                self(self, c.child(node, i));
        };
        for (const Expr &t : terms)
            scanEtaZeta(scanEtaZeta, t);
        if (hasEta && hasZeta) {
            auto replaceEta = [&](auto &self, Expr node) -> Expr {
                if (node.is_null())
                    return node;
                if (c.kind(node) == NodeKind::Func &&
                    c.child_count(node) == 1 &&
                    c.func_name(node) == "dirichletEta") {
                    const Expr s = c.child(node, 0);
                    return c.mul({
                        c.add({c.one(),
                               c.neg(c.pow(c.number(2),
                                           c.add({c.one(), c.neg(s)})))}),
                        c.func("zeta", s)});
                }
                if (c.child_count(node) == 0)
                    return node;
                keel::Array<Expr> ch;
                ch.reserve(c.child_count(node));
                for (keel::usize i = 0; i < c.child_count(node); ++i)
                    ch.push_back(self(self, c.child(node, i)));
                if (c.kind(node) == NodeKind::Add)
                    return c.add(ch);
                if (c.kind(node) == NodeKind::Mul)
                    return c.mul(ch);
                if (c.kind(node) == NodeKind::Pow)
                    return c.pow(ch[0], ch[1]);
                return c.func(c.func_name(node), ch);
            };
            const Expr replaced =
                c.expand(replaceEta(replaceEta, c.add(terms)));
            if (!replaced.is_null())
                return replaced;
        }
    }

    // 9. Incomplete gamma identities:
    //    igamma(s, x) + gammainc(s, x)           -> gamma(s)
    //    igamma(s + 1, x) - s * igamma(s, x)     -> x^s * exp(-x)
    //    gammainc(s + 1, x) - s * gammainc(s, x) -> -x^s * exp(-x)
    {
        auto matchIncGamma = [&](Expr t, Expr &coefOut, keel::StringRef &fnOut,
                                 Expr &sOut, Expr &xOut) -> bool {
            keel::Array<Expr> facs;
            if (c.kind(t) == NodeKind::Mul) {
                for (keel::usize i = 0; i < c.child_count(t); ++i)
                    facs.push_back(c.child(t, i));
            } else {
                facs.push_back(t);
            }
            Expr fnNode;
            keel::Array<Expr> rest;
            for (const Expr &f : facs) {
                if (fnNode.is_null() && c.kind(f) == NodeKind::Func &&
                    c.child_count(f) == 2 &&
                    (c.func_name(f) == "igamma" ||
                     c.func_name(f) == "gammainc")) {
                    fnNode = f;
                } else {
                    rest.push_back(f);
                }
            }
            if (fnNode.is_null())
                return false;
            coefOut = rest.empty() ? c.one() : c.mul(rest);
            fnOut = c.func_name(fnNode);
            sOut = c.child(fnNode, 0);
            xOut = c.child(fnNode, 1);
            return true;
        };

        bool igChanged = true;
        while (igChanged && terms.size() >= 2) {
            igChanged = false;
            for (keel::usize i = 0; i < terms.size() && !igChanged; ++i) {
                Expr cI, sI, xI;
                keel::StringRef fnI;
                if (!matchIncGamma(terms[i], cI, fnI, sI, xI))
                    continue;
                for (keel::usize j = 0; j < terms.size(); ++j) {
                    if (j == i)
                        continue;
                    Expr cJ, sJ, xJ;
                    keel::StringRef fnJ;
                    if (!matchIncGamma(terms[j], cJ, fnJ, sJ, xJ) ||
                        !(xJ == xI))
                        continue;
                    // Complementarity: igamma(s, x) + gammainc(s, x) -> gamma(s)
                    if (fnI != fnJ && sI == sJ &&
                        c.is_zero(
                            simplify_rational_expr(c, c.add({cI, c.neg(cJ)})))) {
                        terms[i] = c.mul(
                            {cI, simplifyFuncNode(c, c.func("gamma", sI))});
                        terms.remove_at(j);
                        igChanged = true;
                        break;
                    }
                    // Recurrence: f(s + 1, x) - s * f(s, x) -> +/- x^s * exp(-x)
                    if (fnI == fnJ) {
                        const Expr sDiff =
                            simplify_rational_expr(c, c.add({sI, c.neg(sJ)}));
                        if (sDiff == c.one() &&
                            c.is_zero(simplify_rational_expr(
                                c, c.add({cJ, c.mul({sJ, cI})})))) {
                            const Expr tail = c.mul(
                                {cI, c.pow(xI, sJ),
                                 c.func("exp", c.neg(xI))});
                            terms[i] =
                                (fnI == "igamma") ? tail : c.neg(tail);
                            terms.remove_at(j);
                            igChanged = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    return terms.empty() ? c.zero() : c.add(terms);
}

Expr simplifyFuncNode(Ctx &c, Expr e);

// Simplify a Mul node: exp(u)*exp(v) -> exp(u+v), sin(u)*cos(u)^(-1) -> tan(u),
// sinh(u)*cosh(u)^(-1) -> tanh(u), 2*sin(u)*cos(u) -> sin(2*u), and
// Gamma integer-shift / Euler reflection identities.
Expr simplifyMulNode(Ctx &c, Expr e)
{
    if (c.kind(e) != NodeKind::Mul)
        return e;

    keel::Array<Expr> factors;
    keel::Array<Expr> expArgs;
    for (keel::usize i = 0; i < c.child_count(e); ++i) {
        const Expr ch = c.child(e, i);
        if (c.kind(ch) == NodeKind::Func && c.child_count(ch) == 1 &&
            c.func_name(ch) == "exp") {
            expArgs.push_back(c.child(ch, 0));
        } else if (c.kind(ch) == NodeKind::Pow &&
                   c.kind(c.child(ch, 0)) == NodeKind::Func &&
                   c.child_count(c.child(ch, 0)) == 1 &&
                   c.func_name(c.child(ch, 0)) == "exp") {
            expArgs.push_back(
                c.mul({c.child(ch, 1), c.child(c.child(ch, 0), 0)}));
        } else {
            factors.push_back(ch);
        }
    }
    if (!expArgs.empty()) {
        const Expr sumExp =
            expArgs.size() == 1
                ? expArgs[0]
                : simplify_rational_expr(c, c.add(expArgs));
        Expr expNode = c.func("exp", sumExp);
        Rational r;
        if (detail::eval_exact_into(c, expNode, {}, r))
            expNode = c.number(r);
        factors.push_back(expNode);
    }

    // Check double-angle sine: (2*k) * sin(u) * cos(u) -> k * sin(2*u)
    bool mergedDoubleSin = true;
    while (mergedDoubleSin) {
        mergedDoubleSin = false;
        keel::usize numIdx = factors.size();
        for (keel::usize i = 0; i < factors.size(); ++i) {
            if (c.kind(factors[i]) == NodeKind::Number) {
                const Rational &rv = c.number_value(factors[i]);
                keel::i64 p = 0;
                if (detail::fits_i64_into(rv.num(), p) && p != 0 && p % 2 == 0) {
                    numIdx = i;
                    break;
                }
            }
        }
        if (numIdx < factors.size()) {
            for (keel::usize i = 0; i < factors.size() && !mergedDoubleSin; ++i) {
                if (c.kind(factors[i]) != NodeKind::Func ||
                    c.child_count(factors[i]) != 1 ||
                    c.func_name(factors[i]) != "sin")
                    continue;
                const Expr u = c.child(factors[i], 0);
                for (keel::usize j = 0; j < factors.size() && !mergedDoubleSin; ++j) {
                    if (i == j || c.kind(factors[j]) != NodeKind::Func ||
                        c.child_count(factors[j]) != 1 ||
                        c.func_name(factors[j]) != "cos" ||
                        !(c.child(factors[j], 0) == u))
                        continue;
                    const Rational halfNum =
                        c.number_value(factors[numIdx]) / Rational(keel::i64{2});
                    factors[numIdx] = c.number(halfNum);
                    factors[i] = c.func("sin", c.mul({c.number(keel::i64{2}), u}));
                    factors.remove_at(j);
                    mergedDoubleSin = true;
                }
            }
        }
    }

    // Fold sin(u)^k * cos(u)^(-k) -> tan(u)^k and sinh(u)^k * cosh(u)^(-k) -> tanh(u)^k.
    auto extractTrigPow = [&](Expr f, keel::StringRef &fnOut, Expr &argOut,
                              Rational &expOut) -> bool {
        if (c.kind(f) == NodeKind::Func && c.child_count(f) == 1) {
            fnOut = c.func_name(f);
            argOut = c.child(f, 0);
            expOut = Rational(keel::i64{1});
            return true;
        }
        if (c.kind(f) == NodeKind::Pow &&
            c.kind(c.child(f, 0)) == NodeKind::Func &&
            c.child_count(c.child(f, 0)) == 1 &&
            c.kind(c.child(f, 1)) == NodeKind::Number) {
            fnOut = c.func_name(c.child(f, 0));
            argOut = c.child(c.child(f, 0), 0);
            expOut = c.number_value(c.child(f, 1));
            return true;
        }
        return false;
    };

    bool mergedTan = true;
    while (mergedTan) {
        mergedTan = false;
        for (keel::usize i = 0; i < factors.size() && !mergedTan; ++i) {
            keel::StringRef fnI;
            Expr uI;
            Rational expI;
            if (!extractTrigPow(factors[i], fnI, uI, expI))
                continue;
            if (fnI != "sin" && fnI != "sinh")
                continue;
            const keel::StringRef wantCos = (fnI == "sin") ? "cos" : "cosh";
            const keel::StringRef outTan = (fnI == "sin") ? "tan" : "tanh";
            for (keel::usize j = 0; j < factors.size() && !mergedTan; ++j) {
                if (i == j)
                    continue;
                keel::StringRef fnJ;
                Expr uJ;
                Rational expJ;
                if (!extractTrigPow(factors[j], fnJ, uJ, expJ))
                    continue;
                if (fnJ == wantCos && uI == uJ && expI == -expJ &&
                    expI.signum() > 0) {
                    factors[i] = c.pow(c.func(outTan, uI), c.number(expI));
                    factors.remove_at(j);
                    mergedTan = true;
                }
            }
        }
    }

    // Gamma integer-shift ratio and Euler reflection formula:
    //   1) gamma(u + m) * gamma(u)^(-1) -> prod_{k=0}^{m-1} (u + k)  (|m| <= 12)
    //   2) gamma(u) * gamma(v) where u + v = m in Z (|m - 1| <= 12):
    //        gamma(u) * gamma(1 - u) -> pi * sin(pi * u)^(-1)
    bool mergedGamma = true;
    while (mergedGamma) {
        mergedGamma = false;
        for (keel::usize i = 0; i < factors.size() && !mergedGamma; ++i) {
            keel::StringRef fnI;
            Expr uI;
            Rational expI;
            if (!extractTrigPow(factors[i], fnI, uI, expI) || fnI != "gamma")
                continue;
            const bool isPosUnitI = (expI == Rational(keel::i64{1}));
            const bool isNegUnitI = (expI == Rational(keel::i64{-1}));
            if (!isPosUnitI && !isNegUnitI)
                continue;
            for (keel::usize j = i + 1; j < factors.size() && !mergedGamma; ++j) {
                keel::StringRef fnJ;
                Expr uJ;
                Rational expJ;
                if (!extractTrigPow(factors[j], fnJ, uJ, expJ) || fnJ != "gamma")
                    continue;
                // Case 1: opposite unit exponents -> integer-shift ratio
                if (expI == -expJ) {
                    const Expr numArg = isPosUnitI ? uI : uJ;
                    const Expr denArg = isPosUnitI ? uJ : uI;
                    const Expr diffArgs =
                        simplify_rational_expr(c, c.add({numArg, c.neg(denArg)}));
                    keel::i64 m = 0;
                    if (!diffArgs.is_null() &&
                        c.kind(diffArgs) == NodeKind::Number &&
                        c.number_value(diffArgs).den() == BigInt(1) &&
                        detail::fits_i64_into(c.number_value(diffArgs).num(), m) &&
                        keel::abs(m) <= 12) {
                        keel::Array<Expr> pochFactors;
                        bool okGamma = true;
                        if (m > 0) {
                            for (keel::i64 k = 0; k < m; ++k) {
                                const Expr step =
                                    k == 0 ? denArg
                                           : simplify_rational_expr(
                                                 c, c.add({denArg, c.number(k)}));
                                if (step.is_null()) {
                                    okGamma = false;
                                    break;
                                }
                                pochFactors.push_back(step);
                            }
                        } else if (m < 0) {
                            for (keel::i64 k = 0; k < -m; ++k) {
                                const Expr step =
                                    k == 0 ? numArg
                                           : simplify_rational_expr(
                                                 c, c.add({numArg, c.number(k)}));
                                if (step.is_null() || c.is_zero(step)) {
                                    okGamma = false;
                                    break;
                                }
                                pochFactors.push_back(
                                    c.pow(step, c.number(keel::i64{-1})));
                            }
                        }
                        if (!okGamma)
                            continue;
                        factors[i] = pochFactors.empty() ? c.one()
                                                         : c.mul(pochFactors);
                        factors.remove_at(j);
                        mergedGamma = true;
                        break;
                    }
                }
                // Case 2: equal unit exponents -> Euler reflection when uI + uJ in Z
                if (expI == expJ) {
                    const Expr sumArgs =
                        simplify_rational_expr(c, c.add({uI, uJ}));
                    keel::i64 m = 0;
                    if (!sumArgs.is_null() &&
                        c.kind(sumArgs) == NodeKind::Number &&
                        c.number_value(sumArgs).den() == BigInt(1) &&
                        detail::fits_i64_into(c.number_value(sumArgs).num(), m) &&
                        keel::abs(m - 1) <= 12) {
                        // Choose canonical argument u for sin(pi * u):
                        // if rational, shift into (0, 1); otherwise pick lower-cost arg.
                        Expr uBase = uI;
                        Expr vOther = uJ;
                        if (c.kind(uI) == NodeKind::Number &&
                            c.kind(uJ) == NodeKind::Number) {
                            const Rational &rI = c.number_value(uI);
                            const Rational &rJ = c.number_value(uJ);
                            if (rI.den() == BigInt(1) || rJ.den() == BigInt(1))
                                continue;
                            if (!(rI > Rational(keel::i64{0}) &&
                                  rI < Rational(keel::i64{1})) &&
                                (rJ > Rational(keel::i64{0}) &&
                                 rJ < Rational(keel::i64{1}))) {
                                keel::swap(uBase, vOther);
                            }
                        } else if (c.expr_cost(uJ) < c.expr_cost(uI)) {
                            keel::swap(uBase, vOther);
                        }
                        // Shift uBase by integer if rational outside (0, 1), or shift vOther
                        // relative to (1 - uBase): vOther = (1 - uBase) + (m - 1).
                        const Expr oneMinusU = simplify_rational_expr(
                            c, c.add({c.one(), c.neg(uBase)}));
                        const Expr sinArg = simplify_rational_expr(
                            c, c.mul({c.symbol("pi"), uBase}));
                        const Expr sinVal = simplifyFuncNode(
                            c, c.func("sin", sinArg.is_null()
                                                 ? c.mul({c.symbol("pi"), uBase})
                                                 : sinArg));
                        if (c.is_zero(sinVal))
                            continue;
                        keel::Array<Expr> reflFactors;
                        reflFactors.push_back(c.symbol("pi"));
                        reflFactors.push_back(
                            c.pow(sinVal, c.number(keel::i64{-1})));
                        const keel::i64 shiftM = m - 1;
                        bool okRefl = true;
                        if (shiftM > 0) {
                            for (keel::i64 k = 0; k < shiftM; ++k) {
                                const Expr step = simplify_rational_expr(
                                    c, c.add({oneMinusU, c.number(k)}));
                                if (step.is_null()) {
                                    okRefl = false;
                                    break;
                                }
                                reflFactors.push_back(step);
                            }
                        } else if (shiftM < 0) {
                            for (keel::i64 k = 0; k < -shiftM; ++k) {
                                const Expr step = simplify_rational_expr(
                                    c, c.add({vOther, c.number(k)}));
                                if (step.is_null() || c.is_zero(step)) {
                                    okRefl = false;
                                    break;
                                }
                                reflFactors.push_back(
                                    c.pow(step, c.number(keel::i64{-1})));
                            }
                        }
                        if (!okRefl)
                            continue;
                        const Expr prodRefl = c.mul(reflFactors);
                        if (!isPosUnitI && c.is_zero(prodRefl))
                            continue;
                        factors[i] = isPosUnitI
                                         ? prodRefl
                                         : c.pow(prodRefl,
                                                 c.number(keel::i64{-1}));
                        factors.remove_at(j);
                        mergedGamma = true;
                        break;
                    }
                }
            }
        }
    }

    // Fold abs(u) * sign(u) -> u and abs(u) * sign(-u) -> -u.
    bool mergedAbsSign = true;
    while (mergedAbsSign) {
        mergedAbsSign = false;
        for (keel::usize i = 0; i < factors.size() && !mergedAbsSign; ++i) {
            if (c.kind(factors[i]) != NodeKind::Func ||
                c.child_count(factors[i]) != 1 ||
                c.func_name(factors[i]) != "abs")
                continue;
            const Expr u = c.child(factors[i], 0);
            for (keel::usize j = 0; j < factors.size() && !mergedAbsSign; ++j) {
                if (i == j || c.kind(factors[j]) != NodeKind::Func ||
                    c.child_count(factors[j]) != 1 ||
                    c.func_name(factors[j]) != "sign")
                    continue;
                const Expr v = c.child(factors[j], 0);
                if (u == v || c.neg(u) == v) {
                    factors[i] = (u == v) ? u : c.neg(u);
                    factors.remove_at(j);
                    mergedAbsSign = true;
                }
            }
        }
    }

    return factors.empty() ? c.one() : c.mul(factors);
}

Expr simplifyFuncNode(Ctx &c, Expr e)
{
    if (c.kind(e) != NodeKind::Func)
        return e;
    const keel::StringRef fn = c.func_name(e);

    Rational r;
    if (detail::eval_exact_into(c, e, {}, r))
        return c.number(r);

    if (c.child_count(e) == 4) {
        if (fn == "hypergeom2F1") {
            const Expr a = c.child(e, 0);
            const Expr b = c.child(e, 1);
            const Expr cc = c.child(e, 2);
            const Expr z = c.child(e, 3);
            if (c.is_zero(a) || c.is_zero(b) || c.is_zero(z))
                return c.one();
            if (c.kind(a) == NodeKind::Number ||
                c.kind(b) == NodeKind::Number) {
                const Expr expd = c.expand(e);
                if (!expd.is_null() && !(expd == e))
                    return expd;
            }
            if (a == cc)
                return c.pow(c.add({c.one(), c.neg(z)}), c.neg(b));
            if (b == cc)
                return c.pow(c.add({c.one(), c.neg(z)}), c.neg(a));

            const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
            const Expr mHalf = c.number(Rational(keel::i64{-1}, BigInt(2)));
            const Expr threeHalf =
                c.number(Rational(keel::i64{3}, BigInt(2)));
            const Expr two = c.number(keel::i64{2});
            // hypergeom2F1(1, 1, 2, z) -> -log(1 - z) / z
            if (a == c.one() && b == c.one() && cc == two && !c.is_zero(z)) {
                return c.neg(c.mul({
                    simplifyFuncNode(c,
                                     c.func("log", c.add({c.one(), c.neg(z)}))),
                    c.pow(z, c.number(keel::i64{-1}))}));
            }
            // hypergeom2F1(1/2, 1/2, 1, z) -> 2/pi * ellipticK(z)
            if (a == half && b == half && cc == c.one()) {
                return c.mul({
                    two,
                    c.pow(c.symbol("pi"), c.number(keel::i64{-1})),
                    simplifyFuncNode(c, c.func("ellipticK", z))});
            }
            // hypergeom2F1(-1/2, 1/2, 1, z) or (1/2, -1/2, 1, z) -> 2/pi * ellipticE(z)
            if (((a == mHalf && b == half) || (a == half && b == mHalf)) &&
                cc == c.one()) {
                return c.mul({
                    two,
                    c.pow(c.symbol("pi"), c.number(keel::i64{-1})),
                    simplifyFuncNode(c, c.func("ellipticE", z))});
            }
            // hypergeom2F1(1/2, 1/2, 3/2, z) -> asin(sqrt(z)) / sqrt(z)
            if (a == half && b == half && cc == threeHalf && !c.is_zero(z)) {
                const Expr sqZ = c.pow(z, half);
                return c.mul({
                    simplifyFuncNode(c, c.func("asin", sqZ)),
                    c.pow(z, mHalf)});
            }
            // Gauss's summation theorem at z = 1 when Re(c - a - b) > 0:
            //   2F1(a, b; c; 1) = gamma(c)*gamma(c - a - b) / (gamma(c - a)*gamma(c - b))
            if (z == c.one()) {
                const Expr cab = simplify_rational_expr(
                    c, c.add({cc, c.neg(a), c.neg(b)}));
                if (!cab.is_null() &&
                    ((c.kind(cab) == NodeKind::Number &&
                      c.number_value(cab) > Rational(0)) ||
                     c.is_assumed_positive(cab))) {
                    const Expr ca =
                        simplify_rational_expr(c, c.add({cc, c.neg(a)}));
                    const Expr cb =
                        simplify_rational_expr(c, c.add({cc, c.neg(b)}));
                    const Expr gProd = c.mul({
                        simplifyFuncNode(c, c.func("gamma", cc)),
                        simplifyFuncNode(c, c.func("gamma", cab)),
                        c.pow(simplifyFuncNode(c, c.func("gamma", ca)),
                              c.number(keel::i64{-1})),
                        c.pow(simplifyFuncNode(c, c.func("gamma", cb)),
                              c.number(keel::i64{-1}))});
                    return (c.kind(gProd) == NodeKind::Mul)
                               ? simplifyMulNode(c, gProd)
                               : gProd;
                }
            }
        }
        return e;
    }

    if (c.child_count(e) == 3) {
        if (fn == "hypergeom1F1") {
            const Expr a = c.child(e, 0);
            const Expr b = c.child(e, 1);
            const Expr z = c.child(e, 2);
            if (c.is_zero(a) || c.is_zero(z))
                return c.one();
            if (a == b)
                return simplifyFuncNode(c, c.func("exp", z));
            if (c.kind(a) == NodeKind::Number) {
                const Expr expd = c.expand(e);
                if (!expd.is_null() && !(expd == e))
                    return expd;
            }
            if (a == c.one() && b == c.number(keel::i64{2}) &&
                !c.is_zero(z)) {
                return c.mul({
                    c.add({simplifyFuncNode(c, c.func("exp", z)),
                           c.number(keel::i64{-1})}),
                    c.pow(z, c.number(keel::i64{-1}))});
            }
        }
        return e;
    }

    if (c.child_count(e) == 2) {
        const Expr nArg = c.child(e, 0);
        const Expr xArg = c.child(e, 1);

        if (fn == "legendreP" || fn == "chebyshevT" || fn == "chebyshevU" ||
            fn == "hermiteH" || fn == "laguerreL") {
            if (c.kind(nArg) == NodeKind::Number) {
                const Expr expd = c.expand(e);
                if (!expd.is_null() && !(expd == e))
                    return expd;
            }
            if (fn == "legendreP" && xArg == c.one())
                return c.one();
            if (fn == "chebyshevT") {
                if (xArg == c.one())
                    return c.one();
                if (c.kind(xArg) == NodeKind::Func && c.child_count(xArg) == 1) {
                    const keel::StringRef innerFn = c.func_name(xArg);
                    const Expr innerU = c.child(xArg, 0);
                    if (innerFn == "cos")
                        return simplifyFuncNode(
                            c, c.func("cos", c.mul({nArg, innerU})));
                    if (innerFn == "cosh")
                        return simplifyFuncNode(
                            c, c.func("cosh", c.mul({nArg, innerU})));
                }
            }
            if (fn == "chebyshevU" && xArg == c.one())
                return c.add({nArg, c.one()});
            if (fn == "laguerreL" && c.is_zero(xArg))
                return c.one();
            return e;
        }

        if (fn == "besselj" || fn == "bessely" || fn == "besseli" ||
            fn == "besselk") {
            if (c.is_zero(xArg) && (fn == "besselj" || fn == "besseli")) {
                if (c.is_zero(nArg))
                    return c.one();
                if (c.is_assumed_positive(nArg))
                    return c.zero();
            }
            if (fn == "besselk") {
                if (c.is_assumed_negative(nArg))
                    return c.func("besselk", c.neg(nArg), xArg);
            }
            if (c.kind(nArg) == NodeKind::Number) {
                const Rational &rn = c.number_value(nArg);
                keel::i64 k = 0;
                if (rn.den() == BigInt(1) && detail::fits_i64_into(rn.num(), k) && k < 0) {
                    const keel::i64 absK = -k;
                    if (fn == "besselj" || fn == "bessely") {
                        const Expr posF = c.func(fn, c.number(absK), xArg);
                        return (absK % 2 == 0) ? posF : c.neg(posF);
                    }
                    if (fn == "besseli" || fn == "besselk") {
                        return c.func(fn, c.number(absK), xArg);
                    }
                }
                keel::i64 p = 0;
                if (rn.den() == BigInt(2) && detail::fits_i64_into(rn.num(), p) &&
                    keel::abs(p) <= 9) {
                    // Half-integer order nu = p/2 (odd p = 2*m + 1)
                    const Expr half =
                        c.number(Rational(keel::i64{1}, BigInt(2)));
                    const Expr mHalf =
                        c.number(Rational(keel::i64{-1}, BigInt(2)));
                    const Expr pref = c.mul({
                        c.pow(c.number(2), half),
                        c.pow(c.symbol("pi"), mHalf),
                        c.pow(xArg, mHalf)});
                    const Expr invX = c.pow(xArg, c.number(-1));
                    if (fn == "besselj" || fn == "bessely") {
                        Expr fm1 = (fn == "besselj")
                                       ? c.mul({pref, c.func("cos", xArg)})
                                       : c.mul({pref, c.func("sin", xArg)});
                        Expr f1 = (fn == "besselj")
                                      ? c.mul({pref, c.func("sin", xArg)})
                                      : c.neg(c.mul({pref, c.func("cos", xArg)}));
                        if (p == -1) return fm1;
                        if (p == 1) return f1;
                        if (p > 1) {
                            Expr prev = fm1, cur = f1;
                            for (keel::i64 odd = 1; odd < p; odd += 2) {
                                const Expr next = c.expand(c.add({
                                    c.mul({c.number(odd), invX, cur}),
                                    c.neg(prev)}));
                                prev = cur;
                                cur = next;
                            }
                            return cur;
                        }
                        Expr prev = f1, cur = fm1;
                        for (keel::i64 odd = -1; odd > p; odd -= 2) {
                            const Expr next = c.expand(c.add({
                                c.mul({c.number(odd), invX, cur}),
                                c.neg(prev)}));
                            prev = cur;
                            cur = next;
                        }
                        return cur;
                    }
                    if (fn == "besseli") {
                        Expr fm1 = c.mul({pref, c.func("cosh", xArg)});
                        Expr f1 = c.mul({pref, c.func("sinh", xArg)});
                        if (p == -1) return fm1;
                        if (p == 1) return f1;
                        if (p > 1) {
                            Expr prev = fm1, cur = f1;
                            for (keel::i64 odd = 1; odd < p; odd += 2) {
                                const Expr next = c.expand(c.add({
                                    prev,
                                    c.neg(c.mul({c.number(odd), invX, cur}))}));
                                prev = cur;
                                cur = next;
                            }
                            return cur;
                        }
                        Expr prev = f1, cur = fm1;
                        for (keel::i64 odd = -1; odd > p; odd -= 2) {
                            const Expr next = c.expand(c.add({
                                prev,
                                c.mul({c.number(-odd), invX, cur})}));
                            prev = cur;
                            cur = next;
                        }
                        return cur;
                    }
                    if (fn == "besselk") {
                        const keel::i64 absP = keel::abs(p);
                        const Expr kPref = c.mul({
                            c.pow(c.symbol("pi"), half),
                            c.pow(c.number(2), mHalf),
                            c.pow(xArg, mHalf),
                            c.func("exp", c.neg(xArg))});
                        if (absP == 1)
                            return kPref;
                        Expr prev = kPref, cur = kPref;
                        for (keel::i64 odd = 1; odd < absP; odd += 2) {
                            const Expr next = c.expand(c.add({
                                prev,
                                c.mul({c.number(odd), invX, cur})}));
                            prev = cur;
                            cur = next;
                        }
                        return cur;
                    }
                }
            }
            return e;
        }

        if (fn == "ellipticE") {
            return simplifyFuncNode(c, c.func("ellipticEInc", nArg, xArg));
        }

        if (fn == "ellipticF" || fn == "ellipticEInc") {
            if (c.is_zero(nArg))
                return c.zero();
            if (c.is_zero(xArg))
                return nArg;
            if (fn == "ellipticEInc" && xArg == c.one())
                return simplifyFuncNode(c, c.func("sin", nArg));

            Expr posPhi;
            if (extractNegativeArg(c, nArg, posPhi))
                return c.neg(simplifyFuncNode(c, c.func(fn, posPhi, xArg)));

            // Half-integer multiples of pi: phi = (k/2)*pi -> k * ellipticK(m) / ellipticE(m)
            const Expr piSym = c.symbol("pi");
            Rational piMul;
            bool isRatPi = false;
            if (nArg == piSym) {
                piMul = Rational(keel::i64{1});
                isRatPi = true;
            } else if (c.kind(nArg) == NodeKind::Mul &&
                       c.child_count(nArg) == 2 &&
                       c.kind(c.child(nArg, 0)) == NodeKind::Number &&
                       c.child(nArg, 1) == piSym) {
                piMul = c.number_value(c.child(nArg, 0));
                isRatPi = true;
            }
            if (isRatPi) {
                const Rational twoK = piMul * Rational(keel::i64{2});
                if (twoK.den() == BigInt(1)) {
                    const keel::StringRef compFn =
                        (fn == "ellipticF") ? "ellipticK" : "ellipticE";
                    return c.mul({
                        c.number(twoK),
                        simplifyFuncNode(c, c.func(compFn, xArg))});
                }
            }
            return e;
        }

        if (fn == "ellipticPi") {
            if (c.is_zero(nArg))
                return simplifyFuncNode(c, c.func("ellipticK", xArg));
            if (c.is_zero(xArg)) {
                return c.mul({
                    c.number(Rational(keel::i64{1}, BigInt(2))),
                    c.symbol("pi"),
                    c.pow(c.add({c.one(), c.neg(nArg)}),
                          c.number(Rational(keel::i64{-1}, BigInt(2))))});
            }
            if (nArg == xArg) {
                return c.mul({
                    c.pow(c.add({c.one(), c.neg(xArg)}),
                          c.number(keel::i64{-1})),
                    simplifyFuncNode(c, c.func("ellipticE", xArg))});
            }
            return e;
        }

        if (fn == "bernoulliB" || fn == "eulerE") {
            if (c.kind(nArg) == NodeKind::Number) {
                const Expr expd = c.expand(e);
                if (!expd.is_null() && !(expd == e))
                    return expd;
            }
            if (fn == "bernoulliB" && c.is_zero(xArg))
                return simplifyFuncNode(c, c.func("bernoulliB", nArg));
            return e;
        }

        if (fn == "polylog") {
            if (c.is_zero(xArg))
                return c.zero();
            if (nArg == c.number(keel::i64{2}))
                return simplifyFuncNode(c, c.func("dilog", xArg));
            if (nArg == c.one()) {
                return c.neg(simplifyFuncNode(
                    c, c.func("log", c.add({c.one(), c.neg(xArg)}))));
            }
            if (c.kind(nArg) == NodeKind::Number) {
                const Rational &rn = c.number_value(nArg);
                keel::i64 sInt = 0;
                if (rn.den() == BigInt(1) && detail::fits_i64_into(rn.num(), sInt) &&
                    sInt <= 0 && sInt >= -12) {
                    const keel::i64 m = -sInt;
                    const Expr oneMinusX = c.add({c.one(), c.neg(xArg)});
                    const Expr denPow =
                        c.pow(oneMinusX, c.number(-(m + 1)));
                    if (m == 0)
                        return c.mul({xArg, denPow});
                    keel::Array<BigInt> eul(m,
                                            BigInt(0));
                    eul[0] = BigInt(1);
                    for (keel::i64 i = 2; i <= m; ++i) {
                        for (keel::i64 k = i - 1; k >= 1; --k) {
                            eul[keel::as<keel::usize>(k)] =
                                BigInt(k + 1) *
                                    eul[keel::as<keel::usize>(k)] +
                                BigInt(i - k) *
                                    eul[keel::as<keel::usize>(k - 1)];
                        }
                    }
                    keel::Array<Expr> numTerms;
                    for (keel::i64 k = 0; k < m; ++k) {
                        numTerms.push_back(c.mul({
                            c.number(Rational(
                                eul[keel::as<keel::usize>(k)], BigInt(1))),
                            c.pow(xArg, c.number(m - k))}));
                    }
                    return c.mul({c.add(numTerms), denPow});
                }
            }
            if (xArg == c.one()) {
                if ((c.kind(nArg) == NodeKind::Number &&
                     c.number_value(nArg) > Rational(1)) ||
                    c.is_assumed_positive(
                        c.add({nArg, c.number(keel::i64{-1})}))) {
                    return simplifyFuncNode(c, c.func("zeta", nArg));
                }
            }
            if (xArg == c.number(keel::i64{-1})) {
                if ((c.kind(nArg) == NodeKind::Number &&
                     c.number_value(nArg) > Rational(0)) ||
                    c.is_assumed_positive(nArg)) {
                    return c.neg(
                        simplifyFuncNode(c, c.func("dirichletEta", nArg)));
                }
            }
            return e;
        }

        if (fn == "pochhammer") {
            if (c.is_zero(xArg))
                return c.one();
            if (xArg == c.one())
                return nArg;
            if (c.kind(xArg) == NodeKind::Number) {
                const Expr expd = c.expand(e);
                if (!expd.is_null() && !(expd == e))
                    return expd;
            }
            return e;
        }

        if (fn == "beta") {
            if (c.kind(nArg) == NodeKind::Number &&
                c.kind(xArg) == NodeKind::Number) {
                const Rational &rx = c.number_value(nArg);
                const Rational &ry = c.number_value(xArg);
                if (rx > Rational(0) && ry > Rational(0) &&
                    (rx.den() == BigInt(1) || rx.den() == BigInt(2)) &&
                    (ry.den() == BigInt(1) || ry.den() == BigInt(2))) {
                    const Expr gProd = c.mul({
                        simplifyFuncNode(c, c.func("gamma", nArg)),
                        simplifyFuncNode(c, c.func("gamma", xArg)),
                        c.pow(simplifyFuncNode(
                                  c, c.func("gamma", c.add({nArg, xArg}))),
                              c.number(keel::i64{-1}))});
                    return (c.kind(gProd) == NodeKind::Mul)
                               ? simplifyMulNode(c, gProd)
                               : gProd;
                }
            }
            if (c.kind(nArg) == NodeKind::Number ||
                c.kind(xArg) == NodeKind::Number) {
                const Expr expd = c.expand(e);
                if (!expd.is_null() && !(expd == e))
                    return expd;
            }
            const Expr sumM1 = simplify_rational_expr(
                c, c.add({nArg, xArg, c.number(keel::i64{-1})}));
            if (!sumM1.is_null() && c.is_zero(sumM1)) {
                const Expr sinVal = simplifyFuncNode(
                    c, c.func("sin", c.mul({c.symbol("pi"), nArg})));
                if (!c.is_zero(sinVal)) {
                    return c.mul({
                        c.symbol("pi"),
                        c.pow(sinVal, c.number(keel::i64{-1}))});
                }
            }
            return e;
        }

        if (fn == "igamma" || fn == "gammainc") {
            const bool posS =
                (c.kind(nArg) == NodeKind::Number &&
                 c.number_value(nArg) > Rational(0)) ||
                c.is_assumed_positive(nArg);
            if (c.is_zero(xArg) && posS) {
                return (fn == "gammainc")
                           ? c.zero()
                           : simplifyFuncNode(c, c.func("gamma", nArg));
            }
            if (c.kind(nArg) == NodeKind::Number) {
                const Rational &rn = c.number_value(nArg);
                keel::i64 nInt = 0;
                if (rn.den() == BigInt(1) && detail::fits_i64_into(rn.num(), nInt) &&
                    nInt >= 1 && nInt <= 20) {
                    BigInt nFact(1);
                    for (keel::i64 k = 2; k <= nInt - 1; ++k)
                        nFact = nFact * BigInt(k);
                    keel::Array<Expr> sumTerms;
                    BigInt kFact(1);
                    for (keel::i64 k = 0; k < nInt; ++k) {
                        if (k >= 2)
                            kFact = kFact * BigInt(k);
                        sumTerms.push_back(c.mul({
                            c.number(Rational(nFact, kFact)),
                            c.pow(xArg, c.number(k))}));
                    }
                    const Expr expNegX =
                        simplifyFuncNode(c, c.func("exp", c.neg(xArg)));
                    const Expr igVal = c.mul({c.add(sumTerms), expNegX});
                    if (fn == "igamma")
                        return igVal;
                    return c.add({
                        c.number(Rational(nFact, BigInt(1))),
                        c.neg(igVal)});
                }
                const Expr half =
                    c.number(Rational(keel::i64{1}, BigInt(2)));
                if (nArg == half &&
                    ((c.kind(xArg) == NodeKind::Number &&
                      c.number_value(xArg) >= Rational(0)) ||
                     c.is_assumed_non_negative(xArg))) {
                    const Expr sqPi = c.pow(c.symbol("pi"), half);
                    const Expr sqX = c.pow(xArg, half);
                    return c.mul({
                        sqPi,
                        simplifyFuncNode(
                            c, c.func(fn == "gammainc" ? "erf" : "erfc", sqX))});
                }
            }
            return e;
        }

        if (fn == "hypergeom0F1") {
            if (c.is_zero(xArg))
                return c.one();
            const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
            const Expr mHalf = c.number(Rational(keel::i64{-1}, BigInt(2)));
            const Expr threeHalf =
                c.number(Rational(keel::i64{3}, BigInt(2)));
            const Expr two = c.number(keel::i64{2});
            Expr posX;
            if (extractNegativeArg(c, xArg, posX)) {
                const Expr twoSq = c.mul({two, c.pow(posX, half)});
                if (nArg == half)
                    return simplifyFuncNode(c, c.func("cos", twoSq));
                if (nArg == threeHalf && !c.is_zero(posX)) {
                    return c.mul({
                        simplifyFuncNode(c, c.func("sin", twoSq)),
                        c.pow(two, c.number(keel::i64{-1})),
                        c.pow(posX, mHalf)});
                }
            } else if ((c.kind(xArg) == NodeKind::Number &&
                        c.number_value(xArg) > Rational(0)) ||
                       c.is_assumed_positive(xArg)) {
                const Expr twoSq = c.mul({two, c.pow(xArg, half)});
                if (nArg == half)
                    return simplifyFuncNode(c, c.func("cosh", twoSq));
                if (nArg == threeHalf) {
                    return c.mul({
                        simplifyFuncNode(c, c.func("sinh", twoSq)),
                        c.pow(two, c.number(keel::i64{-1})),
                        c.pow(xArg, mHalf)});
                }
            }
            return e;
        }

        if (fn == "stirlingS1" || fn == "stirlingS2") {
            if (nArg == xArg)
                return c.one();
            const Expr diffNK = simplify_rational_expr(
                c, c.add({nArg, c.neg(xArg)}));
            if (diffNK == c.one()) {
                // s(n, n - 1) = -n*(n - 1)/2,  S(n, n - 1) = n*(n - 1)/2
                const Expr coef = fn == "stirlingS1"
                                      ? c.number(Rational(-1, 2))
                                      : c.number(Rational(1, 2));
                return c.mul({coef, nArg, c.add({nArg, c.number(-1)})});
            }
            if (fn == "stirlingS2" && xArg == c.one() &&
                c.is_assumed_positive(nArg)) {
                return c.one();
            }
            if (fn == "stirlingS2" && xArg == c.number(2) &&
                c.is_assumed_positive(nArg)) {
                // S(n, 2) = 2^(n - 1) - 1 for integer n >= 1
                return c.add({
                    c.pow(c.number(2), c.add({nArg, c.number(-1)})),
                    c.number(-1)});
            }
            return e;
        }
        return e;
    }

    if (c.child_count(e) != 1)
        return e;

    const Expr arg = c.child(e, 0);

    if (fn == "zeta" && c.kind(arg) == NodeKind::Number) {
        const Rational &ra = c.number_value(arg);
        keel::i64 sInt = 0;
        if (ra.den() == BigInt(1) && detail::fits_i64_into(ra.num(), sInt) && sInt >= 2 &&
            (sInt % 2 == 0) && sInt <= 30) {
            Rational b2k;
            if (detail::eval_exact_into(c, c.func("bernoulliB", arg), {}, b2k)) {
                const keel::i64 k = sInt / 2;
                BigInt fact2k(1);
                for (keel::i64 j = 2; j <= sInt; ++j)
                    fact2k = fact2k * BigInt(j);
                const BigInt twoPow = BigInt::pow_u64(
                    BigInt(2), keel::as<keel::usize>(sInt - 1));
                const Rational sign(k % 2 == 1 ? 1 : -1);
                const Rational coef =
                    sign * Rational(twoPow, fact2k) * b2k;
                return c.mul({
                    c.number(coef),
                    c.pow(c.symbol("pi"), c.number(sInt))});
            }
        }
    }

    if (fn == "dirichletEta" && c.kind(arg) == NodeKind::Number) {
        const Rational &ra = c.number_value(arg);
        if (ra == Rational(1))
            return c.func("log", c.number(keel::i64{2}));
        keel::i64 sInt = 0;
        if (ra.den() == BigInt(1) && detail::fits_i64_into(ra.num(), sInt) && sInt >= 2 &&
            sInt <= 30) {
            const BigInt twoPow =
                BigInt::pow_u64(BigInt(2), keel::as<keel::usize>(sInt - 1));
            const Rational etaFactor(twoPow - BigInt(1), twoPow);
            return c.mul({
                c.number(etaFactor),
                simplifyFuncNode(c, c.func("zeta", arg))});
        }
    }

    if (c.is_zero(arg)) {
        if (fn == "ellipticK" || fn == "ellipticE") {
            return c.mul({
                c.number(Rational(keel::i64{1}, BigInt(2))),
                c.symbol("pi")});
        }
        if (fn == "airyAi") {
            return c.mul({
                c.pow(c.number(3), c.number(Rational(-2, BigInt(3)))),
                c.pow(c.func("gamma", c.number(Rational(2, BigInt(3)))),
                      c.number(-1))});
        }
        if (fn == "airyBi") {
            return c.mul({
                c.pow(c.number(3), c.number(Rational(-1, BigInt(6)))),
                c.pow(c.func("gamma", c.number(Rational(2, BigInt(3)))),
                      c.number(-1))});
        }
        if (fn == "airyAiPrime") {
            return c.neg(c.mul({
                c.pow(c.number(3), c.number(Rational(-1, BigInt(3)))),
                c.pow(c.func("gamma", c.number(Rational(1, BigInt(3)))),
                      c.number(-1))}));
        }
        if (fn == "airyBiPrime") {
            return c.mul({
                c.pow(c.number(3), c.number(Rational(1, BigInt(6)))),
                c.pow(c.func("gamma", c.number(Rational(1, BigInt(3)))),
                      c.number(-1))});
        }
    }

    // Canonicalize sqrt(u) -> u^(1/2)
    if (fn == "sqrt") {
        return c.pow(arg, c.number(Rational(keel::i64{1}, BigInt(2))));
    }

    // Canonicalize Li2(u) / polylog2(u) -> dilog(u) and evaluate exact special values.
    if (fn == "Li2" || fn == "polylog2") {
        return simplifyFuncNode(c, c.func("dilog", arg));
    }
    if (fn == "dilog") {
        const Expr pi2 = c.pow(c.symbol("pi"), c.number(keel::i64{2}));
        if (arg == c.one()) {
            return c.mul({c.number(Rational(keel::i64{1}, BigInt(6))), pi2});
        }
        if (arg == c.number(keel::i64{-1})) {
            return c.mul({c.number(Rational(keel::i64{-1}, BigInt(12))), pi2});
        }
        if (arg == c.number(Rational(keel::i64{1}, BigInt(2)))) {
            const Expr log2 = c.func("log", c.number(keel::i64{2}));
            return c.add({c.mul({c.number(Rational(keel::i64{1}, BigInt(12))), pi2}),
                          c.mul({c.number(Rational(keel::i64{-1}, BigInt(2))),
                                 c.pow(log2, c.number(keel::i64{2}))})});
        }
    }

    // Canonicalize loggamma -> lgamma, psi -> digamma, and evaluate exact
    // values of gamma, lgamma, digamma, and trigamma.
    if (fn == "loggamma") {
        return simplifyFuncNode(c, c.func("lgamma", arg));
    }
    if (fn == "psi") {
        return simplifyFuncNode(c, c.func("digamma", arg));
    }
    if (fn == "gamma" && c.kind(arg) == NodeKind::Number) {
        const Rational &ra = c.number_value(arg);
        keel::i64 p = 0;
        if (ra.den() == BigInt(2) && detail::fits_i64_into(ra.num(), p) &&
            keel::abs(p) <= 41) {
            const Expr sqrtPi = c.pow(
                c.symbol("pi"), c.number(Rational(keel::i64{1}, BigInt(2))));
            if (p > 0) {
                const keel::i64 n = (p - 1) / 2;
                BigInt df(1);
                for (keel::i64 k = 1; k <= n; ++k)
                    df = df * BigInt(2 * k - 1);
                const Rational coef(df,
                                    BigInt(1) << keel::as<keel::u64>(n));
                return c.mul({c.number(coef), sqrtPi});
            }
            const keel::i64 n = (1 - p) / 2;
            BigInt df(1);
            for (keel::i64 k = 1; k <= n; ++k)
                df = df * BigInt(2 * k - 1);
            BigInt num = BigInt(1) << keel::as<keel::u64>(n);
            if (n % 2 != 0)
                num = -num;
            return c.mul({c.number(Rational(num, df)), sqrtPi});
        }
    }
    if (fn == "lgamma" && c.kind(arg) == NodeKind::Number) {
        const Rational &ra = c.number_value(arg);
        keel::i64 k = 0;
        if (ra.den() == BigInt(1) && detail::fits_i64_into(ra.num(), k) && k >= 3 &&
            k <= 31) {
            BigInt fact(1);
            for (keel::i64 i = 2; i <= k - 1; ++i)
                fact = fact * BigInt(i);
            return c.func("log", c.number(Rational(fact, BigInt(1))));
        }
        if (ra == Rational(keel::i64{1}, BigInt(2))) {
            return c.mul({c.number(Rational(keel::i64{1}, BigInt(2))),
                          c.func("log", c.symbol("pi"))});
        }
    }
    if (fn == "digamma" && c.kind(arg) == NodeKind::Number) {
        const Rational &ra = c.number_value(arg);
        keel::i64 p = 0, q = 0;
        if (detail::fits_i64_into(ra.num(), p) && detail::fits_i64_into(ra.den(), q) && p > 0 &&
            p <= 80 && (q == 1 || q == 2 || q == 3 || q == 4)) {
            const Expr negEG = c.neg(c.symbol("euler_gamma"));
            const keel::i64 n = (p - 1) / q;
            const keel::i64 rem = p - n * q; // in {1, ..., q}
            Rational harmShift(keel::i64{0});
            for (keel::i64 k = 0; k < n; ++k) {
                harmShift =
                    harmShift + Rational(q, BigInt(rem + k * q));
            }
            keel::Array<Expr> terms{negEG};
            if (!harmShift.is_zero())
                terms.push_back(c.number(harmShift));
            if (q == 2) {
                terms.push_back(c.mul(
                    {c.number(keel::i64{-2}),
                     c.func("log", c.number(keel::i64{2}))}));
            } else if (q == 4) {
                terms.push_back(c.mul(
                    {c.number(keel::i64{-3}),
                     c.func("log", c.number(keel::i64{2}))}));
                const Expr halfPi = c.mul(
                    {c.number(Rational(keel::i64{1}, BigInt(2))),
                     c.symbol("pi")});
                terms.push_back(rem == 1 ? c.neg(halfPi) : halfPi);
            } else if (q == 3) {
                terms.push_back(c.mul(
                    {c.number(Rational(keel::i64{-3}, BigInt(2))),
                     c.func("log", c.number(keel::i64{3}))}));
                const Expr piSqrt3Over6 = c.mul(
                    {c.number(Rational(keel::i64{1}, BigInt(6))),
                     c.pow(c.number(keel::i64{3}),
                           c.number(Rational(keel::i64{1}, BigInt(2)))),
                     c.symbol("pi")});
                terms.push_back(rem == 1 ? c.neg(piSqrt3Over6) : piSqrt3Over6);
            }
            return c.add(terms);
        }
    }
    if (fn == "trigamma" && c.kind(arg) == NodeKind::Number) {
        const Rational &ra = c.number_value(arg);
        keel::i64 p = 0, q = 0;
        if (detail::fits_i64_into(ra.num(), p) && detail::fits_i64_into(ra.den(), q) && p > 0 &&
            p <= 80 && (q == 1 || q == 2)) {
            const Expr pi2 = c.pow(c.symbol("pi"), c.number(keel::i64{2}));
            const keel::i64 n = (p - 1) / q;
            const keel::i64 rem = p - n * q;
            Rational shiftSum(keel::i64{0});
            for (keel::i64 k = 0; k < n; ++k) {
                const keel::i64 denom = rem + k * q;
                shiftSum =
                    shiftSum - Rational(q * q, BigInt(denom * denom));
            }
            const Expr lead =
                (q == 1)
                    ? c.mul({c.number(Rational(keel::i64{1}, BigInt(6))),
                             pi2})
                    : c.mul({c.number(Rational(keel::i64{1}, BigInt(2))),
                             pi2});
            return shiftSum.is_zero()
                       ? lead
                       : c.add({c.number(shiftSum), lead});
        }
    }

    // Assumption-driven abs(u), sign(u), heaviside(u) simplification.
    if (fn == "abs") {
        if (c.is_assumed_non_negative(arg))
            return arg;
        if (c.is_assumed_negative(arg))
            return c.neg(arg);
    }
    if (fn == "sign") {
        if (c.is_zero(arg))
            return c.zero();
        if (c.is_assumed_positive(arg))
            return c.one();
        if (c.is_assumed_negative(arg))
            return c.number(keel::i64{-1});
    }
    if (fn == "heaviside") {
        if (c.is_assumed_positive(arg))
            return c.one();
        if (c.is_assumed_negative(arg))
            return c.zero();
    }

    // Reflection symmetries for negative arguments: sin(-u) -> -sin(u), cos(-u) -> cos(u), etc.
    Expr posArg;
    if (extractNegativeArg(c, arg, posArg)) {
        if (fn == "sin" || fn == "tan" || fn == "cot" || fn == "csc" ||
            fn == "asin" || fn == "atan" || fn == "sinh" || fn == "tanh" ||
            fn == "coth" || fn == "csch" || fn == "asinh" || fn == "atanh" ||
            fn == "erf" || fn == "erfi" || fn == "Si" || fn == "FresnelS" ||
            fn == "FresnelC" || fn == "sign") {
            return c.neg(c.func(fn, posArg));
        }
        if (fn == "cos" || fn == "sec" || fn == "cosh" || fn == "sech" ||
            fn == "abs" || fn == "dirac") {
            return c.func(fn, posArg);
        }
    }

    // Exact special-angle trigonometric values at rational multiples of pi.
    if (fn == "sin" || fn == "cos" || fn == "tan" || fn == "cot" ||
        fn == "sec" || fn == "csc") {
        const Expr piSym = c.symbol("pi");
        Rational piMul;
        bool isRatPi = false;
        if (arg == piSym) {
            piMul = Rational(keel::i64{1});
            isRatPi = true;
        } else if (c.kind(arg) == NodeKind::Mul && c.child_count(arg) == 2 &&
                   c.kind(c.child(arg, 0)) == NodeKind::Number &&
                   c.child(arg, 1) == piSym) {
            piMul = c.number_value(c.child(arg, 0));
            isRatPi = true;
        }
        keel::i64 p = 0, q = 0;
        if (isRatPi && detail::fits_i64_into(piMul.num(), p) && detail::fits_i64_into(piMul.den(), q) &&
            (q == 1 || q == 2 || q == 3 || q == 4 || q == 6)) {
            const keel::i64 twoQ = 2 * q;
            const keel::i64 m = ((p % twoQ) + twoQ) % twoQ;
            const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
            const Expr sqrt3Over2 =
                c.mul({half, c.pow(c.number(keel::i64{3}), half)});
            const Expr invSqrt2 = c.pow(
                c.number(keel::i64{2}),
                c.number(Rational(keel::i64{-1}, BigInt(2))));
            Expr sinVal, cosVal;
            if (q == 4) {
                sinVal = (m == 1 || m == 3) ? invSqrt2 : c.neg(invSqrt2);
                cosVal = (m == 1 || m == 7) ? invSqrt2 : c.neg(invSqrt2);
            } else {
                const keel::i64 n = m * (6 / q);
                switch (n) {
                case 0:
                    sinVal = c.zero();
                    cosVal = c.one();
                    break;
                case 1:
                    sinVal = half;
                    cosVal = sqrt3Over2;
                    break;
                case 2:
                    sinVal = sqrt3Over2;
                    cosVal = half;
                    break;
                case 3:
                    sinVal = c.one();
                    cosVal = c.zero();
                    break;
                case 4:
                    sinVal = sqrt3Over2;
                    cosVal = c.neg(half);
                    break;
                case 5:
                    sinVal = half;
                    cosVal = c.neg(sqrt3Over2);
                    break;
                case 6:
                    sinVal = c.zero();
                    cosVal = c.number(keel::i64{-1});
                    break;
                case 7:
                    sinVal = c.neg(half);
                    cosVal = c.neg(sqrt3Over2);
                    break;
                case 8:
                    sinVal = c.neg(sqrt3Over2);
                    cosVal = c.neg(half);
                    break;
                case 9:
                    sinVal = c.number(keel::i64{-1});
                    cosVal = c.zero();
                    break;
                case 10:
                    sinVal = c.neg(sqrt3Over2);
                    cosVal = half;
                    break;
                case 11:
                    sinVal = c.neg(half);
                    cosVal = sqrt3Over2;
                    break;
                default:
                    break;
                }
            }
            if (!sinVal.is_null() && !cosVal.is_null()) {
                if (fn == "sin")
                    return sinVal;
                if (fn == "cos")
                    return cosVal;
                if (fn == "tan" && !c.is_zero(cosVal))
                    return c.div(sinVal, cosVal);
                if (fn == "cot" && !c.is_zero(sinVal))
                    return c.div(cosVal, sinVal);
                if (fn == "sec" && !c.is_zero(cosVal))
                    return c.pow(cosVal, c.number(keel::i64{-1}));
                if (fn == "csc" && !c.is_zero(sinVal))
                    return c.pow(sinVal, c.number(keel::i64{-1}));
            }
        }
        // Symbolic integer multiples of pi: sin(n*pi) -> 0, tan(n*pi) -> 0,
        // cos(2*n*pi) -> 1, cos(n*pi) -> (-1)^n when n is assumed Integer.
        if (!isRatPi && c.kind(arg) == NodeKind::Mul) {
            keel::Array<Expr> otherFactors;
            bool hasPi = false;
            for (keel::usize i = 0; i < c.child_count(arg); ++i) {
                const Expr ch = c.child(arg, i);
                if (!hasPi && ch == piSym)
                    hasPi = true;
                else
                    otherFactors.push_back(ch);
            }
            if (hasPi && !otherFactors.empty()) {
                const Expr kExpr =
                    otherFactors.size() == 1 ? otherFactors[0] : c.mul(otherFactors);
                if (c.is_assumed_integer(kExpr)) {
                    if (fn == "sin" || fn == "tan")
                        return c.zero();
                    if (fn == "cos" || fn == "sec") {
                        const bool isEven =
                            c.kind(kExpr) == NodeKind::Mul &&
                            c.kind(c.child(kExpr, 0)) == NodeKind::Number &&
                            c.number_value(c.child(kExpr, 0)).den() == BigInt(1) &&
                            (c.number_value(c.child(kExpr, 0)).num() % BigInt(2))
                                .is_zero();
                        if (isEven)
                            return c.one();
                        return c.pow(c.number(keel::i64{-1}), kExpr);
                    }
                }
            }
        }
    }

    // Special values of inverse trigonometric functions.
    if (fn == "asin" || fn == "acos" || fn == "atan" || fn == "acot") {
        const Expr piSym = c.symbol("pi");
        const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
        if (arg == c.one()) {
            if (fn == "asin")
                return c.mul({half, piSym});
            if (fn == "acos")
                return c.zero();
            if (fn == "atan" || fn == "acot")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(4))), piSym});
        }
        if (arg == c.number(keel::i64{-1}) && fn == "acos")
            return piSym;
        if (c.is_zero(arg) && (fn == "acos" || fn == "acot"))
            return c.mul({half, piSym});
        if (arg == half) {
            if (fn == "asin")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(6))), piSym});
            if (fn == "acos")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(3))), piSym});
        }
        if (arg == c.number(Rational(keel::i64{-1}, BigInt(2))) && fn == "acos")
            return c.mul({c.number(Rational(keel::i64{2}, BigInt(3))), piSym});
        const Expr sqrt2 = c.pow(c.number(keel::i64{2}), half);
        const Expr invSqrt2 = c.pow(
            c.number(keel::i64{2}),
            c.number(Rational(keel::i64{-1}, BigInt(2))));
        const Expr halfSqrt2 = c.mul({half, sqrt2});
        if (arg == invSqrt2 || arg == halfSqrt2) {
            if (fn == "asin" || fn == "acos")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(4))), piSym});
        }
        if ((arg == c.neg(invSqrt2) || arg == c.neg(halfSqrt2)) && fn == "acos") {
            return c.mul({c.number(Rational(keel::i64{3}, BigInt(4))), piSym});
        }
        const Expr sqrt3 = c.pow(c.number(keel::i64{3}), half);
        const Expr halfSqrt3 = c.mul({half, sqrt3});
        if (arg == halfSqrt3) {
            if (fn == "asin")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(3))), piSym});
            if (fn == "acos")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(6))), piSym});
        }
        if (arg == c.neg(halfSqrt3) && fn == "acos") {
            return c.mul({c.number(Rational(keel::i64{5}, BigInt(6))), piSym});
        }
        const Expr invSqrt3 = c.pow(
            c.number(keel::i64{3}),
            c.number(Rational(keel::i64{-1}, BigInt(2))));
        if (arg == sqrt3) {
            if (fn == "atan")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(3))), piSym});
            if (fn == "acot")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(6))), piSym});
        }
        if (arg == invSqrt3 ||
            arg == c.mul({c.number(Rational(keel::i64{1}, BigInt(3))), sqrt3})) {
            if (fn == "atan")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(6))), piSym});
            if (fn == "acot")
                return c.mul({c.number(Rational(keel::i64{1}, BigInt(3))), piSym});
        }
    }

    // Inverse function compositions
    if (c.kind(arg) == NodeKind::Func && c.child_count(arg) == 1) {
        const keel::StringRef innerFn = c.func_name(arg);
        const Expr u = c.child(arg, 0);
        if ((fn == "exp" && innerFn == "log") ||
            (fn == "log" && innerFn == "exp") ||
            (fn == "sin" && innerFn == "asin") ||
            (fn == "cos" && innerFn == "acos") ||
            (fn == "tan" && innerFn == "atan") ||
            (fn == "sinh" && innerFn == "asinh") ||
            (fn == "cosh" && innerFn == "acosh") ||
            (fn == "tanh" && innerFn == "atanh")) {
            return u;
        }
        if (fn == "exp" && (innerFn == "lgamma" || innerFn == "loggamma")) {
            return simplifyFuncNode(c, c.func("gamma", u));
        }
        if (((fn == "asinh" && innerFn == "sinh") ||
             (fn == "atanh" && innerFn == "tanh")) &&
            c.is_assumed_real(u)) {
            return u;
        }
        if (fn == "acosh" && innerFn == "cosh") {
            if (c.is_assumed_non_negative(u))
                return u;
            if (c.is_assumed_negative(u))
                return c.neg(u);
        }
        // Cross-trig of inverse trig
        const Expr u2 = c.pow(u, c.number(keel::i64{2}));
        const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
        const Expr negHalf = c.number(Rational(keel::i64{-1}, BigInt(2)));
        if ((fn == "cos" && innerFn == "asin") ||
            (fn == "sin" && innerFn == "acos")) {
            return c.pow(c.add({c.one(), c.neg(u2)}), half);
        }
        if (fn == "cos" && innerFn == "atan") {
            return c.pow(c.add({c.one(), u2}), negHalf);
        }
        if (fn == "sin" && innerFn == "atan") {
            return c.mul({u, c.pow(c.add({c.one(), u2}), negHalf)});
        }
        if (fn == "cosh" && innerFn == "asinh") {
            return c.pow(c.add({c.one(), u2}), half);
        }
        if (fn == "sinh" && innerFn == "acosh") {
            return c.pow(c.add({c.number(keel::i64{-1}), u2}), half);
        }
    }

    // exp(k * log(u)) -> u^k
    if (fn == "exp" && c.kind(arg) == NodeKind::Mul && c.child_count(arg) == 2 &&
        c.kind(c.child(arg, 0)) == NodeKind::Number &&
        c.kind(c.child(arg, 1)) == NodeKind::Func &&
        c.func_name(c.child(arg, 1)) == "log") {
        return c.pow(c.child(c.child(arg, 1), 0), c.child(arg, 0));
    }

    // log(1/q) -> -log(q) for integer q > 1.
    if (fn == "log" && c.kind(arg) == NodeKind::Number) {
        const Rational &ra = c.number_value(arg);
        if (ra.num() == BigInt(1) && ra.den() > BigInt(1)) {
            return c.neg(
                c.func("log", c.number(Rational(ra.den(), BigInt(1)))));
        }
    }

    // log(u^k) -> k * log(u) when u > 0 (and k real), or when k is an odd
    // integer, or when u is e.
    if (fn == "log" && c.kind(arg) == NodeKind::Pow) {
        const Expr b = c.child(arg, 0);
        const Expr ex = c.child(arg, 1);
        if (c.kind(b) == NodeKind::Symbol && c.symbol_name(b) == "e")
            return ex;
        if (c.is_assumed_positive(b) && c.is_assumed_real(ex))
            return c.mul({ex, c.func("log", b)});
        if (c.kind(ex) == NodeKind::Number) {
            keel::i64 k = 0;
            if (c.number_value(ex).den() == BigInt(1) &&
                detail::fits_i64_into(c.number_value(ex).num(), k) && (k % 2 != 0)) {
                return c.mul({ex, c.func("log", b)});
            }
        }
    }

    return e;
}

Expr rewriteBottomUp(Ctx &c, Expr e)
{
    if (e.is_null())
        return Expr();
    Rational r;
    if (detail::eval_exact_into(c, e, {}, r))
        return c.number(r);

    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        keel::Array<Expr> args;
        args.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            args.push_back(rewriteBottomUp(c, c.child(e, i)));
        return simplifyFuncNode(c, c.func(c.func_name(e), args));
    }
    case NodeKind::Pow: {
        const Expr b = rewriteBottomUp(c, c.child(e, 0));
        const Expr ex = rewriteBottomUp(c, c.child(e, 1));
        if (b == c.one())
            return c.one();
        const Expr p = c.pow(b, ex);
        if (detail::eval_exact_into(c, p, {}, r))
            return c.number(r);
        // Exact rational square root folding and square-factor extraction:
        // (p/q)^(k/2) = (s/q)^k * m^(k/2) when p*q = s^2 * m with s > 1.
        if (c.kind(b) == NodeKind::Number && c.kind(ex) == NodeKind::Number) {
            const Rational &rb = c.number_value(b);
            const Rational &re = c.number_value(ex);
            if (rb.is_zero() && re.signum() > 0)
                return c.zero();
            if (rb.signum() > 0 && re.den() == BigInt(2)) {
                const BigInt nq = rb.num() * rb.den();
                BigInt root;
                if (detail::sqrt_exact_into(nq, root)) {
                    const Expr sq = c.number(Rational(root, rb.den()));
                    return c.pow(sq, c.number(Rational(re.num(), BigInt(1))));
                }
                if (nq.bit_length() <= 64) {
                    const auto pf = detail::factorize_or_empty(nq);
                    BigInt sPart(1);
                    BigInt mPart(1);
                    for (const auto &pe : pf) {
                        if (pe.exponent >= 2) {
                            sPart = sPart * BigInt::pow_u64(
                                                pe.prime,
                                                keel::as<keel::u64>(
                                                    pe.exponent / 2));
                        }
                        if (pe.exponent % 2 == 1)
                            mPart = mPart * pe.prime;
                    }
                    if (sPart > BigInt(1) || rb.den() > BigInt(1)) {
                        const Expr ratFactor = c.pow(
                            c.number(Rational(sPart, rb.den())),
                            c.number(Rational(re.num(), BigInt(1))));
                        const Expr radFactor =
                            (mPart == BigInt(1))
                                ? c.one()
                                : c.pow(c.number(Rational(mPart, BigInt(1))), ex);
                        return c.mul({ratFactor, radFactor});
                    }
                }
            }
        }
        // abs(u)^(2*k) -> u^(2*k) for even integer exponents
        if (c.kind(b) == NodeKind::Func && c.func_name(b) == "abs" &&
            c.kind(ex) == NodeKind::Number &&
            c.number_value(ex).den() == BigInt(1) &&
            (c.number_value(ex).num() % BigInt(2)).is_zero()) {
            return rewriteBottomUp(c, c.pow(c.child(b, 0), ex));
        }
        // (-1)^(2*k*n) -> 1 when ex is an even integer multiple of an Integer expression
        if (b == c.number(keel::i64{-1}) && c.is_assumed_integer(ex) &&
            c.kind(ex) == NodeKind::Mul &&
            c.kind(c.child(ex, 0)) == NodeKind::Number &&
            c.number_value(c.child(ex, 0)).den() == BigInt(1) &&
            (c.number_value(c.child(ex, 0)).num() % BigInt(2)).is_zero()) {
            return c.one();
        }
        // Assumption-driven power-of-power rules:
        //   (u^a)^ex -> u^(a*ex) when u > 0 (or u >= 0 and a, ex > 0);
        //   (u^(2*k))^(m/2) -> (-u)^(k*m) when u < 0.
        if (c.kind(p) == NodeKind::Pow &&
            c.kind(c.child(p, 0)) == NodeKind::Pow) {
            const Expr inner = c.child(p, 0);
            const Expr u = c.child(inner, 0);
            const Expr a = c.child(inner, 1);
            const Expr outerEx = c.child(p, 1);
            if ((c.is_assumed_positive(u) && c.is_assumed_real(a) &&
                 c.is_assumed_real(outerEx)) ||
                (c.is_assumed_non_negative(u) && c.is_assumed_positive(a) &&
                 c.is_assumed_positive(outerEx))) {
                return rewriteBottomUp(c, c.pow(u, c.mul({a, outerEx})));
            }
            if (c.kind(a) == NodeKind::Number &&
                c.kind(outerEx) == NodeKind::Number) {
                const Rational &ra = c.number_value(a);
                const Rational &re = c.number_value(outerEx);
                if (ra.den() == BigInt(1) &&
                    (ra.num() % BigInt(4)).is_zero() &&
                    re.den() == BigInt(2)) {
                    const Rational newExp(
                        (ra.num() / BigInt(2)) * re.num(), BigInt(1));
                    return rewriteBottomUp(c, c.pow(u, c.number(newExp)));
                }
                if (c.is_assumed_negative(u) && ra.den() == BigInt(1) &&
                    (ra.num() % BigInt(2)).is_zero() &&
                    re.den() == BigInt(2)) {
                    const Rational newExp(
                        (ra.num() / BigInt(2)) * re.num(), BigInt(1));
                    return rewriteBottomUp(
                        c, c.pow(c.neg(u), c.number(newExp)));
                }
            }
        }
        // Extract positive rational squares and assumption-certified factors
        // out of fractional powers of products: (4 * x^2 * y)^(1/2) -> 2 * x * y^(1/2).
        if (c.kind(p) == NodeKind::Pow &&
            c.kind(c.child(p, 0)) == NodeKind::Mul &&
            c.kind(c.child(p, 1)) == NodeKind::Number &&
            !(c.number_value(c.child(p, 1)).den() == BigInt(1))) {
            const Expr mulBase = c.child(p, 0);
            const Expr outerEx = c.child(p, 1);
            const Rational &re = c.number_value(outerEx);
            keel::Array<Expr> extracted;
            keel::Array<Expr> remaining;
            for (keel::usize i = 0; i < c.child_count(mulBase); ++i) {
                const Expr ch = c.child(mulBase, i);
                if (c.kind(ch) == NodeKind::Number &&
                    c.number_value(ch).signum() > 0 && re.den() == BigInt(2)) {
                    const Rational &rb = c.number_value(ch);
                    const BigInt nq = rb.num() * rb.den();
                    BigInt root;
                    if (detail::sqrt_exact_into(nq, root)) {
                        extracted.push_back(c.pow(
                            c.number(Rational(root, rb.den())),
                            c.number(Rational(re.num(), BigInt(1)))));
                        continue;
                    }
                    if (re.num().abs() > BigInt(1)) {
                        extracted.push_back(
                            rewriteBottomUp(c, c.pow(ch, outerEx)));
                        continue;
                    }
                }
                if (c.kind(ch) == NodeKind::Pow &&
                    c.kind(c.child(ch, 1)) == NodeKind::Number) {
                    const Expr u = c.child(ch, 0);
                    const Rational &ra = c.number_value(c.child(ch, 1));
                    const Rational prodExp = ra * re;
                    if ((c.is_assumed_positive(u) ||
                         (c.is_assumed_non_negative(u) && ra.signum() > 0 &&
                          re.signum() > 0)) &&
                        prodExp.den() == BigInt(1)) {
                        extracted.push_back(c.pow(u, c.number(prodExp)));
                        continue;
                    }
                    if (c.is_assumed_negative(u) && ra.den() == BigInt(1) &&
                        (ra.num() % BigInt(2)).is_zero() &&
                        re.den() == BigInt(2)) {
                        const Rational newExp(
                            (ra.num() / BigInt(2)) * re.num(), BigInt(1));
                        extracted.push_back(
                            c.pow(c.neg(u), c.number(newExp)));
                        continue;
                    }
                }
                if (c.kind(ch) != NodeKind::Number && c.is_assumed_positive(ch)) {
                    extracted.push_back(
                        rewriteBottomUp(c, c.pow(ch, outerEx)));
                    continue;
                }
                remaining.push_back(ch);
            }
            if (!extracted.empty()) {
                if (!remaining.empty()) {
                    const Expr remBase = remaining.size() == 1
                                             ? remaining[0]
                                             : c.mul(remaining);
                    extracted.push_back(c.pow(remBase, outerEx));
                }
                return simplifyMulNode(c, c.mul(extracted));
            }
        }
        // exp(u)^v -> exp(u * v)
        if (c.kind(p) == NodeKind::Pow &&
            c.kind(c.child(p, 0)) == NodeKind::Func &&
            c.func_name(c.child(p, 0)) == "exp") {
            return simplifyFuncNode(
                c, c.func("exp", c.mul({c.child(c.child(p, 0), 0), c.child(p, 1)})));
        }
        return p;
    }
    case NodeKind::Mul: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(rewriteBottomUp(c, c.child(e, i)));
        return simplifyMulNode(c, c.mul(kids));
    }
    case NodeKind::Add: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(rewriteBottomUp(c, c.child(e, i)));
        return simplifyAddNode(c, c.add(kids));
    }
    }
    return e;
}

void collectTrigArgs(const Ctx &c, Expr e, keel::Array<Expr> &args)
{
    if (e.is_null())
        return;
    if (c.kind(e) == NodeKind::Func) {
        const keel::StringRef fn = c.func_name(e);
        if (fn == "sin" || fn == "cos" || fn == "tan" || fn == "cot" ||
            fn == "sec" || fn == "csc" || fn == "sinh" || fn == "cosh" ||
            fn == "tanh" || fn == "coth" || fn == "sech" || fn == "csch") {
            if (c.child_count(e) != 1)
                return;
            const Expr arg = c.child(e, 0);
            if (keel::find(args.begin(), args.end(), arg) == args.end())
                args.push_back(arg);
        }
    }
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        collectTrigArgs(c, c.child(e, i), args);
}

// Convert tan/cot/sec/csc/tanh/coth/sech/csch into sin/cos and sinh/cosh,
// and optionally expand double-angle arguments 2*u into u when u (or a divisor
// of u) appears as another trig/hyperbolic argument in the expression so
// cross-frequency trig/hyperbolic identities cancel under rational normalization
// + Pythagoras.
Expr toSinCosRec(Ctx &c, Expr e, bool expandDoubleAngle,
                 const keel::Array<Expr> &trigArgs)
{
    if (e.is_null())
        return Expr();
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        if (c.child_count(e) != 1) {
            keel::Array<Expr> args;
            args.reserve(c.child_count(e));
            for (keel::usize i = 0; i < c.child_count(e); ++i)
                args.push_back(
                    toSinCosRec(c, c.child(e, i), expandDoubleAngle, trigArgs));
            return c.func(c.func_name(e), args);
        }
        const Expr u = toSinCosRec(c, c.child(e, 0), expandDoubleAngle, trigArgs);
        const keel::StringRef fn = c.func_name(e);

        // Check if `u` is `2 * v` (even integer coefficient in Mul) when expandDoubleAngle is true
        Expr halfU;
        bool isDouble = false;
        if (expandDoubleAngle && trigArgs.size() >= 2 &&
            c.kind(u) == NodeKind::Mul && c.child_count(u) >= 2 &&
            c.kind(c.child(u, 0)) == NodeKind::Number) {
            const Rational &rv = c.number_value(c.child(u, 0));
            keel::i64 p = 0;
            if (rv.den() == BigInt(1) && detail::fits_i64_into(rv.num(), p) && p != 0 &&
                p % 2 == 0) {
                keel::Array<Expr> rest;
                if (p / 2 != 1)
                    rest.push_back(c.number(p / 2));
                for (keel::usize i = 1; i < c.child_count(u); ++i)
                    rest.push_back(c.child(u, i));
                halfU = rest.empty() ? c.one() : c.mul(rest);
                for (const Expr &ta : trigArgs) {
                    if (ta == halfU || c.neg(ta) == halfU ||
                        c.mul({c.number(keel::i64{2}), ta}) == halfU ||
                        c.mul({c.number(keel::i64{-2}), ta}) == halfU) {
                        isDouble = true;
                        break;
                    }
                }
            }
        }

        if (isDouble) {
            const Expr two = c.number(keel::i64{2});
            if (fn == "sin") {
                return c.mul({two, c.func("sin", halfU), c.func("cos", halfU)});
            }
            if (fn == "cos") {
                return c.add({c.pow(c.func("cos", halfU), two),
                              c.neg(c.pow(c.func("sin", halfU), two))});
            }
            if (fn == "sinh") {
                return c.mul(
                    {two, c.func("sinh", halfU), c.func("cosh", halfU)});
            }
            if (fn == "cosh") {
                return c.add({c.pow(c.func("cosh", halfU), two),
                              c.pow(c.func("sinh", halfU), two)});
            }
        }

        if (fn == "tan")
            return c.div(c.func("sin", u), c.func("cos", u));
        if (fn == "cot")
            return c.div(c.func("cos", u), c.func("sin", u));
        if (fn == "sec")
            return c.pow(c.func("cos", u), c.number(keel::i64{-1}));
        if (fn == "csc")
            return c.pow(c.func("sin", u), c.number(keel::i64{-1}));
        if (fn == "tanh")
            return c.div(c.func("sinh", u), c.func("cosh", u));
        if (fn == "coth")
            return c.div(c.func("cosh", u), c.func("sinh", u));
        if (fn == "sech")
            return c.pow(c.func("cosh", u), c.number(keel::i64{-1}));
        if (fn == "csch")
            return c.pow(c.func("sinh", u), c.number(keel::i64{-1}));
        return c.func(fn, u);
    }
    case NodeKind::Pow:
        return c.pow(
            toSinCosRec(c, c.child(e, 0), expandDoubleAngle, trigArgs),
            toSinCosRec(c, c.child(e, 1), expandDoubleAngle, trigArgs));
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(
                toSinCosRec(c, c.child(e, i), expandDoubleAngle, trigArgs));
        return c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids);
    }
    }
    return e;
}

Expr toSinCos(Ctx &c, Expr e, bool expandDoubleAngle)
{
    keel::Array<Expr> trigArgs;
    if (expandDoubleAngle)
        collectTrigArgs(c, e, trigArgs);
    return toSinCosRec(c, e, expandDoubleAngle, trigArgs);
}

void collectSymbols(const Ctx &c, Expr e, keel::Array<Expr> &syms)
{
    if (e.is_null())
        return;
    if (c.kind(e) == NodeKind::Func && c.func_name(e) == "__vpa")
        return;
    if (c.kind(e) == NodeKind::Symbol) {
        if (keel::find(syms.begin(), syms.end(), e) == syms.end())
            syms.push_back(e);
        return;
    }
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        collectSymbols(c, c.child(e, i), syms);
}

bool isThreeTermRecurrenceFunc(keel::StringRef fn, keel::usize arity)
{
    if (arity == 2) {
        return fn == "besselj" || fn == "bessely" || fn == "besseli" ||
               fn == "besselk" || fn == "legendreP" || fn == "chebyshevT" ||
               fn == "chebyshevU" || fn == "hermiteH" || fn == "laguerreL" ||
               fn == "hypergeom0F1";
    }
    if (arity == 3)
        return fn == "hypergeom1F1";
    if (arity == 4)
        return fn == "hypergeom2F1";
    return false;
}

void collectRecurrenceFuncNodes(const Ctx &c, Expr e, keel::Array<Expr> &nodes)
{
    if (e.is_null())
        return;
    if (c.kind(e) == NodeKind::Func &&
        isThreeTermRecurrenceFunc(c.func_name(e), c.child_count(e))) {
        if (keel::find(nodes.begin(), nodes.end(), e) == nodes.end())
            nodes.push_back(e);
    }
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        collectRecurrenceFuncNodes(c, c.child(e, i), nodes);
}

// Reduce Z-coset shifted orders nu_min + k (k >= 2) of 3-term recurrence
// families (Bessel J/Y/I/K, orthogonal polynomials P_n, T_n, U_n, H_n, L_n,
// and hypergeometric 0F1, 1F1, 2F1 derivative-shift chains) to the 2-term
// basis {F(nu_min, u), F(nu_min + 1, u)}.
Expr reduceThreeTermRecurrences(Ctx &c, Expr e)
{
    keel::Array<Expr> nodes;
    collectRecurrenceFuncNodes(c, e, nodes);
    if (nodes.size() < 2)
        return e;

    keel::Array<bool> used(nodes.size(), false);
    Expr curExpr = e;
    bool anyReduced = false;

    for (keel::usize i = 0; i < nodes.size(); ++i) {
        if (used[i])
            continue;
        used[i] = true;
        const keel::StringRef fn = c.func_name(nodes[i]);
        const keel::usize arity = c.child_count(nodes[i]);
        const keel::usize nParams = arity - 1;
        const Expr uArg = c.child(nodes[i], nParams);
        if (c.is_zero(uArg))
            continue;

        struct ShiftNode {
            Expr node;
            keel::i64 off;
        };
        keel::Array<ShiftNode> group;
        group.push_back({nodes[i], 0});
        keel::i64 minOff = 0, maxOff = 0;
        Expr minNode = nodes[i];

        for (keel::usize j = i + 1; j < nodes.size(); ++j) {
            if (used[j])
                continue;
            if (c.func_name(nodes[j]) != fn || c.child_count(nodes[j]) != arity ||
                !(c.child(nodes[j], nParams) == uArg))
                continue;
            keel::i64 m = 0;
            bool sameShift = true;
            for (keel::usize p = 0; p < nParams; ++p) {
                const Expr diffJI = simplify_rational_expr(
                    c, c.add({c.child(nodes[j], p),
                              c.neg(c.child(nodes[i], p))}));
                keel::i64 mp = 0;
                if (diffJI.is_null() || c.kind(diffJI) != NodeKind::Number ||
                    c.number_value(diffJI).den() != BigInt(1) ||
                    !detail::fits_i64_into(c.number_value(diffJI).num(), mp) ||
                    keel::abs(mp) > 8 || (p > 0 && mp != m)) {
                    sameShift = false;
                    break;
                }
                m = mp;
            }
            if (sameShift) {
                used[j] = true;
                group.push_back({nodes[j], m});
                if (m < minOff) {
                    minOff = m;
                    minNode = nodes[j];
                }
                if (m > maxOff)
                    maxOff = m;
            }
        }

        const keel::i64 span = maxOff - minOff;
        if (group.size() < 2 || span < 2 || span > 8)
            continue;

        auto buildShiftedNode = [&](keel::i64 shift) -> Expr {
            keel::Array<Expr> args;
            args.reserve(arity);
            for (keel::usize p = 0; p < nParams; ++p) {
                const Expr baseP = c.child(minNode, p);
                if (shift == 0) {
                    args.push_back(baseP);
                } else {
                    const Expr sp = simplify_rational_expr(
                        c, c.add({baseP, c.number(shift)}));
                    args.push_back(sp.is_null() ? c.add({baseP, c.number(shift)})
                                               : sp);
                }
            }
            args.push_back(uArg);
            return c.func(fn, args);
        };

        keel::Array<Expr> seq(span + 1);
        seq[0] = buildShiftedNode(0);
        seq[1] = buildShiftedNode(1);

        const Expr minOrd = c.child(minNode, 0);
        bool ok = true;
        for (keel::i64 r = 1; r < span; ++r) {
            const Expr mu = simplify_rational_expr(
                c, c.add({minOrd, c.number(r)}));
            const Expr muExpr = mu.is_null() ? c.add({minOrd, c.number(r)}) : mu;
            const Expr fPrev = seq[keel::as<keel::usize>(r - 1)];
            const Expr fCur = seq[keel::as<keel::usize>(r)];
            Expr fNext;
            if (fn == "besselj" || fn == "bessely") {
                fNext = c.add({
                    c.mul({c.number(2), muExpr, c.pow(uArg, c.number(-1)), fCur}),
                    c.neg(fPrev)});
            } else if (fn == "besseli") {
                fNext = c.add({
                    fPrev,
                    c.neg(c.mul({c.number(2), muExpr, c.pow(uArg, c.number(-1)), fCur}))});
            } else if (fn == "besselk") {
                fNext = c.add({
                    fPrev,
                    c.mul({c.number(2), muExpr, c.pow(uArg, c.number(-1)), fCur})});
            } else if (fn == "chebyshevT" || fn == "chebyshevU") {
                fNext = c.add({c.mul({c.number(2), uArg, fCur}), c.neg(fPrev)});
            } else if (fn == "hermiteH") {
                fNext = c.add({
                    c.mul({c.number(2), uArg, fCur}),
                    c.neg(c.mul({c.number(2), muExpr, fPrev}))});
            } else if (fn == "legendreP") {
                const Expr den = c.add({muExpr, c.one()});
                if (c.is_zero(den)) { ok = false; break; }
                const Expr twoMuP1 =
                    c.add({c.mul({c.number(2), muExpr}), c.one()});
                fNext = c.mul({
                    c.pow(den, c.number(-1)),
                    c.add({c.mul({twoMuP1, uArg, fCur}),
                           c.neg(c.mul({muExpr, fPrev}))})});
            } else if (fn == "laguerreL") {
                const Expr den = c.add({muExpr, c.one()});
                if (c.is_zero(den)) { ok = false; break; }
                const Expr twoMuP1MinusU = c.add({
                    c.mul({c.number(2), muExpr}), c.one(), c.neg(uArg)});
                fNext = c.mul({
                    c.pow(den, c.number(-1)),
                    c.add({c.mul({twoMuP1MinusU, fCur}),
                           c.neg(c.mul({muExpr, fPrev}))})});
            } else if (fn == "hypergeom0F1") {
                const Expr beta = c.add({minOrd, c.number(r - 1)});
                fNext = c.mul({
                    beta, muExpr, c.pow(uArg, c.number(-1)),
                    c.add({fPrev, c.neg(fCur)})});
            } else if (fn == "hypergeom1F1") {
                const Expr alpha1 = muExpr;
                if (c.is_zero(alpha1)) { ok = false; break; }
                const Expr beta = c.add({c.child(minNode, 1), c.number(r - 1)});
                const Expr beta1 = c.add({c.child(minNode, 1), c.number(r)});
                fNext = c.mul({
                    beta1,
                    c.pow(c.mul({alpha1, uArg}), c.number(-1)),
                    c.add({c.mul({beta, fPrev}),
                           c.neg(c.mul({c.add({beta, c.neg(uArg)}), fCur}))})});
            } else if (fn == "hypergeom2F1") {
                const Expr alpha = c.add({c.child(minNode, 0), c.number(r - 1)});
                const Expr beta = c.add({c.child(minNode, 1), c.number(r - 1)});
                const Expr gamma = c.add({c.child(minNode, 2), c.number(r - 1)});
                const Expr alpha1 = muExpr;
                const Expr beta1 = c.add({c.child(minNode, 1), c.number(r)});
                const Expr gamma1 = c.add({c.child(minNode, 2), c.number(r)});
                const Expr oneMinusU = c.add({c.one(), c.neg(uArg)});
                const Expr den = c.mul({alpha1, beta1, uArg, oneMinusU});
                if (c.is_zero(den)) { ok = false; break; }
                const Expr curCoef = c.add({
                    gamma,
                    c.neg(c.mul({c.add({alpha, beta, c.one()}), uArg}))});
                fNext = c.mul({
                    gamma1,
                    c.pow(den, c.number(-1)),
                    c.add({c.mul({gamma, fPrev}),
                           c.neg(c.mul({curCoef, fCur}))})});
            } else {
                ok = false;
                break;
            }
            seq[keel::as<keel::usize>(r + 1)] = fNext;
        }
        if (!ok)
            continue;

        for (const auto &sn : group) {
            const keel::i64 k = sn.off - minOff;
            if (k >= 2) {
                curExpr = c.subs(curExpr, sn.node,
                                 seq[keel::as<keel::usize>(k)]);
                anyReduced = true;
            }
        }
    }

    return anyReduced ? curExpr : e;
}

Expr singleSimplifyPass(Ctx &c, Expr e, Budget *budget)
{
    if (e.is_null() || !checkSimplifyBudget(c, budget))
        return e;

    const Expr rw = rewriteBottomUp(c, e);
    Expr best = rw;

    // Candidate 2: Rational normal form (common denominator + univariate GCD) + bottom-up rewrite.
    if (checkSimplifyBudget(c, budget)) {
        const Expr rat = simplify_rational_expr(c, rw);
        if (!rat.is_null()) {
            const Expr ratRw = rewriteBottomUp(c, rat);
            best = pickBest(c, best, rat);
            best = pickBest(c, best, ratRw);
        }
        const Expr recReduced = reduceThreeTermRecurrences(c, rw);
        if (!recReduced.is_null() && !(recReduced == rw)) {
            const Expr recExp =
                rewriteBottomUp(c, c.expand(c.expand(recReduced)));
            best = pickBest(c, best, recExp);
            if (!c.is_zero(best)) {
                const Expr recRat = simplify_rational_expr(c, recReduced);
                if (!recRat.is_null()) {
                    const Expr recRw = rewriteBottomUp(c, recRat);
                    best = pickBest(c, best, recRat);
                    best = pickBest(c, best, recRw);
                }
            }
        }
    }

    // Candidate 3: Polynomial expansion + bottom-up rewrite (catches (sin(x)+cos(x))^2 - 2*sin(x)*cos(x) -> 1).
    if (checkSimplifyBudget(c, budget)) {
        const Expr expd = c.expand(rw);
        if (!expd.is_null()) {
            const Expr expdRw = rewriteBottomUp(c, expd);
            best = pickBest(c, best, expdRw);
        }
    }

    // Candidate 4: Trig-to-sin/cos conversion (with and without double-angle expansion)
    // + rational normal form + Pythagorean rewrite.
    for (bool expandDA : {false, true}) {
        if (!checkSimplifyBudget(c, budget))
            break;
        const Expr sc = toSinCos(c, rw, expandDA);
        if (!sc.is_null() && !(sc == rw)) {
            if (expandDA) {
                const Expr scExp = c.expand(sc);
                if (!scExp.is_null())
                    best = pickBest(c, best, rewriteBottomUp(c, scExp));
            }
            const Expr scRat = simplify_rational_expr(c, sc);
            if (!scRat.is_null()) {
                const Expr scRw = rewriteBottomUp(c, scRat);
                best = pickBest(c, best, scRw);
                const Expr scRat2 = simplify_rational_expr(c, scRw);
                if (!scRat2.is_null())
                    best = pickBest(c, best, rewriteBottomUp(c, scRat2));
            }
        }
    }

    // Candidate 5: Univariate polynomial/rational factorization (e.g. x^2 + 2*x + 1 -> (x + 1)^2).
    if (checkSimplifyBudget(c, budget)) {
        keel::Array<Expr> syms;
        collectSymbols(c, best, syms);
        if (syms.size() == 1) {
            Expr factored;
            if (detail::factor_expr_into(c, best, syms[0], factored) && !factored.is_null()) {
                best = pickBest(c, best, factored);
            }
        }
    }

    return best;
}

} // namespace

Expr simplify(Ctx &c, Expr e, Budget *budget)
{
    if (e.is_null())
        return Expr();
    Expr cur = e;
    for (keel::i32 pass = 0; pass < 3; ++pass) {
        if (!checkSimplifyBudget(c, budget))
            break;
        const Expr next = singleSimplifyPass(c, cur, budget);
        if (next.is_null() || next == cur)
            break;
        cur = next;
    }
    return cur;
}

Expr Ctx::simplify(Expr e)
{
    return stem::cas::simplify(*this, e, nullptr);
}

// ============================================================================
// MATLAB Symbolic Math Toolbox Scripting-Surface Utilities (Item 77)
// ============================================================================

namespace {

BigInt lcmAdditiveTermDenominators(const Ctx &c, Expr e)
{
    if (e.is_null())
        return BigInt(1);
    auto termDen = [&](Expr t) -> BigInt {
        if (c.kind(t) == NodeKind::Number)
            return c.number_value(t).den();
        if (c.kind(t) == NodeKind::Mul && c.child_count(t) > 0 &&
            c.kind(c.child(t, 0)) == NodeKind::Number) {
            return c.number_value(c.child(t, 0)).den();
        }
        return BigInt(1);
    };
    if (c.kind(e) == NodeKind::Add) {
        BigInt L(1);
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const BigInt d = termDen(c.child(e, i));
            if (d > BigInt(1)) {
                const BigInt g = BigInt::gcd(L, d);
                L = (L / g) * d;
            }
        }
        return L;
    }
    return termDen(e);
}

bool hasNegativeLeadingRational(const Ctx &c, Expr e)
{
    if (e.is_null())
        return false;
    const Expr lead =
        (c.kind(e) == NodeKind::Add && c.child_count(e) > 0)
            ? c.child(e, c.child_count(e) - 1)
            : e;
    if (c.kind(lead) == NodeKind::Number)
        return c.number_value(lead).signum() < 0;
    if (c.kind(lead) == NodeKind::Mul && c.child_count(lead) > 0 &&
        c.kind(c.child(lead, 0)) == NodeKind::Number) {
        return c.number_value(c.child(lead, 0)).signum() < 0;
    }
    return false;
}

} // namespace

NumDenResult numden(Ctx &c, Expr e, Budget *budget)
{
    if (e.is_null())
        return {Expr(), Expr()};

    Expr norm = simplify_rational_expr(c, e);
    if (norm.is_null())
        norm = simplify(c, e, budget);

    if (c.kind(norm) == NodeKind::Number) {
        const Rational &rv = c.number_value(norm);
        return {c.number(Rational(rv.num(), BigInt(1))),
                c.number(Rational(rv.den(), BigInt(1)))};
    }

    keel::Array<Expr> numFactors;
    keel::Array<Expr> denFactors;

    auto classifyFactor = [&](Expr f) {
        if (c.kind(f) == NodeKind::Number) {
            const Rational &rv = c.number_value(f);
            if (!(rv.num() == BigInt(1)))
                numFactors.push_back(c.number(Rational(rv.num(), BigInt(1))));
            if (rv.den() > BigInt(1))
                denFactors.push_back(c.number(Rational(rv.den(), BigInt(1))));
            return;
        }
        if (c.kind(f) == NodeKind::Pow &&
            c.kind(c.child(f, 1)) == NodeKind::Number) {
            const Rational &re = c.number_value(c.child(f, 1));
            if (re.signum() < 0) {
                denFactors.push_back(c.pow(c.child(f, 0), c.number(-re)));
                return;
            }
        }
        numFactors.push_back(f);
    };

    if (c.kind(norm) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(norm); ++i)
            classifyFactor(c.child(norm, i));
    } else {
        classifyFactor(norm);
    }

    Expr num = numFactors.empty()
                   ? c.one()
                   : (numFactors.size() == 1 ? numFactors[0] : c.mul(numFactors));
    Expr den = denFactors.empty()
                   ? c.one()
                   : (denFactors.size() == 1 ? denFactors[0] : c.mul(denFactors));

    const Expr expNum = c.expand(num);
    const Expr expDen = c.expand(den);
    const BigInt lNum = lcmAdditiveTermDenominators(c, expNum);
    const BigInt lDen = lcmAdditiveTermDenominators(c, expDen);
    const BigInt gL = BigInt::gcd(lNum, lDen);
    const BigInt lAll = (lNum / gL) * lDen;

    if (lAll > BigInt(1)) {
        const Expr scale = c.number(Rational(lAll, BigInt(1)));
        num = c.expand(c.mul({scale, expNum}));
        den = c.expand(c.mul({scale, expDen}));
    }

    if (hasNegativeLeadingRational(c, den)) {
        num = c.expand(c.neg(num));
        den = c.expand(c.neg(den));
    }

    return {num, den};
}

PolyCoeffsResult coeffs(Ctx &c, Expr e, Expr var)
{
    PolyCoeffsResult res;
    if (e.is_null() || var.is_null())
        return res;

    const Expr expd = c.expand(e);
    if (c.is_zero(expd))
        return res;

    keel::Array<Expr> terms;
    if (c.kind(expd) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(expd); ++i)
            terms.push_back(c.child(expd, i));
    } else {
        terms.push_back(expd);
    }

    keel::i64 maxDeg = 0;
    keel::Array<keel::Pair<keel::i64, Expr>> buckets;
    buckets.reserve(terms.size());

    for (const Expr &t : terms) {
        if (c.is_zero(t))
            continue;
        keel::i64 deg = 0;
        keel::Array<Expr> rest;
        auto splitFactor = [&](Expr f) {
            if (f == var) {
                deg += 1;
                return;
            }
            if (c.kind(f) == NodeKind::Pow && c.child(f, 0) == var &&
                c.kind(c.child(f, 1)) == NodeKind::Number) {
                const Rational &rv = c.number_value(c.child(f, 1));
                keel::i64 k = 0;
                if (rv.den() == BigInt(1) && detail::fits_i64_into(rv.num(), k) && k >= 0 &&
                    k <= 256) {
                    deg += k;
                    return;
                }
            }
            rest.push_back(f);
        };
        if (c.kind(t) == NodeKind::Mul) {
            for (keel::usize i = 0; i < c.child_count(t); ++i)
                splitFactor(c.child(t, i));
        } else {
            splitFactor(t);
        }
        if (deg > maxDeg)
            maxDeg = deg;
        const Expr coef =
            rest.empty() ? c.one() : (rest.size() == 1 ? rest[0] : c.mul(rest));
        buckets.emplace_back(deg, coef);
    }

    res.dense.assign(maxDeg + 1, c.zero());
    for (const auto &pr : buckets) {
        const keel::usize idx = keel::as<keel::usize>(pr.first);
        res.dense[idx] = c.add({res.dense[idx], pr.second});
    }

    for (keel::usize k = 0; k < res.dense.size(); ++k) {
        res.dense[k] = simplify(c, res.dense[k]);
        if (!c.is_zero(res.dense[k])) {
            res.coefficients.push_back(res.dense[k]);
            const Expr monom =
                (k == 0)
                    ? c.one()
                    : (k == 1
                           ? var
                           : c.pow(var, c.number(keel::as<keel::i64>(k))));
            res.terms.push_back(monom);
        }
    }

    while (!res.dense.empty() && c.is_zero(res.dense.back()))
        res.dense.pop_back();

    return res;
}

Expr collect(Ctx &c, Expr e, Expr var)
{
    if (e.is_null() || var.is_null())
        return e;
    const PolyCoeffsResult cr = coeffs(c, e, var);
    if (cr.coefficients.empty())
        return c.zero();

    keel::Array<Expr> addTerms;
    addTerms.reserve(cr.coefficients.size());
    for (keel::usize i = 0; i < cr.coefficients.size(); ++i) {
        addTerms.push_back(c.mul({cr.coefficients[i], cr.terms[i]}));
    }
    return addTerms.size() == 1 ? addTerms[0] : c.add(addTerms);
}

Expr partfrac(Ctx &c, Expr e, Expr var, Budget *budget)
{
    return partfrac(c, e, var, 0, budget);
}

Expr partfrac(Ctx &c, Expr e, Expr var, i32 factor_mode, Budget *budget)
{
    if (e.is_null() || var.is_null())
        return e;

    UPoly N, D;
    if (!detail::to_rational_into(c, e, var, N, D) || D.is_zero())
        return simplify(c, e, budget);

    if (N.is_zero())
        return c.zero();

    if (D.deg() <= 0)
        return to_expr(c, N * (Rational(1) / D.lc()), var);

    const Rational lcD = D.lc();
    UPoly nNorm = N * (Rational(1) / lcD);
    UPoly dMonic = D;
    dMonic.make_monic();

    const UPoly g = UPoly::gcd(nNorm, dMonic);
    if (g.deg() > 0) {
        UPoly remG;
        detail::upoly_div_mod_into(nNorm, g, nNorm, remG);
        detail::upoly_div_mod_into(dMonic, g, dMonic, remG);
        dMonic.make_monic();
    }

    if (dMonic.deg() <= 0)
        return to_expr(c, nNorm, var);

    UPoly quot, rem;
    detail::upoly_div_mod_into(nNorm, dMonic, quot, rem);

    keel::Array<Expr> pfTerms;
    if (!quot.is_zero())
        pfTerms.push_back(to_expr(c, quot, var));
    if (rem.is_zero())
        return pfTerms.empty() ? c.zero() : pfTerms[0];

    const keel::Array<UPoly> irreds = factor_over_q(dMonic, budget);
    if (irreds.empty()) {
        pfTerms.push_back(
            c.div(to_expr(c, rem, var), to_expr(c, dMonic, var)));
        return pfTerms.size() == 1 ? pfTerms[0] : c.add(pfTerms);
    }

    struct IrredGroup {
        UPoly P;
        keel::u64 mult = 0;
        UPoly Pm;
    };
    keel::Array<IrredGroup> groups;
    for (const UPoly &f : irreds) {
        if (!groups.empty() && groups.back().P == f) {
            groups.back().mult += 1;
            groups.back().Pm = groups.back().Pm * f;
        } else {
            groups.push_back({f, 1, f});
        }
    }

    for (keel::usize i = 0; i < groups.size(); ++i) {
        UPoly Qi(Rational(1));
        for (keel::usize j = 0; j < groups.size(); ++j) {
            if (j != i)
                Qi = Qi * groups[j].Pm;
        }
        const UPoly Ui = (groups.size() == 1)
                             ? UPoly(Rational(1))
                             : detail::upoly_inv_mod_unwrap(Qi, groups[i].Pm);
        UPoly Ai = (rem * Ui) % groups[i].Pm;

        keel::Array<keel::Pair<keel::u64, UPoly>> padicNumerators;
        for (keel::u64 k = groups[i].mult; k >= 1; --k) {
            UPoly qk, rk;
            detail::upoly_div_mod_into(Ai, groups[i].P, qk, rk);
            if (!rk.is_zero())
                padicNumerators.emplace_back(k, rk);
            Ai = qk;
            if (Ai.is_zero())
                break;
        }

        const Expr baseExpr = to_expr(c, groups[i].P, var);
        for (keel::usize pi = padicNumerators.size(); pi-- > 0;) {
            const auto *it = &padicNumerators[pi];
            if (factor_mode > 0 && it->first == 1 && groups[i].P.deg() == 2) {
                const Rational p = groups[i].P.coeff(1);
                const Rational q = groups[i].P.coeff(0);
                const Rational disc = p * p - Rational(4) * q;
                if (disc.signum() > 0 || (factor_mode >= 2 && disc.signum() != 0)) {
                    const Expr s = (disc.signum() > 0)
                                       ? c.func("sqrt", c.number(disc))
                                       : c.mul({c.symbol("I"), c.func("sqrt", c.number(-disc))});
                    const Expr half = c.number(Rational(1, 2));
                    const Expr r1 = c.mul({half, c.add({c.number(-p), s})});
                    const Expr r2 = c.mul({half, c.add({c.number(-p), c.neg(s)})});
                    const Expr A = (it->second.deg() >= 1) ? c.number(it->second.coeff(1)) : c.zero();
                    const Expr B = c.number(it->second.coeff(0));
                    const Expr n1 = simplify(c, c.div(c.add({c.mul({A, r1}), B}),
                                                       c.add({r1, c.neg(r2)})),
                                             budget);
                    const Expr n2 = simplify(c, c.div(c.add({c.mul({A, r2}), B}),
                                                       c.add({r2, c.neg(r1)})),
                                             budget);
                    pfTerms.push_back(c.div(n1, c.add({var, c.neg(r1)})));
                    pfTerms.push_back(c.div(n2, c.add({var, c.neg(r2)})));
                    continue;
                }
            }
            const Expr numExpr = to_expr(c, it->second, var);
            const Expr denPow = c.pow(
                baseExpr, c.number(-keel::as<keel::i64>(it->first)));
            pfTerms.push_back(c.mul({numExpr, denPow}));
        }
    }

    if (pfTerms.empty())
        return c.zero();
    return pfTerms.size() == 1 ? pfTerms[0] : c.add(pfTerms);
}

namespace {

template <typename... Parts>
keel::String strCat(const Parts &...parts)
{
    keel::String out;
    (out.append(keel::StringRef(parts)), ...);
    return out;
}

keel::String symbolToLatex(keel::StringRef name)
{
    static const keel::Pair<const char *, const char *> kGreek[] = {
        {"pi", "\\pi"},         {"alpha", "\\alpha"},   {"beta", "\\beta"},
        {"gamma", "\\gamma"},   {"delta", "\\delta"},   {"epsilon", "\\epsilon"},
        {"zeta", "\\zeta"},     {"eta", "\\eta"},       {"theta", "\\theta"},
        {"iota", "\\iota"},     {"kappa", "\\kappa"},   {"lambda", "\\lambda"},
        {"mu", "\\mu"},         {"nu", "\\nu"},         {"xi", "\\xi"},
        {"rho", "\\rho"},       {"sigma", "\\sigma"},   {"tau", "\\tau"},
        {"upsilon", "\\upsilon"}, {"phi", "\\phi"},     {"chi", "\\chi"},
        {"psi", "\\psi"},       {"omega", "\\omega"},   {"Gamma", "\\Gamma"},
        {"Delta", "\\Delta"},   {"Theta", "\\Theta"},   {"Lambda", "\\Lambda"},
        {"Xi", "\\Xi"},         {"Pi", "\\Pi"},         {"Sigma", "\\Sigma"},
        {"Phi", "\\Phi"},       {"Psi", "\\Psi"},       {"Omega", "\\Omega"},
        {"inf", "\\infty"},     {"oo", "\\infty"},      {"euler_gamma", "\\gamma"},
    };
    for (const auto &pr : kGreek) {
        if (name == pr.first)
            return keel::String::from(pr.second);
    }
    return keel::String::from(name);
}

bool needsLatexParensInPowBase(const Ctx &c, Expr b)
{
    const NodeKind k = c.kind(b);
    if (k == NodeKind::Add || k == NodeKind::Mul || k == NodeKind::Pow)
        return true;
    if (k == NodeKind::Number) {
        const Rational &rv = c.number_value(b);
        return rv.signum() < 0 || rv.den() > BigInt(1);
    }
    return false;
}

} // namespace

keel::String to_latex(const Ctx &c, Expr e, Allocator* alloc)
{
    if (e.is_null())
        return keel::String(alloc);

    switch (c.kind(e)) {
    case NodeKind::Number: {
        const Rational &rv = c.number_value(e);
        if (rv.den() == BigInt(1))
            return rv.num().to_string();
        if (rv.signum() < 0) {
            return strCat("-\\frac{", (-rv.num()).to_string(), "}{",
                          rv.den().to_string(), "}");
        }
        return strCat("\\frac{", rv.num().to_string(), "}{",
                      rv.den().to_string(), "}");
    }
    case NodeKind::Symbol:
        return symbolToLatex(c.symbol_name(e));
    case NodeKind::RootOf:
        return keel::String::from("\\operatorname{RootOf}");
    case NodeKind::Add: {
        keel::String out;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const keel::String t = to_latex(c, c.child(e, i));
            if (i == 0) {
                out.append(t);
            } else if (!t.empty() && t[0] == '-') {
                out.append(" - ");
                out.append(t.substr(1));
            } else {
                out.append(" + ");
                out.append(t);
            }
        }
        return out;
    }
    case NodeKind::Mul: {
        keel::i32 sign = 1;
        keel::Array<keel::Pair<keel::String, bool>> numFacs;
        keel::Array<keel::Pair<keel::String, bool>> denFacs;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr f = c.child(e, i);
            if (c.kind(f) == NodeKind::Number) {
                const Rational &rv = c.number_value(f);
                if (rv.signum() < 0)
                    sign = -sign;
                const BigInt absNum = rv.num().abs();
                if (absNum != BigInt(1))
                    numFacs.emplace_back(absNum.to_string(), false);
                if (rv.den() > BigInt(1))
                    denFacs.emplace_back(rv.den().to_string(), false);
                continue;
            }
            if (c.kind(f) == NodeKind::Pow &&
                c.kind(c.child(f, 1)) == NodeKind::Number &&
                c.number_value(c.child(f, 1)).signum() < 0) {
                const Expr b = c.child(f, 0);
                const Rational posRe = -c.number_value(c.child(f, 1));
                keel::String bStr = to_latex(c, b);
                if (posRe == Rational(1, 2)) {
                    denFacs.emplace_back(strCat("\\sqrt{", bStr, "}"), false);
                } else if (posRe == Rational(1, 1)) {
                    denFacs.emplace_back(keel::move(bStr), c.kind(b) == NodeKind::Add);
                } else {
                    if (needsLatexParensInPowBase(c, b))
                        bStr = strCat("\\left(", bStr, "\\right)");
                    const keel::String expStr =
                        posRe.den() == BigInt(1)
                            ? posRe.num().to_string()
                            : strCat("\\frac{", posRe.num().to_string(), "}{",
                                     posRe.den().to_string(), "}");
                    denFacs.emplace_back(strCat(bStr, "^{", expStr, "}"), false);
                }
                continue;
            }
            numFacs.emplace_back(to_latex(c, f), c.kind(f) == NodeKind::Add);
        }

        auto joinFactors =
            [&](keel::ArrayRef<keel::Pair<keel::String, bool>> facs)
            -> keel::String {
            if (facs.empty())
                return keel::String::from("1");
            keel::String out;
            for (keel::usize i = 0; i < facs.size(); ++i) {
                if (i > 0)
                    out.push_back(' ');
                if (facs.size() > 1 && facs[i].second) {
                    out.append("\\left(");
                    out.append(facs[i].first);
                    out.append("\\right)");
                } else {
                    out.append(facs[i].first);
                }
            }
            return out;
        };

        const keel::String numStr = joinFactors(numFacs);
        if (!denFacs.empty()) {
            const keel::String denStr = joinFactors(denFacs);
            return strCat(sign < 0 ? "-" : "", "\\frac{", numStr, "}{",
                          denStr, "}");
        }
        return strCat(sign < 0 ? "-" : "", numStr);
    }
    case NodeKind::Pow: {
        const Expr b = c.child(e, 0);
        const Expr ex = c.child(e, 1);
        if (c.kind(ex) == NodeKind::Number) {
            const Rational &re = c.number_value(ex);
            if (re == Rational(1, 2))
                return strCat("\\sqrt{", to_latex(c, b), "}");
            if (re == Rational(-1, 2))
                return strCat("\\frac{1}{\\sqrt{", to_latex(c, b), "}}");
            if (re.signum() < 0) {
                const Rational posRe = -re;
                keel::String bStr = to_latex(c, b);
                if (posRe == Rational(1, 1))
                    return strCat("\\frac{1}{", bStr, "}");
                if (needsLatexParensInPowBase(c, b))
                    bStr = strCat("\\left(", bStr, "\\right)");
                const keel::String expStr =
                    posRe.den() == BigInt(1)
                        ? posRe.num().to_string()
                        : strCat("\\frac{", posRe.num().to_string(), "}{",
                                 posRe.den().to_string(), "}");
                return strCat("\\frac{1}{", bStr, "^{", expStr, "}}");
            }
        }
        keel::String bStr = to_latex(c, b);
        if (needsLatexParensInPowBase(c, b))
            bStr = strCat("\\left(", bStr, "\\right)");
        return strCat(bStr, "^{", to_latex(c, ex), "}");
    }
    case NodeKind::Func: {
        const keel::StringRef fn = c.func_name(e);
        if (c.child_count(e) == 1) {
            const keel::String a0 = to_latex(c, c.child(e, 0));
            if (fn == "sqrt")
                return strCat("\\sqrt{", a0, "}");
            if (fn == "abs")
                return strCat("\\left|", a0, "\\right|");
            if (fn == "gamma")
                return strCat("\\Gamma\\left(", a0, "\\right)");
            if (fn == "zeta")
                return strCat("\\zeta\\left(", a0, "\\right)");
            if (fn == "asin")
                return strCat("\\arcsin\\left(", a0, "\\right)");
            if (fn == "acos")
                return strCat("\\arccos\\left(", a0, "\\right)");
            if (fn == "atan")
                return strCat("\\arctan\\left(", a0, "\\right)");
            if (fn == "sin" || fn == "cos" || fn == "tan" || fn == "cot" ||
                fn == "sec" || fn == "csc" || fn == "sinh" || fn == "cosh" ||
                fn == "tanh" || fn == "coth" || fn == "log" || fn == "ln" ||
                fn == "exp") {
                return strCat("\\", fn, "\\left(", a0, "\\right)");
            }
        }
        keel::String args;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            if (i > 0)
                args.append(", ");
            args.append(to_latex(c, c.child(e, i)));
        }
        return strCat("\\operatorname{", fn, "}\\left(", args, "\\right)");
    }
    }
    return keel::String();
}

namespace {

keel::String toCCodeRec(const Ctx &c, Expr e, keel::i32 parentPrec)
{
    if (e.is_null())
        return keel::String::from("0.0");

    switch (c.kind(e)) {
    case NodeKind::Number: {
        const Rational &rv = c.number_value(e);
        if (rv.den() == BigInt(1)) {
            keel::String s = strCat(rv.num().to_string(), ".0");
            return (rv.signum() < 0 && parentPrec > 1) ? strCat("(", s, ")") : keel::move(s);
        }
        return strCat("(", rv.num().to_string(), ".0 / ", rv.den().to_string(), ".0)");
    }
    case NodeKind::Symbol: {
        const keel::StringRef name = c.symbol_name(e);
        if (name == "pi")
            return keel::String::from("keel::kPi");
        if (name == "e")
            return keel::String::from("keel::kE");
        return keel::String::from(name);
    }
    case NodeKind::RootOf:
        return keel::String::from("0.0");
    case NodeKind::Add: {
        keel::String out;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const keel::String t = toCCodeRec(c, c.child(e, i), 1);
            if (i == 0) {
                out.append(t);
            } else if (!t.empty() && t[0] == '-') {
                out.append(" - ");
                out.append(t.substr(1));
            } else {
                out.append(" + ");
                out.append(t);
            }
        }
        return parentPrec > 1 ? strCat("(", out, ")") : keel::move(out);
    }
    case NodeKind::Mul: {
        keel::String out;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            if (i > 0)
                out.append(" * ");
            out.append(toCCodeRec(c, c.child(e, i), 2));
        }
        return parentPrec > 2 ? strCat("(", out, ")") : keel::move(out);
    }
    case NodeKind::Pow: {
        const Expr b = c.child(e, 0);
        const Expr ex = c.child(e, 1);
        if (c.kind(ex) == NodeKind::Number) {
            const Rational &re = c.number_value(ex);
            if (re == Rational(1, 2))
                return strCat("std::sqrt(", toCCodeRec(c, b, 0), ")");
            if (re == Rational(-1, 2))
                return strCat("(1.0 / std::sqrt(", toCCodeRec(c, b, 0), "))");
            if (re == Rational(-1, 1))
                return strCat("(1.0 / ", toCCodeRec(c, b, 3), ")");
        }
        return strCat("std::pow(", toCCodeRec(c, b, 0), ", ",
                      toCCodeRec(c, ex, 0), ")");
    }
    case NodeKind::Func: {
        const keel::StringRef fn = c.func_name(e);
        keel::String args;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            if (i > 0)
                args.append(", ");
            args.append(toCCodeRec(c, c.child(e, i), 0));
        }
        if (fn == "sin" || fn == "cos" || fn == "tan" || fn == "asin" ||
            fn == "acos" || fn == "atan" || fn == "sinh" || fn == "cosh" ||
            fn == "tanh" || fn == "asinh" || fn == "acosh" || fn == "atanh" ||
            fn == "exp" || fn == "log" || fn == "sqrt" || fn == "erf" ||
            fn == "erfc" || fn == "tgamma" || fn == "lgamma") {
            return strCat("std::", fn, "(", args, ")");
        }
        if (fn == "abs")
            return strCat("std::fabs(", args, ")");
        if (fn == "gamma")
            return strCat("std::tgamma(", args, ")");
        if (fn == "loggamma")
            return strCat("std::lgamma(", args, ")");
        return strCat(fn, "(", args, ")");
    }
    }
    return keel::String::from("0.0");
}

} // namespace

keel::String to_c_code(const Ctx &c, Expr e, Allocator* alloc)
{
    keel::String res = toCCodeRec(c, e, 0);
    if (alloc) {
        return keel::String::from(res.as_ref(), alloc);
    }
    return res;
}

} // namespace stem::cas
