#include "keel/core.h"
#include "keel/cas/transform/laplace.h"

#include "keel/cas/core/simplify.h"
#include "keel/cas/integrate/ratint.h"
#include "keel/cas/linalg/symmatrix.h"
#include "keel/cas/poly/zassenhaus.h"

#include "keel/array.h"
#include "keel/string.h"

#include "cas_internal.h"

namespace keel::cas {
namespace {

bool checkLaplaceBudget(const Ctx &c, Budget *budget, keel::String &reasonOut)
{
    if (!budget)
        return true;
    if (!budget->step() || !budget->record_arena_bytes(c.node_count() * 32)) {
        reasonOut.assign(budget->status() == BudgetStatus::StepExhausted
                        ? "step budget exhausted"
                        : "arena byte budget exhausted");
        return false;
    }
    return true;
}

bool mentionsSymbol(const Ctx &c, Expr e, Expr var)
{
    if (e.is_null())
        return false;
    if (e == var)
        return true;
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        if (mentionsSymbol(c, c.child(e, i), var))
            return true;
    return false;
}

BigInt factorialBigInt(keel::i64 n)
{
    BigInt acc(1);
    for (keel::i64 k = 2; k <= n; ++k)
        acc *= BigInt(k);
    return acc;
}

// Coefficient (2k)! / (4^k * k!) in Gamma(k + 1/2) = coeff * sqrt(pi).
Rational halfIntGammaCoeff(keel::i64 k)
{
    const BigInt num = factorialBigInt(2 * k);
    const BigInt den =
        BigInt::pow_u64(BigInt(4), keel::as<keel::u64>(k)) *
        factorialBigInt(k);
    return Rational(num, den);
}

// Factor a positive rational v^(exp) into canonical prime-base powers
// prod_i p_i^(k_i * exp) so that e.g. 4^(1/2) -> 2 and 8^(1/2) -> 2*2^(1/2).
Expr factorPosRationalPower(Ctx &c, const Rational &v, const Rational &exp)
{
    if (v == Rational(keel::i64{1}) || exp.is_zero())
        return c.one();
    keel::Array<Expr> parts;
    for (const auto &pk : detail::factorize_or_empty(v.num())) {
        parts.push_back(c.pow(
            c.number(Rational(pk.prime, BigInt(1))),
            c.number(exp * Rational(keel::as<keel::i64>(pk.exponent)))));
    }
    for (const auto &pk : detail::factorize_or_empty(v.den())) {
        parts.push_back(c.pow(
            c.number(Rational(pk.prime, BigInt(1))),
            c.number(-exp * Rational(keel::as<keel::i64>(pk.exponent)))));
    }
    return parts.empty() ? c.one() : c.mul(parts);
}

// Decompose e = c0 + c1 * var where c0, c1 are free of var.
bool extractLinearInVar(Ctx &c, Expr e, Expr var, Expr &c0Out, Expr &c1Out)
{
    if (!mentionsSymbol(c, e, var)) {
        c0Out = e;
        c1Out = c.zero();
        return true;
    }
    if (e == var) {
        c0Out = c.zero();
        c1Out = c.one();
        return true;
    }
    const Expr ex = c.expand(e);
    if (!mentionsSymbol(c, ex, var)) {
        c0Out = ex;
        c1Out = c.zero();
        return true;
    }
    if (ex == var) {
        c0Out = c.zero();
        c1Out = c.one();
        return true;
    }
    if (c.kind(ex) == NodeKind::Mul) {
        keel::Array<Expr> others;
        keel::i32 varCount = 0;
        for (keel::usize i = 0; i < c.child_count(ex); ++i) {
            const Expr ch = c.child(ex, i);
            if (ch == var) {
                ++varCount;
            } else if (!mentionsSymbol(c, ch, var)) {
                others.push_back(ch);
            } else {
                return false;
            }
        }
        if (varCount == 1) {
            c0Out = c.zero();
            c1Out = others.empty() ? c.one() : c.mul(others);
            return true;
        }
        return false;
    }
    if (c.kind(ex) == NodeKind::Add) {
        keel::Array<Expr> c0Terms;
        keel::Array<Expr> c1Terms;
        for (keel::usize i = 0; i < c.child_count(ex); ++i) {
            Expr sub0, sub1;
            if (!extractLinearInVar(c, c.child(ex, i), var, sub0, sub1))
                return false;
            if (!c.is_zero(sub0))
                c0Terms.push_back(sub0);
            if (!c.is_zero(sub1))
                c1Terms.push_back(sub1);
        }
        c0Out = c0Terms.empty() ? c.zero() : c.add(c0Terms);
        c1Out = c1Terms.empty() ? c.zero() : c.add(c1Terms);
        return true;
    }
    return false;
}

// Decompose e = c0 + c1 * var + c2 * var^2 where c0, c1, c2 are free of var.
bool extractQuadraticInVar(Ctx &c, Expr e, Expr var, Expr &c0Out, Expr &c1Out,
                           Expr &c2Out)
{
    const Expr ex = c.expand(e);
    auto matchMonomial = [&](Expr term, keel::i32 &degOut, Expr &coeffOut) -> bool {
        if (!mentionsSymbol(c, term, var)) {
            degOut = 0;
            coeffOut = term;
            return true;
        }
        if (term == var) {
            degOut = 1;
            coeffOut = c.one();
            return true;
        }
        if (c.kind(term) == NodeKind::Pow && c.child(term, 0) == var &&
            c.child(term, 1) == c.number(keel::i64{2})) {
            degOut = 2;
            coeffOut = c.one();
            return true;
        }
        if (c.kind(term) == NodeKind::Mul) {
            keel::Array<Expr> others;
            keel::i32 deg = 0;
            for (keel::usize i = 0; i < c.child_count(term); ++i) {
                const Expr ch = c.child(term, i);
                if (ch == var) {
                    deg += 1;
                } else if (c.kind(ch) == NodeKind::Pow &&
                           c.child(ch, 0) == var &&
                           c.child(ch, 1) == c.number(keel::i64{2})) {
                    deg += 2;
                } else if (!mentionsSymbol(c, ch, var)) {
                    others.push_back(ch);
                } else {
                    return false;
                }
            }
            if (deg <= 2) {
                degOut = deg;
                coeffOut = others.empty() ? c.one() : c.mul(others);
                return true;
            }
        }
        return false;
    };

    keel::Array<Expr> degTerms[3];
    if (c.kind(ex) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(ex); ++i) {
            keel::i32 d = 0;
            Expr cf;
            if (!matchMonomial(c.child(ex, i), d, cf))
                return false;
            degTerms[d].push_back(cf);
        }
    } else {
        keel::i32 d = 0;
        Expr cf;
        if (!matchMonomial(ex, d, cf))
            return false;
        degTerms[d].push_back(cf);
    }
    c0Out = degTerms[0].empty() ? c.zero() : c.add(degTerms[0]);
    c1Out = degTerms[1].empty() ? c.zero() : c.add(degTerms[1]);
    c2Out = degTerms[2].empty() ? c.zero() : c.add(degTerms[2]);
    return !c.is_zero(c2Out);
}

// Rewrite hyperbolic functions into exponentials:
//   sinh(u) -> 1/2*(exp(u) - exp(-u)), cosh(u) -> 1/2*(exp(u) + exp(-u)).
Expr rewriteHypToExp(Ctx &c, Expr e, Expr var)
{
    if (e.is_null() || !mentionsSymbol(c, e, var))
        return e;
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        const keel::StringRef fn = c.func_name(e);
        if (c.child_count(e) == 1) {
            const Expr u = rewriteHypToExp(c, c.child(e, 0), var);
            const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
            if (fn == "sinh") {
                return c.mul(
                    {half, c.add({c.func("exp", u), c.neg(c.func("exp", c.neg(u)))})});
            }
            if (fn == "cosh") {
                return c.mul(
                    {half, c.add({c.func("exp", u), c.func("exp", c.neg(u))})});
            }
            return c.func(fn, u);
        }
        keel::Array<Expr> args;
        args.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            args.push_back(rewriteHypToExp(c, c.child(e, i), var));
        return c.func(fn, args);
    }
    case NodeKind::Pow:
        return c.pow(rewriteHypToExp(c, c.child(e, 0), var),
                     rewriteHypToExp(c, c.child(e, 1), var));
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(rewriteHypToExp(c, c.child(e, i), var));
        return c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids);
    }
    }
    return e;
}

// Expand products and positive integer powers of sin/cos into sums of single
// sin/cos calls via product-to-sum identities.
Expr reduceTrigProductsOnce(Ctx &c, Expr e, Expr var, bool &changed)
{
    if (e.is_null() || !mentionsSymbol(c, e, var))
        return e;
    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));

    if (c.kind(e) == NodeKind::Pow && c.kind(c.child(e, 0)) == NodeKind::Func &&
        c.kind(c.child(e, 1)) == NodeKind::Number) {
        const keel::StringRef fn = c.func_name(c.child(e, 0));
        const Expr u = c.child(c.child(e, 0), 0);
        keel::i64 k = 0;
        if ((fn == "sin" || fn == "cos" || fn == "sinh" || fn == "cosh") &&
            c.number_value(c.child(e, 1)).den() == BigInt(1) &&
            detail::fits_i64_into(c.number_value(c.child(e, 1)).num(), k) && k >= 2 &&
            k <= 12) {
            changed = true;
            const Expr twoU = c.mul({c.number(keel::i64{2}), u});
            Expr sq;
            if (fn == "sin") {
                sq = c.mul({half, c.add({c.one(), c.neg(c.func("cos", twoU))})});
            } else if (fn == "cos") {
                sq = c.mul({half, c.add({c.one(), c.func("cos", twoU)})});
            } else if (fn == "sinh") {
                sq = c.mul(
                    {half, c.add({c.func("cosh", twoU), c.neg(c.one())})});
            } else {
                sq = c.mul({half, c.add({c.func("cosh", twoU), c.one()})});
            }
            if (k == 2)
                return sq;
            return c.mul({sq, c.pow(c.child(e, 0), c.number(k - 2))});
        }
    }

    if (c.kind(e) == NodeKind::Mul) {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(reduceTrigProductsOnce(c, c.child(e, i), var, changed));
        if (changed)
            return c.expand(c.mul(kids));

        keel::i32 idx1 = -1, idx2 = -1;
        bool hypPair = false;
        for (keel::usize i = 0; i < kids.size(); ++i) {
            if (c.kind(kids[i]) == NodeKind::Func &&
                mentionsSymbol(c, kids[i], var)) {
                const keel::StringRef fn = c.func_name(kids[i]);
                if (fn == "sin" || fn == "cos") {
                    if (idx1 < 0) {
                        idx1 = keel::as<keel::i32>(i);
                        hypPair = false;
                    } else if (!hypPair) {
                        idx2 = keel::as<keel::i32>(i);
                        break;
                    }
                } else if (fn == "sinh" || fn == "cosh") {
                    if (idx1 < 0) {
                        idx1 = keel::as<keel::i32>(i);
                        hypPair = true;
                    } else if (hypPair) {
                        idx2 = keel::as<keel::i32>(i);
                        break;
                    }
                }
            }
        }
        if (idx1 >= 0 && idx2 >= 0) {
            changed = true;
            const Expr f1 = kids[keel::as<keel::usize>(idx1)];
            const Expr f2 = kids[keel::as<keel::usize>(idx2)];
            const keel::StringRef fn1 = c.func_name(f1);
            const keel::StringRef fn2 = c.func_name(f2);
            const Expr u = c.child(f1, 0);
            const Expr v = c.child(f2, 0);
            const Expr uPlusV = c.add({u, v});
            const Expr uMinusV = c.add({u, c.neg(v)});
            Expr pairSum;
            if (!hypPair) {
                if (fn1 == "sin" && fn2 == "cos") {
                    pairSum = c.mul({half, c.add({c.func("sin", uPlusV),
                                                  c.func("sin", uMinusV)})});
                } else if (fn1 == "cos" && fn2 == "sin") {
                    pairSum = c.mul(
                        {half, c.add({c.func("sin", uPlusV),
                                      c.neg(c.func("sin", uMinusV))})});
                } else if (fn1 == "sin" && fn2 == "sin") {
                    pairSum = c.mul(
                        {half, c.add({c.func("cos", uMinusV),
                                      c.neg(c.func("cos", uPlusV))})});
                } else {
                    pairSum = c.mul({half, c.add({c.func("cos", uMinusV),
                                                  c.func("cos", uPlusV)})});
                }
            } else {
                if (fn1 == "sinh" && fn2 == "cosh") {
                    pairSum = c.mul({half, c.add({c.func("sinh", uPlusV),
                                                  c.func("sinh", uMinusV)})});
                } else if (fn1 == "cosh" && fn2 == "sinh") {
                    pairSum = c.mul(
                        {half, c.add({c.func("sinh", uPlusV),
                                      c.neg(c.func("sinh", uMinusV))})});
                } else if (fn1 == "sinh" && fn2 == "sinh") {
                    pairSum = c.mul(
                        {half, c.add({c.func("cosh", uPlusV),
                                      c.neg(c.func("cosh", uMinusV))})});
                } else {
                    pairSum = c.mul({half, c.add({c.func("cosh", uPlusV),
                                                  c.func("cosh", uMinusV)})});
                }
            }
            keel::Array<Expr> rest;
            rest.push_back(pairSum);
            for (keel::usize i = 0; i < kids.size(); ++i) {
                if (keel::as<keel::i32>(i) != idx1 && keel::as<keel::i32>(i) != idx2)
                    rest.push_back(kids[i]);
            }
            return c.expand(c.mul(rest));
        }
        return c.mul(kids);
    }

    if (c.kind(e) == NodeKind::Add) {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(reduceTrigProductsOnce(c, c.child(e, i), var, changed));
        return c.add(kids);
    }
    return e;
}

LaplaceResult laplaceRec(Ctx &c, Expr f, Expr t, Expr s, Budget *budget,
                         keel::i32 depth)
{
    LaplaceResult out;
    if (!checkLaplaceBudget(c, budget, out.reason))
        return out;
    if (depth > 8) {
        out.reason.assign("maximum Laplace recursion depth exceeded");
        return out;
    }

    if (c.is_zero(f)) {
        out.status = LaplaceResult::Status::ProvedSymbolic;
        out.expr = c.zero();
        return out;
    }

    // 0a. Relational equation: L{LHS == RHS} = L{LHS} == L{RHS}.
    if (c.kind(f) == NodeKind::Func && c.func_name(f) == "__eq" &&
        c.child_count(f) == 2) {
        LaplaceResult lhsR = laplaceRec(c, c.child(f, 0), t, s, budget, depth + 1);
        if (!lhsR.is_proved())
            return lhsR;
        LaplaceResult rhsR = laplaceRec(c, c.child(f, 1), t, s, budget, depth + 1);
        if (!rhsR.is_proved())
            return rhsR;
        out.status = LaplaceResult::Status::ProvedSymbolic;
        out.expr = c.func("__eq", lhsR.expr, rhsR.expr);
        return out;
    }

    // 0b. Symbolic derivative of an abstract function:
    //     L{diff(y(t), t, k)}(s) = s^k * L{y(t)}(s) - sum_{j=0}^{k-1} s^(k-1-j) * D^j y(0).
    if (c.kind(f) == NodeKind::Func && c.func_name(f) == "diff" &&
        (c.child_count(f) == 2 || c.child_count(f) == 3) &&
        c.child(f, 1) == t) {
        keel::i64 order = 1;
        bool validOrder = true;
        if (c.child_count(f) == 3) {
            const Expr ordExpr = c.child(f, 2);
            if (c.kind(ordExpr) == NodeKind::Number &&
                c.number_value(ordExpr).den() == BigInt(1) &&
                detail::fits_i64_into(c.number_value(ordExpr).num(), order) &&
                order >= 1 && order <= 6) {
                validOrder = true;
            } else {
                validOrder = false;
            }
        }
        if (validOrder) {
            const Expr yExpr = c.child(f, 0);
            LaplaceResult ly = laplaceRec(c, yExpr, t, s, budget, depth + 1);
            if (ly.is_proved()) {
                keel::Array<Expr> terms;
                terms.push_back(c.mul({c.pow(s, c.number(order)), ly.expr}));
                for (keel::i64 j = 0; j < order; ++j) {
                    Expr icVal;
                    if (j == 0) {
                        icVal = c.subs(yExpr, t, c.zero());
                    } else if (j == 1) {
                        icVal = c.subs(c.func("diff", yExpr, t), t, c.zero());
                    } else {
                        icVal = c.subs(c.func("diff", {yExpr, t, c.number(j)}), t, c.zero());
                    }
                    const keel::i64 sPow = order - 1 - j;
                    const Expr sFactor = (sPow == 0) ? c.one() : c.pow(s, c.number(sPow));
                    terms.push_back(c.neg(c.mul({sFactor, icVal})));
                }
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.add(terms);
                return out;
            }
        }
    }

    // 1. Constant (free of t): L{C}(s) = C / s.
    if (!mentionsSymbol(c, f, t)) {
        out.status = LaplaceResult::Status::ProvedSymbolic;
        out.expr = c.div(f, s);
        return out;
    }

    // 2. Linearity over Add: L{sum f_i}(s) = sum L{f_i}(s).
    if (c.kind(f) == NodeKind::Add) {
        keel::Array<Expr> parts;
        parts.reserve(c.child_count(f));
        for (keel::usize i = 0; i < c.child_count(f); ++i) {
            LaplaceResult ri =
                laplaceRec(c, c.child(f, i), t, s, budget, depth + 1);
            if (!ri.is_proved())
                return ri;
            parts.push_back(ri.expr);
        }
        out.status = LaplaceResult::Status::ProvedSymbolic;
        out.expr = c.add(parts);
        return out;
    }

    // 3. Direct variable t: L{t}(s) = 1 / s^2.
    if (f == t) {
        out.status = LaplaceResult::Status::ProvedSymbolic;
        out.expr = c.pow(s, c.number(keel::i64{-2}));
        return out;
    }

    // 4. Power of t: t^n (integer n >= 0) or t^(k - 1/2) (half-integer k >= 0).
    if (c.kind(f) == NodeKind::Pow && c.child(f, 0) == t &&
        c.kind(c.child(f, 1)) == NodeKind::Number) {
        const Rational &re = c.number_value(c.child(f, 1));
        keel::i64 n = 0;
        if (re.den() == BigInt(1) && detail::fits_i64_into(re.num(), n) && n >= 0 &&
            n <= 64) {
            out.status = LaplaceResult::Status::ProvedSymbolic;
            out.expr = c.mul({c.number(Rational(factorialBigInt(n), BigInt(1))),
                           c.pow(s, c.number(-(n + 1)))});
            return out;
        }
        keel::i64 num2 = 0;
        if (re.den() == BigInt(2) && detail::fits_i64_into(re.num(), num2) && num2 >= -1 &&
            num2 <= 63) {
            // re = (2*k - 1)/2 -> k = (num2 + 1)/2 >= 0
            const keel::i64 k = (num2 + 1) / 2;
            const Rational coeff = halfIntGammaCoeff(k);
            const Expr sqrtPi = c.pow(
                c.symbol("pi"), c.number(Rational(keel::i64{1}, BigInt(2))));
            out.status = LaplaceResult::Status::ProvedSymbolic;
            out.expr = c.mul({c.number(coeff), sqrtPi,
                           c.pow(s, c.number(Rational(-(2 * k + 1), BigInt(2))))});
            return out;
        }
    }

    // 5. Elementary Func of linear argument phi + w*t: exp, sin, cos, sinh, cosh, sqrt.
    if (c.kind(f) == NodeKind::Func && c.child_count(f) == 1) {
        const keel::StringRef fn = c.func_name(f);
        const Expr arg = c.child(f, 0);
        if (fn == "sqrt") {
            return laplaceRec(
                c,
                c.pow(arg, c.number(Rational(keel::i64{1}, BigInt(2)))), t,
                s, budget, depth + 1);
        }
        Expr phi, w;
        if (extractLinearInVar(c, arg, t, phi, w) && !c.is_zero(w)) {
            const Expr s2 = c.pow(s, c.number(keel::i64{2}));
            const Expr w2 = c.pow(w, c.number(keel::i64{2}));
            if (fn == "exp") {
                const Expr shiftDen = c.add({s, c.neg(w)});
                const Expr pref =
                    c.is_zero(phi) ? c.one() : c.func("exp", phi);
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.div(pref, shiftDen);
                return out;
            }
            if (fn == "sin") {
                const Expr den = c.add({s2, w2});
                const Expr num =
                    c.is_zero(phi)
                        ? w
                        : c.add({c.mul({c.func("sin", phi), s}),
                                 c.mul({c.func("cos", phi), w})});
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.div(num, den);
                return out;
            }
            if (fn == "cos") {
                const Expr den = c.add({s2, w2});
                const Expr num =
                    c.is_zero(phi)
                        ? s
                        : c.add({c.mul({c.func("cos", phi), s}),
                                 c.neg(c.mul({c.func("sin", phi), w}))});
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.div(num, den);
                return out;
            }
            if (fn == "sinh") {
                const Expr den = c.add({s2, c.neg(w2)});
                const Expr num =
                    c.is_zero(phi)
                        ? w
                        : c.add({c.mul({c.func("sinh", phi), s}),
                                 c.mul({c.func("cosh", phi), w})});
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.div(num, den);
                return out;
            }
            if (fn == "cosh") {
                const Expr den = c.add({s2, c.neg(w2)});
                const Expr num =
                    c.is_zero(phi)
                        ? s
                        : c.add({c.mul({c.func("cosh", phi), s}),
                                 c.mul({c.func("sinh", phi), w})});
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.div(num, den);
                return out;
            }
            if (fn == "heaviside" || fn == "dirac") {
                // w*t + phi = w*(t - a), a = -phi / w.
                bool wPos = (w == c.one());
                if (!wPos && c.kind(w) == NodeKind::Number &&
                    c.number_value(w).signum() > 0) {
                    wPos = true;
                }
                if (wPos) {
                    const Expr a = c.simplify(c.neg(c.div(phi, w)));
                    bool aNeg = (c.kind(a) == NodeKind::Number &&
                                 c.number_value(a).signum() < 0);
                    if (fn == "heaviside") {
                        out.status = LaplaceResult::Status::ProvedSymbolic;
                        if (aNeg || c.is_zero(a)) {
                            out.expr = c.div(c.one(), s);
                        } else {
                            out.expr = c.div(c.func("exp", c.neg(c.mul({a, s}))), s);
                        }
                        return out;
                    }
                    // dirac(w*(t - a)) = (1/w)*dirac(t - a)
                    if (!aNeg) {
                        out.status = LaplaceResult::Status::ProvedSymbolic;
                        const Expr expPart = c.is_zero(a)
                                                 ? c.one()
                                                 : c.func("exp", c.neg(c.mul({a, s})));
                        out.expr = c.div(expPart, w);
                        return out;
                    }
                }
            }
        }
        // Abstract symbolic function (e.g. y(t) from syms y(t)): return unevaluated laplace(y(t), t, s).
        if (c.child_count(f) == 1 && c.child(f, 0) == t) {
            const keel::StringRef fname = c.func_name(f);
            const bool isKnownBuiltin =
                fname == "exp" || fname == "log" || fname == "sqrt" || fname == "abs" || fname == "sign" ||
                fname == "sin" || fname == "cos" || fname == "tan" || fname == "asin" || fname == "acos" || fname == "atan" ||
                fname == "sinh" || fname == "cosh" || fname == "tanh" || fname == "asinh" || fname == "acosh" || fname == "atanh" ||
                fname == "erf" || fname == "erfc" || fname == "erfi" || fname == "gamma" || fname == "heaviside" ||
                fname == "dirac" || fname == "zeta" || fname == "Ei" || fname == "laplace" || fname == "ilaplace";
            if (!isKnownBuiltin) {
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.func("laplace", {f, t, s});
                return out;
            }
        }
    }

    // 6. Product rules in Mul:
    //    - Second shifting theorem: L{heaviside(t - a) * g(t)}(s) = exp(-a*s) * L{g(t + a)}(s)
    //    - Dirac sifting: L{dirac(t - a) * g(t)}(s) = g(a) * exp(-a*s)
    //    - Factor out t-free constants: L{C * g(t)} = C * L{g(t)}(s)
    //    - First shifting theorem: L{exp(phi + a*t) * g(t)}(s) = exp(phi) * G(s - a)
    //    - Frequency differentiation: L{t^n * g(t)}(s) = (-1)^n d^n/ds^n G(s)
    if (c.kind(f) == NodeKind::Mul) {
        // 6a. Check for heaviside(w*t + phi) or dirac(w*t + phi) factor first.
        for (keel::usize i = 0; i < c.child_count(f); ++i) {
            const Expr ch = c.child(f, i);
            if (c.kind(ch) != NodeKind::Func)
                continue;
            const keel::StringRef fn = c.func_name(ch);
            if (fn != "heaviside" && fn != "dirac")
                continue;
            Expr phi, w;
            if (!extractLinearInVar(c, c.child(ch, 0), t, phi, w))
                continue;
            bool wPos = (w == c.one()) ||
                        (c.kind(w) == NodeKind::Number && c.number_value(w).signum() > 0);
            if (!wPos)
                continue;
            const Expr a = c.simplify(c.neg(c.div(phi, w)));
            const bool aNeg = (c.kind(a) == NodeKind::Number &&
                               c.number_value(a).signum() < 0);
            keel::Array<Expr> rest;
            rest.reserve(c.child_count(f) - 1);
            for (keel::usize j = 0; j < c.child_count(f); ++j) {
                if (j != i)
                    rest.push_back(c.child(f, j));
            }
            const Expr g = rest.empty() ? c.one() : (rest.size() == 1 ? rest[0] : c.mul(rest));
            if (fn == "heaviside") {
                if (aNeg || c.is_zero(a)) {
                    return laplaceRec(c, g, t, s, budget, depth + 1);
                }
                const Expr gShift = c.simplify(c.subs(g, t, c.add({t, a})));
                const LaplaceResult sub = laplaceRec(c, gShift, t, s, budget, depth + 1);
                if (sub.is_proved()) {
                    out.status = LaplaceResult::Status::ProvedSymbolic;
                    out.expr = c.mul({c.func("exp", c.neg(c.mul({a, s}))), sub.expr});
                    return out;
                }
            } else if (!aNeg) {
                const Expr ga = c.simplify(c.subs(g, t, a));
                const Expr expPart = c.is_zero(a)
                                         ? c.one()
                                         : c.func("exp", c.neg(c.mul({a, s})));
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.div(c.mul({ga, expPart}), w);
                return out;
            }
        }
        keel::Array<Expr> constFactors;
        keel::Array<Expr> expPhis;
        keel::Array<Expr> expShifts;
        keel::i64 tPow = 0;
        keel::Array<Expr> otherFactors;

        for (keel::usize i = 0; i < c.child_count(f); ++i) {
            const Expr ch = c.child(f, i);
            if (!mentionsSymbol(c, ch, t)) {
                constFactors.push_back(ch);
                continue;
            }
            if (ch == t) {
                tPow += 1;
                continue;
            }
            if (c.kind(ch) == NodeKind::Pow && c.child(ch, 0) == t &&
                c.kind(c.child(ch, 1)) == NodeKind::Number) {
                const Rational &re = c.number_value(c.child(ch, 1));
                keel::i64 k = 0;
                if (re.den() == BigInt(1) && detail::fits_i64_into(re.num(), k) && k >= 1 &&
                    k <= 16) {
                    tPow += k;
                    continue;
                }
            }
            if (c.kind(ch) == NodeKind::Func && c.func_name(ch) == "exp") {
                Expr phi, a;
                if (extractLinearInVar(c, c.child(ch, 0), t, phi, a)) {
                    if (!c.is_zero(phi))
                        expPhis.push_back(phi);
                    if (!c.is_zero(a))
                        expShifts.push_back(a);
                    continue;
                }
            }
            otherFactors.push_back(ch);
        }

        if (!expPhis.empty()) {
            constFactors.push_back(c.func("exp", c.add(expPhis)));
        }

        if (!constFactors.empty() || !expShifts.empty() ||
            (tPow > 0 && !otherFactors.empty()) ||
            (tPow > 0 && otherFactors.empty() && !expShifts.empty())) {
            const Expr coreT =
                otherFactors.empty()
                    ? (tPow > 0 ? c.pow(t, c.number(tPow)) : c.one())
                    : (otherFactors.size() == 1 ? otherFactors[0]
                                                : c.mul(otherFactors));
            const bool applyDiffAfter = (tPow > 0 && !otherFactors.empty());

            const LaplaceResult coreRes =
                laplaceRec(c, coreT, t, s, budget, depth + 1);
            if (coreRes.is_proved()) {
                Expr G = coreRes.expr;
                if (applyDiffAfter) {
                    for (keel::i64 k = 0; k < tPow; ++k)
                        G = c.diff(G, s);
                    if (tPow % 2 != 0)
                        G = c.neg(G);
                }
                if (!expShifts.empty()) {
                    const Expr totalShift = c.add(expShifts);
                    G = c.subs(G, s, c.add({s, c.neg(totalShift)}));
                }
                if (!constFactors.empty()) {
                    constFactors.push_back(G);
                    G = c.mul(constFactors);
                }
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = G;
                return out;
            }
        }
    }

    // 7. Expand polynomial/exponential products or powers (e.g. (t + 1)^2, sinh^2(t)).
    const Expr expanded = c.expand(f);
    if (expanded != f) {
        LaplaceResult rExp =
            laplaceRec(c, expanded, t, s, budget, depth + 1);
        if (rExp.is_proved())
            return rExp;
    }

    // 8. Reduce products/powers of sin/cos via product-to-sum identities, and
    //    rewrite remaining hyperbolic products/powers into exponentials.
    bool trigChanged = false;
    Expr trigReduced = expanded;
    for (keel::i32 pass = 0; pass < 6; ++pass) {
        bool stepChanged = false;
        trigReduced = reduceTrigProductsOnce(c, trigReduced, t, stepChanged);
        if (!stepChanged)
            break;
        trigChanged = true;
    }
    if (trigChanged) {
        LaplaceResult rTrig =
            laplaceRec(c, trigReduced, t, s, budget, depth + 1);
        if (rTrig.is_proved())
            return rTrig;
    }

    const Expr hypExp = c.expand(rewriteHypToExp(c, trigReduced, t));
    if (hypExp != trigReduced) {
        LaplaceResult rHyp =
            laplaceRec(c, hypExp, t, s, budget, depth + 1);
        if (rHyp.is_proved())
            return rHyp;
    }

    out.reason.assign("outside elementary Laplace transform domain");
    return out;
}

// Invert a single partial fraction term R(s) / P(s)^j over Q[s], where
// deg(R) < deg(P) and P is monic irreducible of degree 1 or 2.
bool invertPartialFractionTerm(Ctx &c, const UPoly &R, const UPoly &P, keel::i32 j,
                               Expr t, Expr &outTerm)
{
    if (R.is_zero()) {
        outTerm = c.zero();
        return true;
    }
    if (P.deg() == 1) {
        // P(s) = s + p0 => pole at r = -p0.
        // L^{-1}{c0 / (s - r)^j} = c0 * t^(j-1) / (j-1)! * exp(r*t).
        const Rational c0 = R.coeff(0);
        const Rational r = -P.coeff(0);
        const Rational coef = c0 / Rational(factorialBigInt(j - 1), BigInt(1));
        keel::Array<Expr> factors;
        factors.push_back(c.number(coef));
        if (j > 1)
            factors.push_back(c.pow(t, c.number(keel::as<keel::i64>(j - 1))));
        if (!r.is_zero())
            factors.push_back(c.func("exp", c.mul({c.number(r), t})));
        outTerm = c.mul(factors);
        return true;
    }
    if (P.deg() == 2 && (j == 1 || j == 2)) {
        // P(s) = s^2 + b*s + c0 = (s - alpha)^2 + Delta
        const Rational b = P.coeff(1);
        const Rational c0 = P.coeff(0);
        const Rational alpha = -b / Rational(keel::i64{2});
        const Rational delta = c0 - (b * b) / Rational(keel::i64{4});
        if (delta.is_zero())
            return false;

        // R(s) = beta1 * s + beta0 = A * (s - alpha) + B
        const Rational beta1 = R.coeff(1);
        const Rational beta0 = R.coeff(0);
        const Rational A = beta1;
        const Rational B = beta0 + beta1 * alpha;

        const bool isOscillatory = delta.signum() > 0;
        const Rational absDelta = isOscillatory ? delta : -delta;
        const Expr w = factorPosRationalPower(
            c, absDelta, Rational(keel::i64{1}, BigInt(2)));
        const Expr invW = factorPosRationalPower(
            c, absDelta, Rational(keel::i64{-1}, BigInt(2)));
        const Expr invW3 = factorPosRationalPower(
            c, absDelta, Rational(keel::i64{-3}, BigInt(2)));
        const Expr wt = c.mul({w, t});
        const Expr cosFn = isOscillatory ? c.func("cos", wt) : c.func("cosh", wt);
        const Expr sinFn = isOscillatory ? c.func("sin", wt) : c.func("sinh", wt);
        const Expr expFactor =
            alpha.is_zero() ? c.one()
                           : c.func("exp", c.mul({c.number(alpha), t}));

        if (j == 1) {
            keel::Array<Expr> pieces;
            if (!A.is_zero())
                pieces.push_back(c.mul({c.number(A), cosFn}));
            if (!B.is_zero())
                pieces.push_back(c.mul({c.number(B), invW, sinFn}));
            const Expr body = pieces.empty() ? c.zero() : c.add(pieces);
            outTerm = c.mul({expFactor, body});
            return true;
        }
        // j == 2:
        //   L^{-1}{(s - alpha)/((s - alpha)^2 + w^2)^2} = 1/(2*w) * t * e^(alpha*t) * sin(w*t)
        //   L^{-1}{1/((s - alpha)^2 + w^2)^2} = 1/(2*w^3) * e^(alpha*t) * (sin(w*t) - w*t*cos(w*t))
        //   L^{-1}{1/((s - alpha)^2 - w^2)^2} = 1/(2*w^3) * e^(alpha*t) * (w*t*cosh(w*t) - sinh(w*t))
        keel::Array<Expr> pieces;
        if (!A.is_zero()) {
            pieces.push_back(c.mul(
                {c.number(A / Rational(keel::i64{2})), invW, t, sinFn}));
        }
        if (!B.is_zero()) {
            const Expr inner =
                isOscillatory
                    ? c.add({sinFn, c.neg(c.mul({w, t, cosFn}))})
                    : c.add({c.mul({w, t, cosFn}), c.neg(sinFn)});
            pieces.push_back(c.mul(
                {c.number(B / Rational(keel::i64{2})), invW3, inner}));
        }
        const Expr body = pieces.empty() ? c.zero() : c.add(pieces);
        outTerm = c.mul({expFactor, body});
        return true;
    }
    return false;
}

bool tryRationalIlaplace(Ctx &c, Expr F, Expr s, Expr t, Budget *budget,
                         Expr &outF, keel::String &reasonOut)
{
    UPoly N, D;
    if (!detail::to_rational_into(c, F, s, N, D))
        return false;
    if (D.is_zero())
        return false;
    if (N.is_zero()) {
        outF = c.zero();
        return true;
    }
    if (D.is_const() || N.deg() >= D.deg()) {
        reasonOut.assign("rational function is not strictly proper (deg(N) >= deg(D))");
        return false;
    }

    // Normalize D to monic and divide N by lc(D).
    const Rational lcD = D.lc();
    N = N * UPoly(Rational(keel::i64{1}) / lcD);
    D.make_monic();

    const keel::Array<UPoly> rawFactors = factor_over_q(D, budget);
    if (budget && !budget->is_ok()) {
        reasonOut.assign(budget->status() == BudgetStatus::StepExhausted
                        ? "step budget exhausted"
                        : "arena byte budget exhausted");
        return false;
    }
    if (rawFactors.empty())
        return false;

    keel::Array<keel::Pair<UPoly, keel::u64>> grouped;
    for (UPoly f : rawFactors) {
        f.make_monic();
        bool found = false;
        for (auto &kv : grouped) {
            if (kv.first == f) {
                ++kv.second;
                found = true;
                break;
            }
        }
        if (!found)
            grouped.push_back({f, 1});
    }

    // Coprime partial fraction decomposition N / prod_i P_i^{m_i} = sum_i A_i / P_i^{m_i}
    keel::Array<UPoly> primePowers;
    primePowers.reserve(grouped.size());
    for (const auto &fe : grouped)
        primePowers.push_back(fe.first.pow_u64(fe.second));

    keel::Array<UPoly> numerators(grouped.size());
    UPoly remNum = N;
    UPoly remDen = D;
    for (keel::usize i = 0; i < grouped.size(); ++i) {
        const UPoly &PiM = primePowers[i];
        if (i + 1 == grouped.size()) {
            numerators[i] = remNum;
            break;
        }
        UPoly Q, rDiv;
        UPoly::div_mod(remDen, PiM, Q, rDiv);
        // v * Q == 1 (mod PiM) since gcd(PiM, Q) = 1
        const UPoly v = UPoly::inv_mod(Q, PiM);
        const UPoly Ai = (remNum * v) % PiM;
        numerators[i] = Ai;
        UPoly nextNum, remZero;
        UPoly::div_mod(remNum - Ai * Q, PiM, nextNum, remZero);
        remNum = nextNum;
        remDen = Q;
    }

    // P_i-adic expansion of each A_i / P_i^{m_i} = sum_{j=1}^{m_i} R_{i,j} / P_i^j
    keel::Array<Expr> timeTerms;
    for (keel::usize i = 0; i < grouped.size(); ++i) {
        const UPoly &P = grouped[i].first;
        const keel::i32 m = keel::as<keel::i32>(grouped[i].second);
        UPoly cur = numerators[i];
        for (keel::i32 j = m; j >= 1; --j) {
            UPoly q, rem;
            UPoly::div_mod(cur, P, q, rem);
            if (!rem.is_zero()) {
                Expr piece;
                if (!invertPartialFractionTerm(c, rem, P, j, t, piece)) {
                    reasonOut.assign("irreducible denominator factor of degree > 2 in ilaplace");
                    return false;
                }
                timeTerms.push_back(piece);
            }
            cur = q;
        }
    }

    outF = timeTerms.empty() ? c.zero() : c.add(timeTerms);
    return true;
}

// Parametric symbolic inverse Laplace for terms with symbolic parameters
// (e.g. 1/(s - a)^n, w/(s^2 + w^2), (s + a)/((s + a)^2 + w^2), s^(-k - 1/2)).
bool tryParametricIlaplace(Ctx &c, Expr F, Expr s, Expr t, Budget *budget,
                           Expr &outF)
{
    if (budget && !budget->is_ok())
        return false;
    if (c.is_zero(F)) {
        outF = c.zero();
        return true;
    }

    // 1. Linearity over Add
    if (c.kind(F) == NodeKind::Add) {
        keel::Array<Expr> pieces;
        pieces.reserve(c.child_count(F));
        for (keel::usize i = 0; i < c.child_count(F); ++i) {
            Expr pi;
            if (!tryParametricIlaplace(c, c.child(F, i), s, t, budget, pi))
                return false;
            pieces.push_back(pi);
        }
        outF = c.add(pieces);
        return true;
    }

    // 2. Half-integer power of linear (s - a): (c0 + c1*s)^(-(2*k + 1)/2)
    if (c.kind(F) == NodeKind::Pow &&
        c.kind(c.child(F, 1)) == NodeKind::Number) {
        const Rational &re = c.number_value(c.child(F, 1));
        keel::i64 num2 = 0;
        if (re.den() == BigInt(2) && detail::fits_i64_into(re.num(), num2) && num2 <= -1 &&
            num2 >= -65 && (-num2) % 2 == 1) {
            const keel::i64 k = (-num2 - 1) / 2;
            Expr c0, c1;
            if (extractLinearInVar(c, c.child(F, 0), s, c0, c1) &&
                c1 == c.one()) {
                const Rational gammaCoeff = halfIntGammaCoeff(k);
                const Rational invCoeff = Rational(keel::i64{1}) / gammaCoeff;
                const Expr invSqrtPi = c.pow(
                    c.symbol("pi"),
                    c.number(Rational(keel::i64{-1}, BigInt(2))));
                const Expr tPow = c.pow(
                    t, c.number(Rational(2 * k - 1, BigInt(2))));
                const Expr expShift =
                    c.is_zero(c0) ? c.one()
                                 : c.func("exp", c.mul({c.neg(c0), t}));
                outF = c.mul({c.number(invCoeff), invSqrtPi, expShift, tPow});
                return true;
            }
        }
    }

    // 3. Separate s-free constant factors, numerator linear in s, and a single
    //    denominator power D(s)^(-m).
    keel::Array<Expr> constFactors;
    keel::Array<Expr> sNumFactors;
    Expr denBase;
    keel::i64 denMult = 0;

    auto inspectFactor = [&](Expr ch) -> bool {
        if (!mentionsSymbol(c, ch, s)) {
            constFactors.push_back(ch);
            return true;
        }
        if (c.kind(ch) == NodeKind::Pow &&
            c.kind(c.child(ch, 1)) == NodeKind::Number &&
            c.number_value(c.child(ch, 1)).signum() < 0) {
            const Rational &re = c.number_value(c.child(ch, 1));
            keel::i64 m = 0;
            if (re.den() == BigInt(1) && detail::fits_i64_into((-re.num()), m) && m >= 1 &&
                m <= 32) {
                if (!denBase.is_null())
                    return false; // multiple distinct denominator factors
                denBase = c.child(ch, 0);
                denMult = m;
                return true;
            }
            // Also allow single half-integer power factor with s-free cofactors
            if (sNumFactors.empty() && denBase.is_null()) {
                denBase = ch;
                denMult = -1;
                return true;
            }
            return false;
        }
        sNumFactors.push_back(ch);
        return true;
    };

    if (c.kind(F) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(F); ++i) {
            if (!inspectFactor(c.child(F, i)))
                return false;
        }
    } else {
        if (!inspectFactor(F))
            return false;
    }

    if (denMult == -1 && sNumFactors.empty() && !constFactors.empty()) {
        Expr core;
        if (!tryParametricIlaplace(c, denBase, s, t, budget, core))
            return false;
        constFactors.push_back(core);
        outF = c.mul(constFactors);
        return true;
    }

    if (denBase.is_null() || denMult < 1)
        return false;

    const Expr numExpr =
        sNumFactors.empty() ? c.one() : c.mul(sNumFactors);
    Expr beta0, beta1;
    if (!extractLinearInVar(c, numExpr, s, beta0, beta1))
        return false;

    // 3a. Linear denominator denBase = d0 + d1 * s
    Expr d0, d1;
    if (extractLinearInVar(c, denBase, s, d0, d1) && !c.is_zero(d1)) {
        if (!c.is_zero(beta1))
            return false; // not strictly proper if m == 1
        // denBase^m = d1^m * (s + d0/d1)^m, pole at r = -d0/d1
        const Expr r = c.neg(c.div(d0, d1));
        const Expr scale = c.div(
            beta0,
            c.mul({c.pow(d1, c.number(denMult)),
                   c.number(Rational(factorialBigInt(denMult - 1), BigInt(1)))}));
        keel::Array<Expr> parts = constFactors.clone();
        parts.push_back(scale);
        if (denMult > 1)
            parts.push_back(c.pow(t, c.number(denMult - 1)));
        if (!c.is_zero(r))
            parts.push_back(c.func("exp", c.mul({r, t})));
        outF = c.mul(parts);
        return true;
    }

    // 3b. Quadratic denominator denBase = q0 + q1 * s + q2 * s^2 (denMult == 1)
    if (denMult == 1) {
        Expr q0, q1, q2;
        if (extractQuadraticInVar(c, denBase, s, q0, q1, q2) &&
            !c.is_zero(q2)) {
            const Expr twoQ2 = c.mul({c.number(keel::i64{2}), q2});
            const Expr alpha = c.simplify(c.neg(c.div(q1, twoQ2)));
            // (s - alpha)^2 + Delta where Delta = q0/q2 - alpha^2
            const Expr delta = c.simplify(
                c.add({c.div(q0, q2),
                       c.neg(c.pow(alpha, c.number(keel::i64{2})))}));
            if (c.is_zero(delta)) {
                // Repeated linear pole (s - alpha)^2:
                // (beta1*(s - alpha) + (beta0 + beta1*alpha)) / (q2 * (s - alpha)^2)
                const Expr A = c.div(beta1, q2);
                const Expr B =
                    c.div(c.add({beta0, c.mul({beta1, alpha})}), q2);
                const Expr expFactor =
                    c.is_zero(alpha) ? c.one()
                                    : c.func("exp", c.mul({alpha, t}));
                const Expr body = c.add({A, c.mul({B, t})});
                keel::Array<Expr> parts = constFactors.clone();
                parts.push_back(expFactor);
                parts.push_back(body);
                outF = c.mul(parts);
                return true;
            }

            // Decide oscillatory vs hyperbolic branch:
            // If -delta is assumed positive (or delta is a negative constant/product
            // like -w^2), use cosh/sinh with w = sqrt(-delta); otherwise use cos/sin
            // with w = sqrt(delta).
            const Expr negDelta = c.simplify(c.neg(delta));
            bool isHyp = c.is_assumed_positive(negDelta) ||
                         c.is_assumed_negative(delta);
            if (!isHyp && c.kind(delta) == NodeKind::Mul &&
                c.kind(c.child(delta, 0)) == NodeKind::Number &&
                c.number_value(c.child(delta, 0)).signum() < 0) {
                isHyp = true;
            }
            const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
            const Expr wSq = isHyp ? negDelta : delta;
            Expr w = c.simplify(c.pow(wSq, half));
            // Even when wSq = w0^2 for an unconstrained symbol w0, (w0^2)^(1/2)
            // in Laplace denominator s^2 + w0^2 corresponds to frequency w0:
            if (c.kind(wSq) == NodeKind::Pow &&
                c.child(wSq, 1) == c.number(keel::i64{2})) {
                w = c.child(wSq, 0);
            }

            const Expr A = c.div(beta1, q2);
            const Expr B = c.div(c.add({beta0, c.mul({beta1, alpha})}), q2);
            const Expr wt = c.mul({w, t});
            const Expr cosFn = isHyp ? c.func("cosh", wt) : c.func("cos", wt);
            const Expr sinFn = isHyp ? c.func("sinh", wt) : c.func("sin", wt);
            const Expr expFactor =
                c.is_zero(alpha) ? c.one()
                                : c.func("exp", c.mul({alpha, t}));
            keel::Array<Expr> terms;
            if (!c.is_zero(A))
                terms.push_back(c.mul({A, cosFn}));
            if (!c.is_zero(B))
                terms.push_back(c.mul({c.div(B, w), sinFn}));
            const Expr body = terms.empty() ? c.zero() : c.add(terms);
            keel::Array<Expr> parts = constFactors.clone();
            parts.push_back(expFactor);
            parts.push_back(body);
            outF = c.mul(parts);
            return true;
        }
    }

    return false;
}

bool verifyIlaplaceRoundTrip(Ctx &c, Expr fCand, Expr origF, Expr s, Expr t,
                             Budget *budget)
{
    const LaplaceResult fwd = laplace(c, fCand, t, s, budget);
    if (!fwd.is_proved())
        return false;
    const Expr diff = c.add({fwd.expr, c.neg(origF)});
    if (c.is_zero(diff))
        return true;
    if (c.is_zero(simplify_rational_expr(c, diff)))
        return true;
    const Expr simpDiff = c.simplify(diff);
    if (c.is_zero(simpDiff))
        return true;
    return c.is_zero(simplify_rational_expr(c, simpDiff));
}

// Try second shifting theorem in s-domain:
//   L^{-1}{exp(phi - a*s) * G(s)}(t) = exp(phi) * heaviside(t - a) * g(t - a)
//   L^{-1}{exp(phi - a*s) * C}(t)    = C * exp(phi) * dirac(t - a)
// Also handles sums of shifted terms via linearity.
bool tryTimeShiftIlaplace(Ctx &c, Expr F, Expr s, Expr t, Budget *budget,
                          Expr &outF, keel::i32 depth)
{
    if (depth > 8 || F.is_null())
        return false;

    if (c.kind(F) == NodeKind::Add) {
        keel::Array<Expr> terms;
        terms.reserve(c.child_count(F));
        bool anyShift = false;
        for (keel::usize i = 0; i < c.child_count(F); ++i) {
            const Expr ch = c.child(F, i);
            Expr subOut;
            if (tryTimeShiftIlaplace(c, ch, s, t, budget, subOut, depth + 1)) {
                terms.push_back(subOut);
                anyShift = true;
            } else {
                const LaplaceResult r = ilaplace(c, ch, s, t, budget);
                if (!r.is_proved())
                    return false;
                terms.push_back(r.expr);
            }
        }
        if (!anyShift)
            return false;
        outF = c.add(terms);
        return true;
    }

    keel::Array<Expr> factors;
    if (c.kind(F) == NodeKind::Mul) {
        factors.reserve(c.child_count(F));
        for (keel::usize i = 0; i < c.child_count(F); ++i)
            factors.push_back(c.child(F, i));
    } else {
        factors.push_back(F);
    }

    keel::Array<Expr> expPhis;
    keel::Array<Expr> expCoeffs;
    keel::Array<Expr> rest;
    for (const Expr fac : factors) {
        if (c.kind(fac) == NodeKind::Func && c.func_name(fac) == "exp") {
            Expr phi, b;
            if (extractLinearInVar(c, c.child(fac, 0), s, phi, b) && !c.is_zero(b)) {
                if (!c.is_zero(phi))
                    expPhis.push_back(phi);
                expCoeffs.push_back(b);
                continue;
            }
        } else if (c.kind(fac) == NodeKind::Pow &&
                   c.kind(c.child(fac, 0)) == NodeKind::Func &&
                   c.func_name(c.child(fac, 0)) == "exp" &&
                   !mentionsSymbol(c, c.child(fac, 1), s)) {
            Expr phi, b;
            const Expr expArg = c.mul({c.child(fac, 1), c.child(c.child(fac, 0), 0)});
            if (extractLinearInVar(c, expArg, s, phi, b) && !c.is_zero(b)) {
                if (!c.is_zero(phi))
                    expPhis.push_back(phi);
                expCoeffs.push_back(b);
                continue;
            }
        }
        rest.push_back(fac);
    }

    if (expCoeffs.empty())
        return false;

    const Expr totalB = c.simplify(c.add(expCoeffs));
    if (c.is_zero(totalB))
        return false;
    // Shift delay a = -totalB (must be non-negative if numeric).
    const Expr a = c.simplify(c.neg(totalB));
    if (c.kind(a) == NodeKind::Number && c.number_value(a).signum() < 0)
        return false;

    const Expr pref = expPhis.empty() ? c.one() : c.func("exp", c.add(expPhis));
    const Expr G = rest.empty() ? c.one() : (rest.size() == 1 ? rest[0] : c.mul(rest));
    const Expr tMinusA = c.add({t, c.neg(a)});

    if (!mentionsSymbol(c, G, s)) {
        outF = c.mul({pref, G, c.func("dirac", tMinusA)});
        return true;
    }

    const LaplaceResult gRes = ilaplace(c, G, s, t, budget);
    if (!gRes.is_proved())
        return false;

    const Expr gShifted = c.subs(gRes.expr, t, tMinusA);
    outF = c.mul({pref, c.func("heaviside", tMinusA), gShifted});
    return true;
}

} // namespace

LaplaceResult laplace(Ctx &c, Expr f, Expr t, Expr s, Budget *budget)
{
    LaplaceResult out;
    if (f.is_null() || t.is_null() || s.is_null() ||
        c.kind(t) != NodeKind::Symbol || c.kind(s) != NodeKind::Symbol) {
        out.reason.assign("invalid arguments to laplace");
        return out;
    }
    out = laplaceRec(c, f, t, s, budget, 0);
    if (out.is_proved())
        out.expr = c.simplify(out.expr);
    return out;
}

LaplaceResult ilaplace(Ctx &c, Expr F, Expr s, Expr t, Budget *budget)
{
    LaplaceResult out;
    if (F.is_null() || s.is_null() || t.is_null() ||
        c.kind(s) != NodeKind::Symbol || c.kind(t) != NodeKind::Symbol) {
        out.reason.assign("invalid arguments to ilaplace");
        return out;
    }
    if (!checkLaplaceBudget(c, budget, out.reason))
        return out;

    // 1. Exact rational partial fraction path over Q(s).
    Expr cand;
    keel::String ratReason;
    if (tryRationalIlaplace(c, F, s, t, budget, cand, ratReason)) {
        if (verifyIlaplaceRoundTrip(c, cand, F, s, t, budget)) {
            out.status = LaplaceResult::Status::ProvedSymbolic;
            out.expr = c.simplify(cand);
            return out;
        }
    } else if (!ratReason.empty()) {
        out.reason.assign(ratReason);
        return out;
    }

    // 2. Parametric symbolic path (and simplified/expanded form).
    for (Expr form : {F, c.simplify(F), simplify_rational_expr(c, F)}) {
        if (tryParametricIlaplace(c, form, s, t, budget, cand)) {
            if (verifyIlaplaceRoundTrip(c, cand, F, s, t, budget)) {
                out.status = LaplaceResult::Status::ProvedSymbolic;
                out.expr = c.simplify(cand);
                return out;
            }
        }
    }

    // 3. Time-shift exponential factors: exp(-a*s) * G(s) -> heaviside(t - a) * g(t - a).
    for (Expr form : {F, c.expand(F), c.simplify(F)}) {
        if (tryTimeShiftIlaplace(c, form, s, t, budget, cand, 0)) {
            out.status = LaplaceResult::Status::ProvedSymbolic;
            out.expr = c.simplify(cand);
            return out;
        }
    }

    out.reason.assign("outside elementary inverse Laplace transform domain");
    return out;
}

} // namespace keel::cas
