// rubi/rules.cpp — discrimination-tree traversal matcher (C2 step 2).
//
// Patterns linearize prefix-order into the trie; an edge carries the
// next term's (tag, value, ARITY) and the node for the term after
// it. matchAt(node, e) tries node's edges: a wildcard binds e's
// whole subtree and resumes at `next`; a structural edge requires
// the same tag and exact arity, then walks e's children through the
// chain. Reaching a leaf selects the rule. Step-2 scope: present
// matching only (no `_.` defaults, no AC normalization - exact
// canonical arity; rules with explicit `/` cannot match since the
// DAG canonicalizes division away - their step-3 matcher twin will
// handle that).
#include "keel/core.h"
#include "keel/algo.h"
#include "stem/cas/rubi/rules.h"
#include "stem/cas/integrate/ratint.h"
#include "stem/cas/integrate/verify.h"
#include "stem/cas/poly/upoly.h"

#include "keel/static_array.h"
#include "keel/function_ref.h"
#include "keel/array.h"
#include "keel/string.h"

#include "rubi_tables_1111.inc"

#include "cas_internal.h"

using namespace keel;

namespace stem::cas::rubi {

namespace {

bool exprMatchesTerm(const RuleTables &t, Ctx &c, Expr e, Expr var,
                     keel::i32 tag, keel::i32 valId)
{
    switch (tag) {
    case as<i32>(Tag::Num): {
        if (c.kind(e) != NodeKind::Number)
            return false;
        Rational r;
        return detail::try_parse_rational(r, t.str(valId)) &&
               c.number_value(e) == r;
    }
    case as<i32>(Tag::Sym): {
        const keel::StringRef symName = t.str(valId);
        if (symName == "x" && !var.is_null())
            return e == var;
        return c.kind(e) == NodeKind::Symbol &&
               c.symbol_name(e) == symName;
    }
    case as<i32>(Tag::Head):
        return c.kind(e) == NodeKind::Func &&
               c.func_name(e) == t.str(valId);
    case as<i32>(Tag::Op): {
        // operators map onto Expr kinds; '/' canonicalizes away in
        // our DAG (a/b == a*b^-1), so patterns with explicit / are
        // matched by their canonicalized twin in step 3 - step 2
        // takes the exact kinds only.
        const keel::StringRef op = t.str(valId);
        switch (c.kind(e)) {
        case NodeKind::Add: return keel::StringRef(op) == "+";
        case NodeKind::Mul: return keel::StringRef(op) == "*";
        case NodeKind::Pow: return keel::StringRef(op) == "^";
        default: return false;
        }
    }
    default:
        return false;
    }
}

const Binding *findBinding(keel::ArrayRef<Binding> acc,
                           keel::StringRef name)
{
    for (const Binding &b : acc)
        if (b.name == name)
            return &b;
    return nullptr;
}

void upsertBinding(keel::Array<Binding> &acc, keel::StringRef name,
                   Expr val)
{
    for (Binding &b : acc) {
        if (b.name == name) {
            b.value = val;
            return;
        }
    }
    acc.push_back(Binding{name, val});
}

using LeafCallback =
    keel::FunctionRef<bool(keel::i32 firstRule, keel::ArrayRef<Binding> bnd)>;

// Prefix-trie walker with full backtracking over a pending-expression
// stack `work` (stored in reverse so `work.back()` is the next Expr
// to consume in prefix order; a null `Expr()` on `work` represents a
// synthesized default exponent `1` that may ONLY match an optional
// pattern variable `blank == "_."`, `opt == 1`). Calls `onLeaf`
// whenever `work` empties at a leaf node; stops and returns true as
// soon as `onLeaf` accepts.
bool matchStep(const RuleTables &t, Ctx &c, Expr var, keel::i32 node,
               keel::Array<Expr> &work, keel::Array<Binding> &acc,
               const LeafCallback &onLeaf, bool inMul = false)
{
    if (work.empty()) {
        if (t.node_row(node, 3) != 0)
            return false; // pattern chain longer than expression
        const keel::i32 rule = t.node_row(node, 4);
        if (rule < 0)
            return false;
        return onLeaf(rule, acc);
    }

    const Expr e = work.back();
    const keel::i32 nEdges = t.node_row(node, 3);
    const keel::i32 first = t.node_row(node, 2);

    if (e.is_null()) {
        const Expr one = c.one();
        for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
            if (t.edge_row(ei, 0) != as<i32>(Tag::Any) || !t.edge_row(ei, 4))
                continue;
            const keel::StringRef vName = t.str(t.edge_row(ei, 1));
            const Binding *existing = findBinding(acc, vName);
            if (!existing || !(existing->value == one))
                continue;
            work.pop_back();
            if (matchStep(t, c, var, t.edge_row(ei, 2), work, acc, onLeaf, inMul))
                return true;
            work.push_back(e);
        }
        for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
            if (t.edge_row(ei, 0) != as<i32>(Tag::Any) || !t.edge_row(ei, 4))
                continue;
            const keel::StringRef vName = t.str(t.edge_row(ei, 1));
            if (findBinding(acc, vName) != nullptr)
                continue;
            work.pop_back();
            acc.push_back(Binding{vName, one});
            if (matchStep(t, c, var, t.edge_row(ei, 2), work, acc, onLeaf, inMul))
                return true;
            acc.pop_back();
            work.push_back(e);
        }
        return false;
    }

    // SPECIFICITY LADDER at every trie position:
    //   1. structural edges (exact tag/value, insertion order), with
    //      Mul factor permutation fallback (Orderless on Times);
    //   2a. optional-product synthesis (*[v_., w] with v := 1);
    //   2b. optional-sum synthesis (+[a_., w] with a := 0, inside Mul);
    //   2c. optional-power synthesis (^[w, m_.] with m := 1, inside Mul);
    //   3a. bound wildcard edges (non-linear pattern variable already
    //       in `acc` - an equality constraint, more specific than a
    //       fresh wildcard);
    //   3b. unbound wildcard edges (fresh pattern variable).
    for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
        const keel::i32 tag = t.edge_row(ei, 0);
        if (tag == as<i32>(Tag::Any))
            continue;
        const keel::i32 valId = t.edge_row(ei, 1);
        const keel::i32 next = t.edge_row(ei, 2);
        const keel::i32 arity = t.edge_row(ei, 3);
        if (!exprMatchesTerm(t, c, e, var, tag, valId) ||
            keel::as<keel::i32>(c.child_count(e)) != arity)
            continue;

        if ((c.kind(e) == NodeKind::Mul && arity >= 2 && arity <= 4) ||
            (c.kind(e) == NodeKind::Add && arity >= 2 && arity <= 3)) {
            const bool nextInMul = (c.kind(e) == NodeKind::Mul) || inMul;
            keel::StaticArray<keel::usize, 4> perm = {{0, 1, 2, 3}};
            do {
                work.pop_back();
                for (keel::i32 ci = arity; ci > 0; --ci)
                    work.push_back(
                        c.child(e, perm[keel::as<keel::usize>(ci - 1)]));
                if (matchStep(t, c, var, next, work, acc, onLeaf, nextInMul))
                    return true;
                work.resize(work.size() - keel::as<keel::usize>(arity));
                work.push_back(e);
            } while (keel::next_permutation(
                perm.begin(), perm.begin() + keel::as<keel::usize>(arity)));
        } else {
            work.pop_back();
            for (keel::usize ci = c.child_count(e); ci > 0; --ci)
                work.push_back(c.child(e, ci - 1));
            if (matchStep(t, c, var, next, work, acc, onLeaf, inMul))
                return true;
            work.resize(work.size() - c.child_count(e));
            work.push_back(e);
        }
    }

    if (c.kind(e) != NodeKind::Mul) {
        const Expr one = c.one();
        for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
            if (t.edge_row(ei, 0) != as<i32>(Tag::Op) ||
                keel::StringRef(t.str(t.edge_row(ei, 1))) != "*" ||
                t.edge_row(ei, 3) != 2)
                continue;
            const keel::i32 next = t.edge_row(ei, 2);
            const keel::i32 vFirst = t.node_row(next, 2);
            const keel::i32 vCount = t.node_row(next, 3);
            for (keel::i32 ve = vFirst; ve < vFirst + vCount; ++ve) {
                if (t.edge_row(ve, 0) != as<i32>(Tag::Any) || !t.edge_row(ve, 4))
                    continue;
                const keel::StringRef vName = t.str(t.edge_row(ve, 1));
                const keel::i32 afterV = t.edge_row(ve, 2);
                const Binding *existing = findBinding(acc, vName);
                if (existing && !(existing->value == one))
                    continue;
                const keel::usize mark = acc.size();
                if (!existing)
                    acc.push_back(Binding{vName, one});
                if (matchStep(t, c, var, afterV, work, acc, onLeaf, inMul))
                    return true;
                acc.resize(mark);
            }
        }
    }

    if (c.kind(e) == NodeKind::Add && c.child_count(e) == 2) {
        const Expr zero = c.zero();
        for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
            if (t.edge_row(ei, 0) != as<i32>(Tag::Op) ||
                keel::StringRef(t.str(t.edge_row(ei, 1))) != "+" ||
                t.edge_row(ei, 3) != 3)
                continue;
            const keel::i32 next = t.edge_row(ei, 2);
            const keel::i32 vFirst = t.node_row(next, 2);
            const keel::i32 vCount = t.node_row(next, 3);
            for (keel::i32 ve = vFirst; ve < vFirst + vCount; ++ve) {
                if (t.edge_row(ve, 0) != as<i32>(Tag::Any) || !t.edge_row(ve, 4))
                    continue;
                const keel::StringRef vName = t.str(t.edge_row(ve, 1));
                const keel::i32 afterV = t.edge_row(ve, 2);
                const Binding *existing = findBinding(acc, vName);
                if (existing && !(existing->value == zero))
                    continue;
                const keel::usize mark = acc.size();
                if (!existing)
                    acc.push_back(Binding{vName, zero});
                for (keel::i32 ord = 0; ord < 2; ++ord) {
                    work.pop_back();
                    work.push_back(c.child(e, ord == 0 ? 1 : 0));
                    work.push_back(c.child(e, ord == 0 ? 0 : 1));
                    if (matchStep(t, c, var, afterV, work, acc, onLeaf, inMul))
                        return true;
                    work.pop_back();
                    work.pop_back();
                    work.push_back(e);
                }
                acc.resize(mark);
            }
        }
    }

    if (node != 0 && c.kind(e) != NodeKind::Add &&
        c.kind(e) != NodeKind::Number) {
        const Expr zero = c.zero();
        for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
            if (t.edge_row(ei, 0) != as<i32>(Tag::Op) ||
                keel::StringRef(t.str(t.edge_row(ei, 1))) != "+" ||
                t.edge_row(ei, 3) != 2)
                continue;
            const keel::i32 next = t.edge_row(ei, 2);
            const keel::i32 vFirst = t.node_row(next, 2);
            const keel::i32 vCount = t.node_row(next, 3);
            for (keel::i32 ve = vFirst; ve < vFirst + vCount; ++ve) {
                if (t.edge_row(ve, 0) != as<i32>(Tag::Any) || !t.edge_row(ve, 4))
                    continue;
                const keel::StringRef vName = t.str(t.edge_row(ve, 1));
                const keel::i32 afterV = t.edge_row(ve, 2);
                const Binding *existing = findBinding(acc, vName);
                if (existing && !(existing->value == zero))
                    continue;
                const keel::usize mark = acc.size();
                if (!existing)
                    acc.push_back(Binding{vName, zero});
                if (matchStep(t, c, var, afterV, work, acc, onLeaf, inMul))
                    return true;
                acc.resize(mark);
            }
        }
    }

    if ((node != 0 || c.kind(e) == NodeKind::Func) &&
        c.kind(e) != NodeKind::Pow && c.kind(e) != NodeKind::Number) {
        for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
            if (t.edge_row(ei, 0) != as<i32>(Tag::Op) ||
                keel::StringRef(t.str(t.edge_row(ei, 1))) != "^" ||
                t.edge_row(ei, 3) != 2)
                continue;
            work.pop_back();
            work.push_back(Expr());
            work.push_back(e);
            if (matchStep(t, c, var, t.edge_row(ei, 2), work, acc, onLeaf, inMul))
                return true;
            work.pop_back();
            work.pop_back();
            work.push_back(e);
        }
    }

    for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
        if (t.edge_row(ei, 0) != as<i32>(Tag::Any))
            continue;
        const keel::StringRef vName = t.str(t.edge_row(ei, 1));
        const Binding *existing = findBinding(acc, vName);
        if (!existing || !(existing->value == e))
            continue;
        work.pop_back();
        if (matchStep(t, c, var, t.edge_row(ei, 2), work, acc, onLeaf, inMul))
            return true;
        work.push_back(e);
    }

    for (keel::i32 ei = first; ei < first + nEdges; ++ei) {
        if (t.edge_row(ei, 0) != as<i32>(Tag::Any))
            continue;
        const keel::StringRef vName = t.str(t.edge_row(ei, 1));
        if (findBinding(acc, vName) != nullptr)
            continue;
        work.pop_back();
        acc.push_back(Binding{vName, e});
        if (matchStep(t, c, var, t.edge_row(ei, 2), work, acc, onLeaf, inMul))
            return true;
        acc.pop_back();
        work.push_back(e);
    }

    return false;
}

} // namespace

Result<RubiMatch> match_first(Ctx &c, const RuleTables &t, Expr e)
{
    RubiMatch out{};
    keel::Array<Expr> work{e};
    keel::Array<Binding> acc;
    const bool matched = matchStep(t, c, c.symbol("x"), 0, work, acc,
              [&](keel::i32 rule, keel::ArrayRef<Binding> bnd) {
                  out.rule_id = rule;
                  out.bindings = keel::Array<Binding>::from(bnd);
                  return true;
              });
    if (!matched || out.rule_id < 0) {
        return Error{ErrorCode::NotFound};
    }
    return out;
}

RuleTables slice_tables() noexcept
{
    RuleTables t;
    t.strings = ArrayRef<StringRef>(kStrings);
    t.nodes = ArrayRef<i32>(kNodes);
    t.edges = ArrayRef<i32>(kEdges);
    t.rep_terms = ArrayRef<i32>(kRepTerms);
    t.cond_terms = ArrayRef<i32>(kCondTerms);
    t.rules = ArrayRef<i32>(kRules);
    return t;
}

// ── Step 3a: rule execution with certification ────────────────

namespace {

bool mentionsVarRec(Ctx &c, Expr e, Expr var)
{
    if (e == var)
        return true;
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        if (mentionsVarRec(c, c.child(e, i), var))
            return true;
    return false;
}

} // namespace

namespace {

// Prefix-layout child addressing: child k of a term sits at
// childOff + (sum of the first k children's SUBTREE sizes); a
// subtree size is itself 1 + its children's sizes (induction on the
// same rule). Every consumer MUST go through child(), never
// childOff + k.
keel::i32 subtreeSize(keel::ArrayRef<keel::i32> terms, keel::i32 term);

keel::i32 childOf(keel::ArrayRef<keel::i32> terms, keel::i32 term, keel::i32 k)
{
    const keel::i32 child_off = terms[term * 4 + 2];
    keel::i32 pos = child_off;
    for (keel::i32 i = 0; i < k; ++i)
        pos += subtreeSize(terms, pos);
    return pos;
}

keel::i32 subtreeSize(keel::ArrayRef<keel::i32> terms, keel::i32 term)
{
    keel::i32 total = 1;
    const keel::i32 nkids = terms[term * 4 + 3];
    for (keel::i32 i = 0; i < nkids; ++i)
        total += subtreeSize(terms, childOf(terms, term, i));
    return total;
}

constexpr keel::i32 kMaxRubiDepth = 8;

Expr rubiApplyDepth(const RuleTables &t, Ctx &c, Expr e, Expr var, keel::i32 depth,
                    Budget *budget = nullptr);

bool evalCondition(const RuleTables &t, keel::ArrayRef<keel::i32> terms, Ctx &c,
                   Expr currentE, Expr var, keel::ArrayRef<Binding> bnd,
                   keel::i32 term, keel::i32 depth);

// Exact non-negative integer n-th root of a non-negative BigInt `m` (n >= 2).
bool nthRootExact(const BigInt &m, keel::u64 n, BigInt &root)
{
    if (m.signum() < 0 || n < 2)
        return false;
    if (m.is_zero() || m == BigInt(1)) {
        root = m;
        return true;
    }
    if (n == 2)
        return detail::sqrt_exact_into(m, root);
    BigInt lo(1), hi(2);
    while (BigInt::pow_u64(hi, n) < m) {
        lo = hi;
        hi = hi * BigInt(2);
    }
    while (lo <= hi) {
        BigInt mid, rem;
        detail::bigint_div_mod_into(lo + hi, BigInt(2), mid, rem);
        const BigInt p = BigInt::pow_u64(mid, n);
        if (p == m) {
            root = mid;
            return true;
        }
        if (p < m)
            lo = mid + BigInt(1);
        else
            hi = mid - BigInt(1);
    }
    return false;
}

// Extract Numerator / Denominator (or Rubi's Numer / Denom) of a
// rational or rational-radical constant expression.
Expr extractNumerDenom(Ctx &c, Expr arg, bool isDenom)
{
    if (arg.is_null())
        return Expr();
    if (c.kind(arg) == NodeKind::Number) {
        const Rational &v = c.number_value(arg);
        return isDenom ? c.number(Rational(v.den(), BigInt(1)))
                       : c.number(Rational(v.num(), BigInt(1)));
    }
    if (c.kind(arg) == NodeKind::Pow &&
        c.kind(c.child(arg, 0)) == NodeKind::Number &&
        c.kind(c.child(arg, 1)) == NodeKind::Number) {
        const Rational &v = c.number_value(c.child(arg, 0));
        const Rational &e = c.number_value(c.child(arg, 1));
        if (v.signum() <= 0)
            return Expr();
        if (e.signum() > 0) {
            const BigInt &part = isDenom ? v.den() : v.num();
            return c.pow(c.number(Rational(part, BigInt(1))), c.number(e));
        }
        const BigInt &part = isDenom ? v.num() : v.den();
        return c.pow(c.number(Rational(part, BigInt(1))), c.number(-e));
    }
    if (c.kind(arg) == NodeKind::Mul) {
        keel::Array<Expr> parts;
        parts.reserve(c.child_count(arg));
        for (keel::usize i = 0; i < c.child_count(arg); ++i) {
            const Expr p = extractNumerDenom(c, c.child(arg, i), isDenom);
            if (p.is_null())
                return Expr();
            parts.push_back(p);
        }
        return c.mul(parts);
    }
    return isDenom ? c.one() : arg;
}

// Distribute factor `v` across an Add node `u` (or return `u * v`).
Expr distributeMul(Ctx &c, Expr u, Expr v)
{
    if (u.is_null() || v.is_null())
        return Expr();
    if (c.kind(u) == NodeKind::Add) {
        keel::Array<Expr> parts;
        parts.reserve(c.child_count(u));
        for (keel::usize i = 0; i < c.child_count(u); ++i)
            parts.push_back(c.mul({v, c.child(u, i)}));
        return c.add(parts);
    }
    return c.mul({v, u});
}

// Base-B(x) expansion of polynomial P(x) times B(x)^r:
// writes P(x) = sum_k R_k(x) B(x)^k with deg(R_k) < deg(B), returning
// sum_k R_k(x) * BExpr^(r + k).
Expr expandPolyTimesBinomialPow(Ctx &c, const UPoly &P, const UPoly &B,
                                Expr BExpr, const Rational &r, Expr var)
{
    if (B.deg() < 1 || P.is_zero())
        return c.zero();
    UPoly cur = P;
    Rational expK = r;
    keel::Array<Expr> sumTerms;
    while (!cur.is_zero()) {
        UPoly Q, R;
        detail::upoly_div_mod_into(cur, B, Q, R);
        if (!R.is_zero()) {
            const keel::usize rDeg = keel::as<keel::usize>(R.deg());
            for (keel::usize i = 0; i <= rDeg; ++i) {
                if (R.coeff(i).is_zero())
                    continue;
                Expr mono = c.number(R.coeff(i));
                if (i > 0) {
                    mono = c.mul(
                        {mono, c.pow(var, c.number(keel::as<keel::i64>(i)))});
                }
                const Expr bPow = c.pow(BExpr, c.number(expK));
                if (bPow.is_null())
                    return Expr();
                sumTerms.push_back(c.mul({mono, bPow}));
            }
        }
        cur = Q;
        expK += Rational(keel::i64{1});
    }
    return sumTerms.empty() ? c.zero() : c.add(sumTerms);
}

// Rubi's ExpandIntegrand[u, x]: expands polynomial products, base-B
// binomial products P(x)*(a+b*x^n)^r, and multi-factor rational
// functions over coprime binomial denominators.
Expr expandIntegrandExpr(Ctx &c, Expr u, Expr var)
{
    if (u.is_null())
        return Expr();
    if (c.kind(u) == NodeKind::Pow) {
        // Keep pure binomial quadratics (a + b*x^2)^p on 1.1.2.1's reduction
        // cascade; expand trinomials (a + b*x + c*x^2)^p (b != 0), higher-degree
        // polynomials, and non-polynomial bases.
        UPoly N, D;
        if (c.kind(c.child(u, 1)) == NodeKind::Number &&
            c.number_value(c.child(u, 1)).den() == BigInt(1) &&
            c.number_value(c.child(u, 1)).signum() > 0 &&
            (!detail::to_rational_into(c, c.child(u, 0), var, N, D) ||
             (D.is_const() && (N.deg() != 2 || !N.coeff(1).is_zero())))) {
            const Expr ex = c.expand(u);
            return (ex == u) ? Expr() : ex;
        }
        return Expr();
    }
    if (c.kind(u) != NodeKind::Mul)
        return Expr();

    // Case 1: pure polynomial in var.
    UPoly N, D;
    if (detail::to_rational_into(c, u, var, N, D) && !D.is_zero() && D.is_const()) {
        const UPoly P = N * UPoly(Rational(keel::i64{1}) / D.coeff(0));
        const Expr ex = c.expand(to_expr(c, P, var));
        return (ex == u) ? Expr() : ex;
    }

    // Separate children of Mul into polynomial factors and non-polynomial
    // Pow(B_i(x), r_i) factors with polynomial bases B_i(x).
    struct BinomFactor
    {
        Expr baseExpr;
        UPoly basePoly;
        Rational exp;
    };
    UPoly polyProd(Rational(keel::i64{1}));
    keel::Array<BinomFactor> nonPoly;
    for (keel::usize i = 0; i < c.child_count(u); ++i) {
        const Expr ch = c.child(u, i);
        UPoly nCh, dCh;
        if (detail::to_rational_into(c, ch, var, nCh, dCh) && !dCh.is_zero() && dCh.is_const()) {
            polyProd = polyProd * nCh *
                       UPoly(Rational(keel::i64{1}) / dCh.coeff(0));
            continue;
        }
        if (c.kind(ch) == NodeKind::Pow &&
            c.kind(c.child(ch, 1)) == NodeKind::Number) {
            const Rational r = c.number_value(c.child(ch, 1));
            UPoly nB, dB;
            if (detail::to_rational_into(c, c.child(ch, 0), var, nB, dB) && !dB.is_zero() &&
                dB.is_const() && nB.deg() >= 1) {
                const UPoly B =
                    nB * UPoly(Rational(keel::i64{1}) / dB.coeff(0));
                nonPoly.push_back({c.child(ch, 0), B, r});
                continue;
            }
        }
        return Expr();
    }

    // Case 2: P(x) * B(x)^r (single non-polynomial binomial power, r < 0 or fractional).
    if (nonPoly.size() == 1) {
        const BinomFactor &bf = nonPoly[0];
        const Expr ex = expandPolyTimesBinomialPow(
            c, polyProd, bf.basePoly, bf.baseExpr, bf.exp, var);
        return (ex.is_null() || ex == u) ? Expr() : ex;
    }

    // Case 3: P(x) * B_1(x)^r_1 * B_2(x)^r_2 ... where all but one have
    // negative integer exponents and at most one has fractional exponent:
    // if all r_i are negative integers, partial-fraction split via invMod!
    if (nonPoly.size() >= 2) {
        bool allNegInt = true;
        for (const BinomFactor &bf : nonPoly) {
            if (!(bf.exp.den() == BigInt(1)) || bf.exp.signum() >= 0) {
                allNegInt = false;
                break;
            }
        }
        if (allNegInt) {
            // Compute D_i = B_i^{|r_i|} for each factor.
            keel::Array<UPoly> denFactors;
            UPoly totalDen(Rational(keel::i64{1}));
            for (const BinomFactor &bf : nonPoly) {
                keel::i64 m = 0;
                if (!detail::fits_i64_into((-bf.exp.num()), m) || m <= 0 || m > 12)
                    return Expr();
                UPoly di(Rational(keel::i64{1}));
                for (keel::i64 k = 0; k < m; ++k)
                    di = di * bf.basePoly;
                denFactors.push_back(di);
                totalDen = totalDen * di;
            }
            UPoly quot, rem;
            detail::upoly_div_mod_into(polyProd, totalDen, quot, rem);
            keel::Array<Expr> pieces;
            if (!quot.is_zero())
                pieces.push_back(c.expand(to_expr(c, quot, var)));

            UPoly curNum = rem;
            UPoly curDen = totalDen;
            for (keel::usize i = 0; i < nonPoly.size(); ++i) {
                const UPoly &Di = denFactors[i];
                UPoly otherDen, dummyRem;
                detail::upoly_div_mod_into(curDen, Di, otherDen, dummyRem);
                UPoly numI;
                if (i + 1 == nonPoly.size()) {
                    numI = curNum;
                } else {
                    if (UPoly::gcd(otherDen, Di).deg() != 0)
                        return Expr(); // not coprime
                    const UPoly invOther = detail::upoly_inv_mod_unwrap(otherDen, Di);
                    numI = (curNum * invOther) % Di;
                    UPoly nextNum, checkRem;
                    detail::upoly_div_mod_into(curNum - numI * otherDen, Di, nextNum,
                                  checkRem);
                    curNum = nextNum;
                    curDen = otherDen;
                }
                if (!numI.is_zero()) {
                    const Expr part = expandPolyTimesBinomialPow(
                        c, numI, nonPoly[i].basePoly, nonPoly[i].baseExpr,
                        nonPoly[i].exp, var);
                    if (part.is_null())
                        return Expr();
                    pieces.push_back(part);
                }
            }
            const Expr ex = pieces.empty() ? c.zero() : c.add(pieces);
            return (ex.is_null() || ex == u) ? Expr() : ex;
        }
    }
    return Expr();
}

// Evaluate a term forest (`t.repTerms` or `t.condTerms`) into an Expr,
// resolving bound pattern names and executing Rubi/Mathematica helper
// heads. Returns a null Expr for unsupported heads or invalid domain
// operations (honest decline).
Expr buildReplacement(const RuleTables &t, keel::ArrayRef<keel::i32> terms, Ctx &c,
                      Expr currentE, Expr var,
                      keel::ArrayRef<Binding> bnd,
                      keel::i32 term, keel::i32 depth, Budget *budget = nullptr)
{
    if (budget && !budget->is_ok())
        return Expr();
    const keel::i32 tag = t.term_row(terms, term, 0);
    const keel::i32 valId = t.term_row(terms, term, 1);
    const keel::i32 nkids = t.term_row(terms, term, 3);
    switch (tag) {
    case as<i32>(Tag::Num): {
        Rational r;
        if (!detail::try_parse_rational(r, t.str(valId)))
            return Expr();
        return c.number(r);
    }
    case as<i32>(Tag::Sym): {
        const keel::StringRef s = t.str(valId);
        for (const Binding &b : bnd)
            if (b.name == s)
                return b.value;
        if (s == "x" ||
            (c.kind(var) == NodeKind::Symbol && c.symbol_name(var) == s))
            return var; // the integration variable itself
        if (s == "E")
            return c.symbol("e");
        return Expr(); // genuinely unbound
    }
    case as<i32>(Tag::Head): {
        const keel::StringRef head = t.str(valId);
        if (nkids == 1 && (head == "Exp" || head == "Log" ||
                           head == "ArcTan" || head == "ArcCot" ||
                           head == "ArcTanh" || head == "ArcCoth" ||
                           head == "ArcSinh" || head == "ArcCosh" ||
                           head == "ArcSin" || head == "ArcCos" ||
                           head.equals_ignore_ascii_case("sin") ||
                           head.equals_ignore_ascii_case("cos") ||
                           head.equals_ignore_ascii_case("tan") ||
                           head.equals_ignore_ascii_case("cot") ||
                           head.equals_ignore_ascii_case("sec") ||
                           head.equals_ignore_ascii_case("csc") ||
                           head.equals_ignore_ascii_case("sinh") ||
                           head.equals_ignore_ascii_case("cosh") ||
                           head.equals_ignore_ascii_case("tanh") ||
                           head.equals_ignore_ascii_case("coth") ||
                           head.equals_ignore_ascii_case("sech") ||
                           head.equals_ignore_ascii_case("csch"))) {
            const Expr arg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            if (arg.is_null())
                return Expr();
            if (head == "Exp") return c.func("exp", arg);
            if (head == "Log") return c.func("log", arg);
            if (head == "ArcTan") return c.func("atan", arg);
            if (head == "ArcCot") return c.func("acot", arg);
            if (head == "ArcTanh") return c.func("atanh", arg);
            if (head == "ArcCoth") return c.func("acoth", arg);
            if (head == "ArcSinh") return c.func("asinh", arg);
            if (head == "ArcCosh") return c.func("acosh", arg);
            if (head == "ArcSin") return c.func("asin", arg);
            if (head == "ArcCos") return c.func("acos", arg);
            if (head.equals_ignore_ascii_case("sin")) return c.func("sin", arg);
            if (head.equals_ignore_ascii_case("cos")) return c.func("cos", arg);
            if (head.equals_ignore_ascii_case("tan")) return c.func("tan", arg);
            if (head.equals_ignore_ascii_case("cot")) return c.func("cot", arg);
            if (head.equals_ignore_ascii_case("sec")) return c.func("sec", arg);
            if (head.equals_ignore_ascii_case("csc")) return c.func("csc", arg);
            if (head.equals_ignore_ascii_case("sinh")) return c.func("sinh", arg);
            if (head.equals_ignore_ascii_case("cosh")) return c.func("cosh", arg);
            if (head.equals_ignore_ascii_case("tanh")) return c.func("tanh", arg);
            if (head.equals_ignore_ascii_case("coth")) return c.func("coth", arg);
            if (head.equals_ignore_ascii_case("sech")) return c.func("sech", arg);
            return c.func("csch", arg);
        }
        if (nkids == 1 && head == "Sqrt") {
            const Expr arg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            if (arg.is_null())
                return Expr();
            if (c.kind(arg) == NodeKind::Number) {
                const Rational &v = c.number_value(arg);
                if (v.signum() < 0)
                    return Expr();
                BigInt rn, rd;
                if (detail::sqrt_exact_into(v.num(), rn) && detail::sqrt_exact_into(v.den(), rd))
                    return c.number(Rational(rn, rd));
            }
            return c.pow(arg,
                         c.number(Rational(BigInt(1), BigInt(2))));
        }
        if (nkids == 1 && (head == "IntPart" || head == "FracPart" ||
                           head == "Simplify" || head == "FullSimplify" ||
                           head == "ActivateTrig" || head == "Numerator" ||
                           head == "Numer" || head == "Denominator" ||
                           head == "Denom")) {
            const Expr arg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            if (arg.is_null())
                return Expr();
            if (head == "Simplify" || head == "FullSimplify" ||
                head == "ActivateTrig")
                return arg;
            if (head == "Numerator" || head == "Numer")
                return extractNumerDenom(c, arg, false);
            if (head == "Denominator" || head == "Denom")
                return extractNumerDenom(c, arg, true);
            if (c.kind(arg) != NodeKind::Number)
                return Expr();
            const Rational &v = c.number_value(arg);
            BigInt q, r;
            detail::bigint_div_mod_into(v.num(), v.den(), q, r);
            if (head == "IntPart")
                return c.number(Rational(q, BigInt(1)));
            return c.number(Rational(r, v.den()));
        }
        if (nkids == 2 && (head == "Simp" || head == "DeactivateTrig" ||
                           head == "SimplifyIntegrand" ||
                           head == "NormalizeIntegrand")) {
            return buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
        }
        if (nkids == 3 && head == "If") {
            return evalCondition(t, terms, c, currentE, var, bnd,
                                 childOf(terms, term, 0), depth)
                       ? buildReplacement(t, terms, c, currentE, var, bnd,
                                          childOf(terms, term, 1), depth, budget)
                       : buildReplacement(t, terms, c, currentE, var, bnd,
                                          childOf(terms, term, 2), depth, budget);
        }
        if (nkids == 2 && (head == "FreeFactors" || head == "NonfreeFactors")) {
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            if (u.is_null() || xArg.is_null())
                return Expr();
            const bool wantFree = (head == "FreeFactors");
            if (c.kind(u) != NodeKind::Mul) {
                const bool isFree = !mentionsVarRec(c, u, xArg);
                return (isFree == wantFree) ? u : c.one();
            }
            keel::Array<Expr> parts;
            for (keel::usize i = 0; i < c.child_count(u); ++i) {
                const Expr ch = c.child(u, i);
                const bool isFree = !mentionsVarRec(c, ch, xArg);
                if (isFree == wantFree)
                    parts.push_back(ch);
            }
            return parts.empty() ? c.one() : c.mul(parts);
        }
        if (nkids == 3 && head == "Dist") {
            const Expr factor = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr body = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            return distributeMul(c, body, factor);
        }
        if (nkids == 2 && (head == "With" || head == "Module")) {
            const keel::i32 listTerm = childOf(terms, term, 0);
            if (t.term_row(terms, listTerm, 0) != as<i32>(Tag::Op) ||
                keel::StringRef(t.str(t.term_row(terms, listTerm, 1))) != "list")
                return Expr();
            keel::Array<Binding> localBnd = keel::Array<Binding>::from(bnd);
            const keel::i32 nDecls = t.term_row(terms, listTerm, 3);
            for (keel::i32 i = 0; i < nDecls; ++i) {
                const keel::i32 decl = childOf(terms, listTerm, i);
                if (t.term_row(terms, decl, 0) == as<i32>(Tag::Sym))
                    continue; // uninitialized Module variable
                if (t.term_row(terms, decl, 0) != as<i32>(Tag::Op) ||
                    keel::StringRef(t.str(t.term_row(terms, decl, 1))) != "bind" ||
                    t.term_row(terms, decl, 3) != 2)
                    return Expr();
                const keel::i32 lhs = childOf(terms, decl, 0);
                const keel::i32 rhs = childOf(terms, decl, 1);
                if (t.term_row(terms, lhs, 0) != as<i32>(Tag::Sym))
                    return Expr();
                const Expr val = buildReplacement(
                    t, terms, c, currentE, var, localBnd, rhs, depth, budget);
                if (val.is_null())
                    return Expr();
                upsertBinding(localBnd, t.str(t.term_row(terms, lhs, 1)), val);
            }
            return buildReplacement(
                t, terms, c, currentE, var, localBnd, childOf(terms, term, 1),
                depth, budget);
        }
        if (nkids == 3 && head == "Subst") {
            const Expr xSym = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            const Expr subExpr = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 2), depth,
                budget);
            if (xSym.is_null() || !(xSym == var) || subExpr.is_null())
                return Expr();
            const Expr body = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            if (body.is_null())
                return Expr();
            return c.subs(body, var, subExpr);
        }
        if (nkids == 2 && head == "ReplaceAll") {
            const keel::i32 ruleTerm = childOf(terms, term, 1);
            if (t.term_row(terms, ruleTerm, 0) != as<i32>(Tag::Op) ||
                keel::StringRef(t.str(t.term_row(terms, ruleTerm, 1))) != "->" ||
                t.term_row(terms, ruleTerm, 3) != 2)
                return Expr();
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr from = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, ruleTerm, 0),
                depth, budget);
            const Expr to = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, ruleTerm, 1),
                depth, budget);
            if (u.is_null() || from.is_null() || to.is_null())
                return Expr();
            return c.subs(u, from, to);
        }
        if (nkids == 3 && head == "SubstFor") {
            // SubstFor[x^k, Pq, x]: express polynomial Pq(x) = sum c_{j*k} x^{j*k}
            // as sum c_{j*k} x^j.
            const Expr powExpr = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 2), depth);
            if (powExpr.is_null() || u.is_null() || !(xArg == var))
                return Expr();
            keel::i64 k = 1;
            if (powExpr == var) {
                k = 1;
            } else if (c.kind(powExpr) == NodeKind::Pow &&
                       c.child(powExpr, 0) == var &&
                       c.kind(c.child(powExpr, 1)) == NodeKind::Number &&
                       c.number_value(c.child(powExpr, 1)).den() == BigInt(1) &&
                       detail::fits_i64_into(c.number_value(c.child(powExpr, 1)).num(), k) &&
                       k >= 1) {
                // ok
            } else {
                return Expr();
            }
            UPoly N, D;
            if (!detail::to_rational_into(c, u, var, N, D) || !D.is_const() || D.is_zero())
                return Expr();
            if (N.is_zero())
                return c.zero();
            const keel::usize ku = keel::as<keel::usize>(k);
            const keel::usize nDeg = keel::as<keel::usize>(N.deg());
            keel::Array<Rational> coeffs(nDeg / ku + 1, Rational(0));
            for (keel::usize i = 0; i <= nDeg; ++i) {
                if (N.coeff(i).is_zero())
                    continue;
                if (i % ku != 0)
                    return Expr();
                coeffs[i / ku] = N.coeff(i) / D.coeff(0);
            }
            return to_expr(c, UPoly(keel::move(coeffs)), var);
        }
        if (nkids == 2 && (head == "Expon" || head == "Exponent")) {
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
            if (u.is_null() || xArg.is_null())
                return Expr();
            keel::i64 k = 1;
            if (!(xArg == var)) {
                if (c.kind(xArg) == NodeKind::Pow && c.child(xArg, 0) == var &&
                    c.kind(c.child(xArg, 1)) == NodeKind::Number &&
                    c.number_value(c.child(xArg, 1)).den() == BigInt(1) &&
                    detail::fits_i64_into(c.number_value(c.child(xArg, 1)).num(), k) && k >= 1) {
                    // polynomial in x^k
                } else {
                    return Expr();
                }
            }
            UPoly N, D;
            if (!detail::to_rational_into(c, u, var, N, D) || !D.is_const() || D.is_zero())
                return Expr();
            return c.number(keel::as<keel::i64>(N.deg()) / k);
        }
        if (nkids == 3 && (head == "Coeff" || head == "Coefficient")) {
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
            const Expr kExpr = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 2), depth);
            if (u.is_null() || xArg.is_null() || kExpr.is_null() ||
                c.kind(kExpr) != NodeKind::Number)
                return Expr();
            keel::i64 ki = 0;
            const Rational &kv = c.number_value(kExpr);
            if (!(kv.den() == BigInt(1)) || !detail::fits_i64_into(kv.num(), ki) || ki < 0)
                return Expr();
            keel::i64 step = 1;
            if (!(xArg == var)) {
                if (c.kind(xArg) == NodeKind::Pow && c.child(xArg, 0) == var &&
                    c.kind(c.child(xArg, 1)) == NodeKind::Number &&
                    c.number_value(c.child(xArg, 1)).den() == BigInt(1) &&
                    detail::fits_i64_into(c.number_value(c.child(xArg, 1)).num(), step) &&
                    step >= 1) {
                    // ok
                } else {
                    return Expr();
                }
            }
            UPoly N, D;
            if (!detail::to_rational_into(c, u, var, N, D) || !D.is_const() || D.is_zero())
                return Expr();
            return c.number(
                N.coeff(keel::as<keel::usize>(ki * step)) / D.coeff(0));
        }
        if (nkids == 3 && (head == "PolynomialQuotient" ||
                           head == "PolynomialRemainder" ||
                           head == "PolynomialDivide")) {
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr v = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 2), depth,
                budget);
            if (u.is_null() || v.is_null() || !(xArg == var))
                return Expr();
            UPoly Nu, Du, Nv, Dv;
            if (!detail::to_rational_into(c, u, var, Nu, Du) || !Du.is_const() || Du.is_zero() ||
                !detail::to_rational_into(c, v, var, Nv, Dv) || !Dv.is_const() || Dv.is_zero() ||
                Nv.is_zero())
                return Expr();
            const UPoly Pu = Nu * UPoly(Rational(keel::i64{1}) / Du.coeff(0));
            const UPoly Pv = Nv * UPoly(Rational(keel::i64{1}) / Dv.coeff(0));
            UPoly Q, R;
            detail::upoly_div_mod_into(Pu, Pv, Q, R);
            if (head == "PolynomialDivide") {
                const Expr qExpr = c.expand(to_expr(c, Q, var));
                if (R.is_zero())
                    return qExpr;
                const Expr rExpr =
                    c.mul({to_expr(c, R, var), c.pow(v, c.number(keel::i64{-1}))});
                return Q.is_zero() ? rExpr : c.add({qExpr, rExpr});
            }
            return to_expr(c, head == "PolynomialQuotient" ? Q : R, var);
        }
        if (nkids == 2 && (head == "ExpandToSum" || head == "Expand" ||
                           head == "ExpandTrig" || head == "ExpandTrigReduce")) {
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            if (u.is_null() || !(xArg == var))
                return Expr();
            return c.expand(u);
        }
        if (nkids == 3 && head == "ExpandTrigReduce") {
            const Expr v = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 2), depth,
                budget);
            if (v.is_null() || u.is_null() || !(xArg == var))
                return Expr();
            return distributeMul(c, c.expand(u), c.expand(v));
        }
        if (nkids == 5 && head == "ExpandLinearProduct") {
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr v = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 4), depth,
                budget);
            if (u.is_null() || v.is_null() || !(xArg == var))
                return Expr();
            const Expr ex = expandIntegrandExpr(c, c.mul({u, v}), var);
            return !ex.is_null() ? ex : distributeMul(c, c.expand(v), u);
        }
        if ((nkids == 2 || nkids == 3) && head == "ExpandIntegrand") {
            if (nkids == 2) {
                const Expr u = buildReplacement(
                    t, terms, c, currentE, var, bnd, childOf(terms, term, 0),
                    depth, budget);
                const Expr xArg = buildReplacement(
                    t, terms, c, currentE, var, bnd, childOf(terms, term, 1),
                    depth, budget);
                if (u.is_null() || !(xArg == var))
                    return Expr();
                return expandIntegrandExpr(c, u, var);
            }
            const Expr v = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 2), depth,
                budget);
            if (v.is_null() || u.is_null() || !(xArg == var))
                return Expr();
            Expr exU = expandIntegrandExpr(c, u, var);
            if (exU.is_null() &&
                (c.kind(u) == NodeKind::Add || c.kind(u) == NodeKind::Pow))
                exU = c.expand(u);
            if (exU.is_null())
                return Expr();
            return distributeMul(c, exU, c.expand(v));
        }
        if (nkids == 2 && (head == "Int" || head == "IntHide")) {
            if (depth >= kMaxRubiDepth)
                return Expr();
            const Expr integrand = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            const Expr iVar = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
                budget);
            if (integrand.is_null() || c.kind(iVar) != NodeKind::Symbol)
                return Expr();
            if (integrand == currentE && iVar == var)
                return Expr();
            return rubiApplyDepth(t, c, integrand, iVar, depth + 1, budget);
        }
        if (nkids == 2 && head == "Rt") {
            // Rubi's Rt[q, n]: the REAL n-th root - the sign rides
            // along for odd n (Rt[-a, n] = -Rt[a, n]); even roots of
            // negative numbers are non-real and decline.
            const Expr q = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            const Expr n = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
            if (q.is_null() || n.is_null() || c.kind(n) != NodeKind::Number)
                return Expr();
            const Rational &nv = c.number_value(n);
            keel::i64 ni = 0;
            if (!(nv.den() == BigInt(1)) || !detail::fits_i64_into(nv.num(), ni) || ni < 2)
                return Expr();
            const Expr invN = c.number(Rational(BigInt(1), BigInt(ni)));
            if (c.kind(q) != NodeKind::Number) {
                if (c.is_assumed_non_negative(q))
                    return c.pow(q, invN);
                if ((ni % 2 != 0) && c.is_assumed_negative(q))
                    return c.neg(c.pow(c.neg(q), invN));
                if ((ni % 2 != 0) && c.is_assumed_real(q))
                    return c.pow(q, invN);
                return Expr();
            }
            const Rational v = c.number_value(q);
            if (v.signum() < 0 && (ni % 2 == 0))
                return Expr();
            const Rational absV = v.signum() >= 0 ? v : -v;
            BigInt rn, rd;
            if (nthRootExact(absV.num(), keel::as<keel::u64>(ni), rn) &&
                nthRootExact(absV.den(), keel::as<keel::u64>(ni), rd)) {
                const Rational rExact(v.signum() >= 0 ? rn : -rn, rd);
                return c.number(rExact);
            }
            if (v.signum() >= 0)
                return c.pow(c.number(v), invN);
            return c.neg(c.pow(c.number(-v), invN));
        }
        if (nkids == 2 && head == "RemoveContent") {
            const Expr u = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            const Expr xArg = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
            if (u.is_null() || xArg.is_null() ||
                c.kind(xArg) != NodeKind::Symbol)
                return Expr();
            UPoly N, D;
            if (!detail::to_rational_into(c, u, xArg, N, D) || !D.is_const() ||
                N.is_zero())
                return u;
            BigInt numGcd(0), denLcm(1);
            for (const Rational &q : N.coeffs()) {
                numGcd = BigInt::gcd(numGcd, q.num());
                denLcm = BigInt::lcm(denLcm, q.den());
            }
            const Rational content(numGcd, denLcm);
            if (content.is_zero())
                return u;
            keel::Array<Rational> prim;
            for (const Rational &q : N.coeffs())
                prim.push_back(q / content);
            return to_expr(c, UPoly(keel::move(prim)), xArg);
        }
        return Expr();
    }
    case as<i32>(Tag::Op): {
        const keel::StringRef op = t.str(valId);
        if (nkids == 1 && op == "neg") {
            const Expr a = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
            return a.is_null() ? Expr() : c.neg(a);
        }
        if (nkids != 2)
            return Expr();
        if (op == "/;") {
            if (!evalCondition(t, terms, c, currentE, var, bnd,
                               childOf(terms, term, 1), depth))
                return Expr();
            return buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
                budget);
        }
        if (op == ";") {
            const keel::i32 stmt = childOf(terms, term, 0);
            keel::Array<Binding> localBnd = keel::Array<Binding>::from(bnd);
            if (t.term_row(terms, stmt, 0) == as<i32>(Tag::Op) &&
                keel::StringRef(t.str(t.term_row(terms, stmt, 1))) == "bind" &&
                t.term_row(terms, stmt, 3) == 2) {
                const keel::i32 lhs = childOf(terms, stmt, 0);
                const keel::i32 rhs = childOf(terms, stmt, 1);
                if (t.term_row(terms, lhs, 0) != as<i32>(Tag::Sym))
                    return Expr();
                const Expr val = buildReplacement(
                    t, terms, c, currentE, var, localBnd, rhs, depth, budget);
                if (val.is_null())
                    return Expr();
                upsertBinding(localBnd, t.str(t.term_row(terms, lhs, 1)), val);
                return buildReplacement(t, terms, c, currentE, var, localBnd,
                                        childOf(terms, term, 1), depth, budget);
            }
            return Expr();
        }
        const Expr a = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth,
            budget);
        const Expr bb = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth,
            budget);
        if (a.is_null() || bb.is_null())
            return Expr();
        if (op == "+")
            return c.add({a, bb});
        if (op == "-")
            return c.add({a, c.neg(bb)});
        if (op == "*")
            return c.mul({a, bb});
        if (op == "/") {
            if (c.is_zero(bb))
                return Expr();
            return c.div(a, bb);
        }
        if (op == "^") {
            if (c.kind(a) == NodeKind::Symbol &&
                (c.symbol_name(a) == "e" || c.symbol_name(a) == "E"))
                return c.func("exp", bb);
            if (c.kind(a) == NodeKind::Func && c.func_name(a) == "exp")
                return c.func("exp", c.mul({c.child(a, 0), bb}));
            if (c.is_zero(a) && c.kind(bb) == NodeKind::Number &&
                c.number_value(bb).signum() <= 0)
                return Expr();
            if (c.kind(a) == NodeKind::Number &&
                c.number_value(a).signum() < 0 &&
                c.kind(bb) == NodeKind::Number &&
                !(c.number_value(bb).den() == BigInt(1)))
                return Expr();
            return c.pow(a, bb);
        }
        return Expr();
    }
    default:
        return Expr();
    }
}

bool termMentionsVar(const RuleTables &t, keel::ArrayRef<keel::i32> terms, Ctx &c,
                     Expr var, keel::ArrayRef<Binding> bnd,
                     keel::i32 term)
{
    const keel::i32 tag = t.term_row(terms, term, 0);
    const keel::i32 valId = t.term_row(terms, term, 1);
    const keel::i32 nkids = t.term_row(terms, term, 3);
    if (tag == as<i32>(Tag::Sym)) {
        const keel::StringRef s = t.str(valId);
        for (const Binding &b : bnd)
            if (b.name == s)
                return mentionsVarRec(c, b.value, var);
        return c.kind(var) == NodeKind::Symbol && c.symbol_name(var) == s;
    }
    for (keel::i32 i = 0; i < nkids; ++i)
        if (termMentionsVar(t, terms, c, var, bnd, childOf(terms, term, i)))
            return true;
    return false;
}

bool evalCondition(const RuleTables &t, keel::ArrayRef<keel::i32> terms, Ctx &c,
                   Expr currentE, Expr var, keel::ArrayRef<Binding> bnd,
                   keel::i32 term, keel::i32 depth)
{
    const keel::i32 tag = t.term_row(terms, term, 0);
    const keel::i32 valId = t.term_row(terms, term, 1);
    const keel::i32 nkids = t.term_row(terms, term, 3);
    if (tag == as<i32>(Tag::Op)) {
        const keel::StringRef op = t.str(valId);
        if ((op == "&&" || op == "||") && nkids == 2) {
            const bool l = evalCondition(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            if (op == "&&" && !l)
                return false;
            if (op == "||" && l)
                return true;
            return evalCondition(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
        }
        if ((op == "==" || op == "!=" || op == "<" || op == ">" ||
             op == "<=" || op == ">=") &&
            nkids == 2) {
            const Expr a = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
            const Expr b = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
            if (a.is_null() || b.is_null())
                return false;
            if (c.kind(a) == NodeKind::Number &&
                c.kind(b) == NodeKind::Number) {
                const Rational &va = c.number_value(a);
                const Rational &vb = c.number_value(b);
                if (op == "==") return va == vb;
                if (op == "!=") return !(va == vb);
                if (op == "<") return va < vb;
                if (op == ">") return va > vb;
                if (op == "<=") return va <= vb;
                return va >= vb;
            }
            const Expr diff = c.simplify(c.add({a, c.neg(b)}));
            if (op == "==") return c.is_zero(diff);
            if (op == "!=")
                return c.is_assumed_positive(diff) || c.is_assumed_negative(diff);
            if (op == "<") return c.is_assumed_negative(diff);
            if (op == ">") return c.is_assumed_positive(diff);
            if (op == "<=") return c.is_assumed_non_negative(c.neg(diff));
            return c.is_assumed_non_negative(diff);
        }
        return false;
    }
    if (tag != as<i32>(Tag::Head) || nkids < 1)
        return false;
    const keel::StringRef pred = t.str(valId);
    if (pred == "If" && nkids == 3) {
        return evalCondition(t, terms, c, currentE, var, bnd,
                             childOf(terms, term, 0), depth)
                   ? evalCondition(t, terms, c, currentE, var, bnd,
                                   childOf(terms, term, 1), depth)
                   : evalCondition(t, terms, c, currentE, var, bnd,
                                   childOf(terms, term, 2), depth);
    }
    if (pred == "Not" && nkids == 1) {
        return !evalCondition(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
    }
    if (pred == "TrueQ" && nkids == 1)
        return false;
    if (pred == "ComplexFreeQ" && nkids == 1)
        return true;
    if (pred == "SumQ" && nkids == 1) {
        const Expr u = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
        return !u.is_null() && c.kind(u) == NodeKind::Add;
    }
    if ((pred == "SimplerQ" || pred == "SumSimplerQ") && nkids == 2)
        return false;
    if (pred == "SimplerSqrtQ" && nkids == 2) {
        const Expr a = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
        const Expr b = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
        if (a.is_null() || b.is_null() || c.kind(a) != NodeKind::Number ||
            c.kind(b) != NodeKind::Number)
            return false;
        const Rational &va = c.number_value(a);
        const Rational &vb = c.number_value(b);
        if (va.signum() <= 0)
            return false;
        if (vb.signum() <= 0)
            return true;
        BigInt rna, rda, rnb, rdb;
        const bool sqA = detail::sqrt_exact_into(va.num(), rna) && detail::sqrt_exact_into(va.den(), rda);
        const bool sqB = detail::sqrt_exact_into(vb.num(), rnb) && detail::sqrt_exact_into(vb.den(), rdb);
        if (sqA != sqB)
            return sqA;
        return (va.num() + va.den()) < (vb.num() + vb.den());
    }
    if (pred == "FreeQ" && nkids == 2) {
        return !termMentionsVar(t, terms, c, var, bnd, childOf(terms, term, 0));
    }
    if (pred == "IntegersQ") {
        for (keel::i32 i = 0; i < nkids; ++i) {
            const Expr a = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, i), depth);
            if (a.is_null() || !c.is_assumed_integer(a))
                return false;
        }
        return true;
    }
    if ((pred == "OddQ" || pred == "EvenQ") && nkids == 1) {
        const Expr a = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
        if (a.is_null() || c.kind(a) != NodeKind::Number ||
            !(c.number_value(a).den() == BigInt(1)))
            return false;
        BigInt q, r;
        detail::bigint_div_mod_into(c.number_value(a).num(), BigInt(2), q, r);
        return pred == "OddQ" ? !r.is_zero() : r.is_zero();
    }
    if ((pred == "PerfectSquareQ" || pred == "NiceSqrtQ") && nkids == 1) {
        const Expr a = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
        if (a.is_null() || c.kind(a) != NodeKind::Number)
            return false;
        const Rational &va = c.number_value(a);
        if (pred == "NiceSqrtQ" ? va.signum() <= 0 : va.signum() < 0)
            return false;
        BigInt rn, rd;
        return detail::sqrt_exact_into(va.num(), rn) && detail::sqrt_exact_into(va.den(), rd);
    }
    if (pred == "LinearQ" && nkids == 2) {
        const Expr xArg = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
        if (!(xArg == var))
            return false;
        const keel::i32 uTerm = childOf(terms, term, 0);
        auto checkOneLinear = [&](keel::i32 subTerm) -> bool {
            const Expr u =
                buildReplacement(t, terms, c, currentE, var, bnd, subTerm, depth);
            if (u.is_null())
                return false;
            UPoly N, D;
            return detail::to_rational_into(c, u, var, N, D) && D.is_const() && !D.is_zero() &&
                   N.deg() == 1;
        };
        if (t.term_row(terms, uTerm, 0) == as<i32>(Tag::Op) &&
            keel::StringRef(t.str(t.term_row(terms, uTerm, 1))) == "list") {
            const keel::i32 nItems = t.term_row(terms, uTerm, 3);
            for (keel::i32 i = 0; i < nItems; ++i)
                if (!checkOneLinear(childOf(terms, uTerm, i)))
                    return false;
            return true;
        }
        return checkOneLinear(uTerm);
    }
    if ((pred == "PolyQ" || pred == "PolynomialQ") &&
        (nkids == 2 || nkids == 3)) {
        const Expr u = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
        const Expr xArg = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 1), depth);
        if (u.is_null() || xArg.is_null())
            return false;
        keel::i64 step = 1;
        if (!(xArg == var)) {
            if (c.kind(xArg) == NodeKind::Pow && c.child(xArg, 0) == var &&
                c.kind(c.child(xArg, 1)) == NodeKind::Number &&
                c.number_value(c.child(xArg, 1)).den() == BigInt(1) &&
                detail::fits_i64_into(c.number_value(c.child(xArg, 1)).num(), step) &&
                step >= 1) {
                // polynomial in x^step
            } else {
                return false;
            }
        }
        UPoly N, D;
        if (!detail::to_rational_into(c, u, var, N, D) || !D.is_const() || D.is_zero() ||
            N.deg() < 1)
            return false;
        const keel::usize su = keel::as<keel::usize>(step);
        const keel::usize nDeg = keel::as<keel::usize>(N.deg());
        for (keel::usize i = 0; i <= nDeg; ++i)
            if (!N.coeff(i).is_zero() && (i % su != 0))
                return false;
        if (nkids == 3) {
            const Expr dExpr = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, 2), depth);
            keel::i64 di = 0;
            if (dExpr.is_null() || c.kind(dExpr) != NodeKind::Number ||
                !(c.number_value(dExpr).den() == BigInt(1)) ||
                !detail::fits_i64_into(c.number_value(dExpr).num(), di) || di < 0)
                return false;
            return nDeg == keel::as<keel::usize>(di * step);
        }
        return true;
    }
    if (pred == "IntQuadraticQ" && nkids == 8) {
        keel::StaticArray<Rational, 7> v;
        for (keel::i32 i = 0; i < 7; ++i) {
            const Expr ai = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, i), depth);
            if (ai.is_null() || c.kind(ai) != NodeKind::Number)
                return false;
            v[keel::as<keel::usize>(i)] = c.number_value(ai);
        }
        const auto isInt = [](const Rational &r) {
            return r.den() == BigInt(1);
        };
        const Rational &a = v[0], &b = v[1], &cVal = v[2], &d = v[3], &e = v[4];
        const Rational &m = v[5], &p = v[6];
        if (isInt(p)) return true;
        if (isInt(m) && m.signum() > 0) return true;
        if (isInt(m * Rational(2)) && isInt(p * Rational(2))) return true;
        if (isInt(m) && isInt(p * Rational(4))) return true;
        if (isInt(m) && isInt(p + Rational(1, BigInt(3))) &&
            ((cVal * cVal * d * d - b * cVal * d * e + b * b * e * e -
              Rational(3) * a * cVal * e * e)
                 .is_zero() ||
             (cVal * cVal * d * d - b * cVal * d * e - Rational(2) * b * b * e * e +
              Rational(9) * a * cVal * e * e)
                 .is_zero()))
            return true;
        return false;
    }
    if (pred == "IntLinearQ" && nkids == 7) {
        const Expr em = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 4), depth);
        const Expr en = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 5), depth);
        if (em.is_null() || c.kind(em) != NodeKind::Number ||
            en.is_null() || c.kind(en) != NodeKind::Number)
            return false;
        const Rational m = c.number_value(em);
        const Rational n = c.number_value(en);
        const Rational zero(0);
        const auto isInt = [](const Rational &r) {
            return r.den() == BigInt(1);
        };
        if (isInt(m) && m > zero) return true;
        if (isInt(n) && n > zero) return true;
        if (isInt(m * Rational(3)) && isInt(n * Rational(3))) return true;
        if (isInt(m * Rational(4)) && isInt(n * Rational(4))) return true;
        if (isInt(m * Rational(2)) && isInt(n * Rational(6))) return true;
        if (isInt(m * Rational(6)) && isInt(n * Rational(2))) return true;
        if (isInt(m + n)) return true;
        return false;
    }
    if (pred == "IntBinomialQ" &&
        (nkids == 7 || nkids == 8 || nkids == 10)) {
        keel::StaticArray<Rational, 10> v;
        for (keel::i32 i = 0; i < nkids - 1; ++i) {
            const Expr ai = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, i), depth);
            if (ai.is_null() || c.kind(ai) != NodeKind::Number)
                return false;
            v[keel::as<keel::usize>(i)] = c.number_value(ai);
        }
        const auto isInt = [](const Rational &r) {
            return r.den() == BigInt(1);
        };
        const Rational zero(0);
        if (nkids == 7) {
            // IntBinomialQ[a, b, c, n, m, p, x]
            const Rational &n = v[3], &m = v[4], &p = v[5];
            if (isInt(p) && p > zero) return true;
            if (isInt(n) && isInt(p * Rational(2))) return true;
            if (!n.is_zero() && isInt((m + Rational(1)) / n + p)) return true;
            if ((n == Rational(2) || n == Rational(4)) &&
                isInt(m * Rational(2)) && isInt(p * Rational(4)))
                return true;
            if (n == Rational(2) && isInt(p * Rational(6)) &&
                (isInt(m) || isInt(m - p)))
                return true;
            return false;
        }
        if (nkids == 8) {
            // IntBinomialQ[a, b, c, d, n, p, q, x]
            const Rational &a = v[0], &b = v[1], &cVal = v[2], &d = v[3];
            const Rational &n = v[4], &p = v[5], &q = v[6];
            if (isInt(p) && isInt(q)) return true;
            if (isInt(p) && p > zero) return true;
            if (isInt(q) && q > zero) return true;
            if ((n == Rational(2) || n == Rational(4)) &&
                ((isInt(p) && isInt(q * Rational(4))) ||
                 (isInt(p * Rational(4)) && isInt(q))))
                return true;
            if (n == Rational(2) &&
                ((isInt(p * Rational(2)) && isInt(q * Rational(2))) ||
                 (isInt(p * Rational(3)) && isInt(q) &&
                  (b * cVal + Rational(3) * a * d).is_zero()) ||
                 (isInt(p) && isInt(q * Rational(3)) &&
                  (Rational(3) * b * cVal + a * d).is_zero())))
                return true;
            if (n == Rational(3) &&
                ((isInt(p + Rational(1, BigInt(3))) && isInt(q)) ||
                 (isInt(q + Rational(1, BigInt(3))) && isInt(p))))
                return true;
            if (n == Rational(3) &&
                ((isInt(p + Rational(2, BigInt(3))) && isInt(q)) ||
                 (isInt(q + Rational(2, BigInt(3))) && isInt(p))) &&
                (b * cVal + a * d).is_zero())
                return true;
            return false;
        }
        // nkids == 10: IntBinomialQ[a, b, c, d, e, m, n, p, q, x]
        const Rational &m = v[5], &n = v[6], &p = v[7], &q = v[8];
        if (isInt(p) && isInt(q)) return true;
        if (isInt(p) && p > zero) return true;
        if (isInt(q) && q > zero) return true;
        if (n == Rational(2) &&
            ((isInt(m) && isInt(p * Rational(2)) && isInt(q * Rational(2))) ||
             (isInt(m * Rational(2)) && isInt(p) && isInt(q * Rational(2))) ||
             (isInt(m * Rational(2)) && isInt(p * Rational(2)) && isInt(q))))
            return true;
        if (n == Rational(4) &&
            ((isInt(m) && isInt(p) && isInt(q * Rational(2))) ||
             (isInt(m) && isInt(p * Rational(2)) && isInt(q))))
            return true;
        return false;
    }
    if (pred == "RationalQ") {
        for (keel::i32 i = 0; i < nkids; ++i) {
            const Expr a = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, i), depth);
            if (a.is_null() || c.kind(a) != NodeKind::Number)
                return false;
        }
        return true;
    }
    if (pred == "PosQ" || pred == "NegQ" || pred == "IntegerQ" ||
        pred == "FractionQ") {
        if (nkids != 1)
            return false;
        const Expr a = buildReplacement(
            t, terms, c, currentE, var, bnd, childOf(terms, term, 0), depth);
        if (a.is_null())
            return false;
        if (pred == "PosQ") return c.is_assumed_positive(a);
        if (pred == "NegQ") return c.is_assumed_negative(a);
        if (pred == "IntegerQ") return c.is_assumed_integer(a);
        if (c.kind(a) != NodeKind::Number)
            return false;
        return !(c.number_value(a).den() == BigInt(1)); // FractionQ
    }
    if (pred == "NeQ" || pred == "EqQ" || pred == "GtQ" || pred == "LtQ" ||
        pred == "GeQ" || pred == "LeQ" || pred == "IGtQ" || pred == "ILtQ" ||
        pred == "IGeQ" || pred == "ILeQ") {
        if (nkids < 2 || nkids > 3)
            return false;
        keel::StaticArray<Expr, 3> exprs;
        keel::StaticArray<Rational, 3> vals;
        bool allNum = true;
        for (keel::i32 i = 0; i < nkids; ++i) {
            const Expr ai = buildReplacement(
                t, terms, c, currentE, var, bnd, childOf(terms, term, i), depth);
            if (ai.is_null())
                return false;
            exprs[keel::as<keel::usize>(i)] = ai;
            if (c.kind(ai) == NodeKind::Number)
                vals[keel::as<keel::usize>(i)] = c.number_value(ai);
            else
                allNum = false;
        }
        if (!allNum) {
            if (nkids == 2 && (pred == "EqQ" || pred == "NeQ")) {
                const bool eq =
                    (exprs[0] == exprs[1]) ||
                    c.is_zero(c.simplify(c.add({exprs[0], c.neg(exprs[1])})));
                return pred == "EqQ" ? eq : !eq;
            }
            auto cmpSymbolic = [&](Expr x, Expr y) -> bool {
                const Expr diff = c.simplify(c.add({x, c.neg(y)}));
                if (pred == "GtQ" || pred == "IGtQ")
                    return c.is_assumed_positive(diff);
                if (pred == "LtQ" || pred == "ILtQ")
                    return c.is_assumed_negative(diff);
                if (pred == "GeQ" || pred == "IGeQ")
                    return c.is_assumed_non_negative(diff);
                if (pred == "LeQ" || pred == "ILeQ")
                    return c.is_assumed_non_negative(c.neg(diff));
                return false;
            };
            if (pred == "IGtQ" || pred == "ILtQ" || pred == "IGeQ" ||
                pred == "ILeQ") {
                if (nkids == 2 && !c.is_assumed_integer(exprs[0]))
                    return false;
                if (nkids == 3 && !c.is_assumed_integer(exprs[1]))
                    return false;
            }
            if (nkids == 2)
                return cmpSymbolic(exprs[0], exprs[1]);
            return cmpSymbolic(exprs[0], exprs[1]) &&
                   cmpSymbolic(exprs[1], exprs[2]);
        }
        const Rational &va = vals[0];
        const Rational &vb = vals[1];
        if (pred == "IGtQ" || pred == "ILtQ" ||
            pred == "IGeQ" || pred == "ILeQ") {
            if (nkids == 2) {
                if (!(va.den() == BigInt(1)))
                    return false;
                if (pred == "IGtQ") return va > vb;
                if (pred == "ILtQ") return va < vb;
                if (pred == "IGeQ") return va >= vb;
                return va <= vb;
            }
            if (!(vb.den() == BigInt(1)))
                return false;
            if (pred == "IGtQ") return va > vb && vb > vals[2];
            if (pred == "ILtQ") return va < vb && vb < vals[2];
            if (pred == "IGeQ") return va >= vb && vb >= vals[2];
            return va <= vb && vb <= vals[2];
        }
        auto cmpPair = [&](const Rational &x, const Rational &y) -> bool {
            if (pred == "EqQ") return x == y;
            if (pred == "NeQ") return !(x == y);
            if (pred == "GtQ") return x > y;
            if (pred == "LtQ") return x < y;
            if (pred == "GeQ") return x >= y;
            return x <= y; // LeQ
        };
        if (nkids == 2)
            return cmpPair(va, vb);
        return cmpPair(va, vb) && cmpPair(vb, vals[2]);
    }
    return false;
}

} // namespace

namespace {

// Factor a positive rational v^(exp) into canonical prime-base powers
// prod_i p_i^(k_i * exp) so that e.g. 4^(-1/2) -> 1/2 and (3/2)^(1/2) ->
// 2^(-1/2)*3^(1/2).
Expr factorRationalPower(Ctx &c, const Rational &v, const Rational &exp)
{
    if (v == Rational(keel::i64{1}) || exp.is_zero())
        return c.one();
    keel::Array<Expr> parts;
    for (const auto &pk : detail::factorize_or_empty(v.num())) {
        parts.push_back(
            c.pow(c.number(Rational(pk.prime, BigInt(1))),
                  c.number(exp * Rational(keel::as<keel::i64>(pk.exponent)))));
    }
    for (const auto &pk : detail::factorize_or_empty(v.den())) {
        parts.push_back(
            c.pow(c.number(Rational(pk.prime, BigInt(1))),
                  c.number(-exp * Rational(keel::as<keel::i64>(pk.exponent)))));
    }
    return parts.empty() ? c.one() : c.mul(parts);
}

// Canonicalize radical powers Pow(base, p/q) across an algebraic
// expression: positive rational bases factor into prime bases, and
// polynomial bases P(x) in Q[var] factor out their positive rational
// content c > 0 as c^(p/q) * P_prim(x)^(p/q).
Expr normalizeRadicals(Ctx &c, Expr e, Expr var)
{
    if (e.is_null())
        return Expr();
    switch (c.kind(e)) {
    case NodeKind::Add: {
        keel::Array<Expr> items;
        items.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            items.push_back(normalizeRadicals(c, c.child(e, i), var));
        return c.add(items);
    }
    case NodeKind::Mul: {
        keel::Array<Expr> items;
        items.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            items.push_back(normalizeRadicals(c, c.child(e, i), var));
        return c.mul(items);
    }
    case NodeKind::Pow: {
        const Expr base = normalizeRadicals(c, c.child(e, 0), var);
        const Expr exp = c.child(e, 1);
        if (c.kind(exp) == NodeKind::Number) {
            const Rational &r = c.number_value(exp);
            if (!(r.den() == BigInt(1))) {
                if (c.kind(base) == NodeKind::Number &&
                    c.number_value(base).signum() > 0) {
                    return factorRationalPower(c, c.number_value(base), r);
                }
                UPoly N, D;
                if (detail::to_rational_into(c, base, var, N, D) && !D.is_zero() &&
                    D.is_const() && N.deg() >= 1) {
                    const UPoly P =
                        N * UPoly(Rational(keel::i64{1}) / D.coeff(0));
                    BigInt numGcd(0), denLcm(1);
                    for (const Rational &q : P.coeffs()) {
                        numGcd = BigInt::gcd(numGcd, q.num());
                        denLcm = BigInt::lcm(denLcm, q.den());
                    }
                    const Rational content(numGcd, denLcm);
                    if (!content.is_zero()) {
                        keel::Array<Rational> primCoeffs;
                        primCoeffs.reserve(P.coeffs().size());
                        for (const Rational &q : P.coeffs())
                            primCoeffs.push_back(q / content);
                        const Expr primExpr =
                            to_expr(c, UPoly(keel::move(primCoeffs)), var);
                        return c.mul({factorRationalPower(c, content, r),
                                      c.pow(primExpr, exp)});
                    }
                }
            }
        }
        return c.pow(base, exp);
    }
    default:
        return e;
    }
}

// LCM of fractional exponent denominators in a product or power `q`
// (bounded to [2..12]; 0 when none or out of range).
keel::i64 radicalExponentLcm(const Ctx &c, Expr q)
{
    auto denomOf = [&](Expr node) -> keel::i64 {
        if (c.kind(node) != NodeKind::Pow ||
            c.kind(c.child(node, 1)) != NodeKind::Number)
            return 1;
        keel::i64 d = 1;
        if (!detail::fits_i64_into(c.number_value(c.child(node, 1)).den(), d) || d <= 0)
            return 0;
        return d;
    };
    keel::i64 L = 1;
    if (c.kind(q) == NodeKind::Pow) {
        L = denomOf(q);
    } else if (c.kind(q) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(q); ++i) {
            const keel::i64 d = denomOf(c.child(q, i));
            if (d <= 0)
                return 0;
            L = keel::lcm(L, d);
            if (L > 12)
                return 0;
        }
    }
    return (L >= 2 && L <= 12) ? L : 0;
}

// Exact real sign (-1, +1, or 0 when zero/undefined/outside principal
// real domain) of a radical product `q` at `var = x0`.
keel::i32 evalRadicalProductSign(Ctx &c, Expr e, keel::StringRef varName,
                           const Rational &x0)
{
    switch (c.kind(e)) {
    case NodeKind::Number:
        return c.number_value(e).signum();
    case NodeKind::Symbol:
        return c.symbol_name(e) == varName ? x0.signum() : 0;
    case NodeKind::Mul: {
        keel::i32 s = 1;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const keel::i32 cs = evalRadicalProductSign(c, c.child(e, i), varName, x0);
            if (cs == 0)
                return 0;
            s *= cs;
        }
        return s;
    }
    case NodeKind::Pow: {
        if (c.kind(c.child(e, 1)) != NodeKind::Number)
            return 0;
        const Rational &exp = c.number_value(c.child(e, 1));
        keel::i64 p = 0, q = 0;
        if (!detail::fits_i64_into(exp.num(), p) || !detail::fits_i64_into(exp.den(), q) || q <= 0)
            return 0;
        const keel::i32 bs = evalRadicalProductSign(c, c.child(e, 0), varName, x0);
        if (bs == 0)
            return 0;
        if (q == 1)
            return (bs < 0 && (p % 2 != 0)) ? -1 : 1;
        return bs > 0 ? 1 : 0;
    }
    case NodeKind::Add: {
        Rational val;
        if (!detail::eval_exact_into(c, e, {{varName, x0}}, val))
            return 0;
        return val.signum();
    }
    default:
        return 0;
    }
}

bool collectSingleLinearRadical(Ctx &c, Expr e, Expr var, Expr &radBase,
                                keel::i64 &qLcm)
{
    if (c.kind(e) == NodeKind::Func)
        return false;
    if (c.kind(e) == NodeKind::Pow && mentionsVarRec(c, c.child(e, 0), var)) {
        if (c.kind(c.child(e, 1)) != NodeKind::Number)
            return false;
        const Rational &r = c.number_value(c.child(e, 1));
        if (!(r.den() == BigInt(1))) {
            keel::i64 q = 0;
            if (!detail::fits_i64_into(r.den(), q) || q < 2 || q > 12)
                return false;
            if (radBase.is_null())
                radBase = c.child(e, 0);
            else if (!(radBase == c.child(e, 0)))
                return false;
            qLcm = keel::lcm(qLcm, q);
            if (qLcm > 12)
                return false;
            return true;
        }
    }
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        if (!collectSingleLinearRadical(c, c.child(e, i), var, radBase, qLcm))
            return false;
    return true;
}

Expr substLinearRadical(Ctx &c, Expr e, Expr var, Expr radBase,
                        keel::i64 qLcm, Expr tSym, Expr xOfT)
{
    if (e == var)
        return xOfT;
    if (c.kind(e) == NodeKind::Pow && c.child(e, 0) == radBase &&
        c.kind(c.child(e, 1)) == NodeKind::Number) {
        const Rational &r = c.number_value(c.child(e, 1));
        const Rational newExp = r * Rational(qLcm);
        return c.pow(tSym, c.number(newExp));
    }
    if (c.kind(e) == NodeKind::Add || c.kind(e) == NodeKind::Mul) {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(substLinearRadical(c, c.child(e, i), var, radBase,
                                              qLcm, tSym, xOfT));
        return c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids);
    }
    if (c.kind(e) == NodeKind::Pow) {
        return c.pow(
            substLinearRadical(c, c.child(e, 0), var, radBase, qLcm, tSym, xOfT),
            c.child(e, 1));
    }
    return e;
}

bool checkNormalizedCertificate(Ctx &c, Expr dF, Expr e, Expr var)
{
    if (dF.is_null() || e.is_null() || c.is_zero(e))
        return false;
    if (dF == e)
        return true;

    UPoly n1, d1, n2, d2;
    if (detail::to_rational_into(c, dF, var, n1, d1) && detail::to_rational_into(c, e, var, n2, d2))
        return n1 * d2 == n2 * d1;

    const Expr invE = c.pow(e, c.number(keel::i64{-1}));
    if (invE.is_null())
        return false;
    const Expr Q = distributeMul(c, dF, invE);
    UPoly nQ, dQ;
    if (detail::to_rational_into(c, Q, var, nQ, dQ) && !dQ.is_zero())
        return nQ == dQ;

    const keel::i64 L = radicalExponentLcm(c, Q);
    if (L >= 2) {
        const Expr QL = c.pow(Q, c.number(L));
        UPoly nQL, dQL;
        if (detail::to_rational_into(c, QL, var, nQL, dQL) && !dQL.is_zero() && nQL == dQL) {
            if (L % 2 != 0)
                return true;
            const keel::StringRef varName = c.symbol_name(var);
            const keel::StaticArray<Rational, 10> kSignSamples = {{
                Rational(keel::i64{0}),
                Rational(keel::i64{1}, BigInt(8)),
                Rational(keel::i64{1}, BigInt(2)),
                Rational(keel::i64{5}, BigInt(4)),
                Rational(keel::i64{3}),
                Rational(keel::i64{16}),
                Rational(keel::i64{-1}, BigInt(8)),
                Rational(keel::i64{-1}, BigInt(2)),
                Rational(keel::i64{-3}),
                Rational(keel::i64{-16}),
            }};
            for (const Rational &x0 : kSignSamples) {
                const keel::i32 s = evalRadicalProductSign(c, Q, varName, x0);
                if (s != 0)
                    return s > 0;
            }
        }
    }
    return false;
}

Expr rewriteTrigToSinCos(Ctx &c, Expr e)
{
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
        return e;
    case NodeKind::Add: {
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            ch.push_back(rewriteTrigToSinCos(c, c.child(e, i)));
        return c.add(ch);
    }
    case NodeKind::Mul: {
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            ch.push_back(rewriteTrigToSinCos(c, c.child(e, i)));
        return c.mul(ch);
    }
    case NodeKind::Pow:
        return c.pow(rewriteTrigToSinCos(c, c.child(e, 0)),
                     rewriteTrigToSinCos(c, c.child(e, 1)));
    case NodeKind::Func: {
        if (c.child_count(e) != 1) {
            keel::Array<Expr> args;
            args.reserve(c.child_count(e));
            for (keel::usize i = 0; i < c.child_count(e); ++i)
                args.push_back(rewriteTrigToSinCos(c, c.child(e, i)));
            return c.func(c.func_name(e), args);
        }
        const Expr u = rewriteTrigToSinCos(c, c.child(e, 0));
        const keel::StringRef fn = c.func_name(e);
        if (fn == "tan")
            return c.mul(
                {c.func("sin", u), c.pow(c.func("cos", u), c.number(-1))});
        if (fn == "cot")
            return c.mul(
                {c.func("cos", u), c.pow(c.func("sin", u), c.number(-1))});
        if (fn == "sec")
            return c.pow(c.func("cos", u), c.number(-1));
        if (fn == "csc")
            return c.pow(c.func("sin", u), c.number(-1));
        if (fn == "tanh")
            return c.mul(
                {c.func("sinh", u), c.pow(c.func("cosh", u), c.number(-1))});
        if (fn == "coth")
            return c.mul(
                {c.func("cosh", u), c.pow(c.func("sinh", u), c.number(-1))});
        if (fn == "sech")
            return c.pow(c.func("cosh", u), c.number(-1));
        if (fn == "csch")
            return c.pow(c.func("sinh", u), c.number(-1));
        return c.func(fn, u);
    }
    case NodeKind::RootOf:
        return e;
    }
    return e;
}

Expr clearNestedDenominators(Ctx &c, Expr e)
{
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
        return e;
    case NodeKind::Add: {
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            ch.push_back(clearNestedDenominators(c, c.child(e, i)));
        return c.add(ch);
    }
    case NodeKind::Mul: {
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            ch.push_back(clearNestedDenominators(c, c.child(e, i)));
        return c.mul(ch);
    }
    case NodeKind::Pow: {
        const Expr b = clearNestedDenominators(c, c.child(e, 0));
        const Expr p = clearNestedDenominators(c, c.child(e, 1));
        if (c.kind(b) == NodeKind::Add && c.kind(p) == NodeKind::Number) {
            const Rational &pr = c.number_value(p);
            if (pr.den() == BigInt(1) && pr.num().is_negative()) {
                keel::Array<keel::Pair<Expr, Rational>> denBases;
                auto recordFactor = [&](Expr f) {
                    if (c.kind(f) == NodeKind::Pow &&
                        c.kind(c.child(f, 1)) == NodeKind::Number) {
                        const Rational &fr = c.number_value(c.child(f, 1));
                        if (fr.den() == BigInt(1) && fr.num().is_negative()) {
                            const Expr db = c.child(f, 0);
                            const Rational posExp = -fr;
                            for (auto &kv : denBases) {
                                if (kv.first == db) {
                                    if (posExp > kv.second)
                                        kv.second = posExp;
                                    return;
                                }
                            }
                            denBases.push_back({db, posExp});
                        }
                    }
                };
                for (keel::usize i = 0; i < c.child_count(b); ++i) {
                    const Expr term = c.child(b, i);
                    if (c.kind(term) == NodeKind::Mul) {
                        for (keel::usize j = 0; j < c.child_count(term); ++j)
                            recordFactor(c.child(term, j));
                    } else {
                        recordFactor(term);
                    }
                }
                if (!denBases.empty()) {
                    keel::Array<Expr> dFactors;
                    dFactors.reserve(denBases.size());
                    for (const auto &kv : denBases)
                        dFactors.push_back(c.pow(kv.first, c.number(kv.second)));
                    const Expr D = c.mul(dFactors);
                    const Expr clearedBase =
                        c.simplify(c.expand(distributeMul(c, b, D)));
                    const Expr dPow = c.pow(D, c.number(-pr));
                    return c.mul({dPow, c.pow(clearedBase, p)});
                }
            }
        }
        return c.pow(b, p);
    }
    case NodeKind::Func: {
        keel::Array<Expr> args;
        args.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            args.push_back(clearNestedDenominators(c, c.child(e, i)));
        return c.func(c.func_name(e), args);
    }
    case NodeKind::RootOf:
        return e;
    }
    return e;
}

bool isZeroOrClearedZero(Ctx &c, Expr delta, Expr var)
{
    if (c.is_zero(delta))
        return true;
    UPoly nD, dD;
    if (detail::to_rational_into(c, delta, var, nD, dD) && !dD.is_zero() && nD.is_zero())
        return true;

    if (c.kind(delta) == NodeKind::Add) {
        keel::Array<keel::Pair<Expr, Rational>> denBases;
        auto recordNegPow = [&](Expr f) {
            if (c.kind(f) == NodeKind::Pow &&
                c.kind(c.child(f, 1)) == NodeKind::Number) {
                const Rational &fr = c.number_value(c.child(f, 1));
                if (fr.num().is_negative()) {
                    const Expr db = c.child(f, 0);
                    const Rational posExp = -fr;
                    for (auto &kv : denBases) {
                        if (kv.first == db) {
                            if (posExp > kv.second)
                                kv.second = posExp;
                            return;
                        }
                    }
                    denBases.push_back({db, posExp});
                }
            }
        };
        for (keel::usize i = 0; i < c.child_count(delta); ++i) {
            const Expr term = c.child(delta, i);
            if (c.kind(term) == NodeKind::Mul) {
                for (keel::usize j = 0; j < c.child_count(term); ++j)
                    recordNegPow(c.child(term, j));
            } else {
                recordNegPow(term);
            }
        }
        if (!denBases.empty()) {
            keel::Array<Expr> dFactors;
            dFactors.reserve(denBases.size());
            for (const auto &kv : denBases)
                dFactors.push_back(c.pow(kv.first, c.number(kv.second)));
            const Expr D = c.mul(dFactors);
            const Expr cleared =
                c.simplify(c.expand(distributeMul(c, delta, D)));
            if (c.is_zero(cleared))
                return true;
            if (detail::to_rational_into(c, cleared, var, nD, dD) && !dD.is_zero() &&
                nD.is_zero())
                return true;
        }
    }
    return false;
}

bool checkSimplifiedDelta(Ctx &c, Expr dF, Expr e, Expr var)
{
    const Expr delta = c.simplify(c.expand(c.add({dF, c.neg(e)})));
    if (isZeroOrClearedZero(c, delta, var))
        return true;

    const Expr dF2 =
        normalizeRadicals(c, clearNestedDenominators(c, rewriteTrigToSinCos(c, dF)), var);
    const Expr e2 =
        normalizeRadicals(c, clearNestedDenominators(c, rewriteTrigToSinCos(c, e)), var);
    if (checkNormalizedCertificate(c, dF2, e2, var))
        return true;
    const Expr delta2 = c.simplify(c.expand(c.add({dF2, c.neg(e2)})));
    if (isZeroOrClearedZero(c, delta2, var))
        return true;

    return false;
}

bool certificateHolds(Ctx &c, Expr F, Expr e, Expr var)
{
    if (F.is_null() || c.is_zero(e))
        return false;

    const Expr dF = c.diff(F, var);
    if (dF.is_null())
        return false;
    if (checkNormalizedCertificate(c, dF, e, var))
        return true;

    const Expr dFNorm = normalizeRadicals(c, dF, var);
    const Expr eNorm = normalizeRadicals(c, e, var);
    if (checkNormalizedCertificate(c, dFNorm, eNorm, var))
        return true;

    // Single linear radical rationalizing substitution t = (c0 + c1*x)^(1/q):
    Expr radBase;
    keel::i64 qLcm = 1;
    if (collectSingleLinearRadical(c, dFNorm, var, radBase, qLcm) &&
        collectSingleLinearRadical(c, eNorm, var, radBase, qLcm) &&
        !radBase.is_null() && qLcm >= 2) {
        UPoly nB, dB;
        if (detail::to_rational_into(c, radBase, var, nB, dB) && dB.is_const() &&
            !dB.is_zero() && nB.deg() == 1) {
            const Rational c0 = nB.coeff(0) / dB.coeff(0);
            const Rational c1 = nB.coeff(1) / dB.coeff(0);
            const Expr tSym = c.symbol("_t_rad");
            const Expr xOfT =
                c.mul({c.number(Rational(keel::i64{1}) / c1),
                       c.add({c.pow(tSym, c.number(qLcm)), c.number(-c0)})});
            const Expr dFT = substLinearRadical(c, dFNorm, var, radBase, qLcm,
                                                tSym, xOfT);
            const Expr eT = substLinearRadical(c, eNorm, var, radBase, qLcm,
                                               tSym, xOfT);
            if (checkNormalizedCertificate(c, dFT, eT, tSym))
                return true;
        }
    }

    if (checkSimplifiedDelta(c, dFNorm, eNorm, var))
        return true;

    return false;
}

Expr rubiLinearityFallback(const RuleTables &t, Ctx &c, Expr e, Expr var,
                           keel::i32 depth, Budget *budget)
{
    if (depth >= kMaxRubiDepth)
        return Expr();
    if (budget &&
        (!budget->step() || !budget->record_arena_bytes(c.node_count() * 32)))
        return Expr();
    Expr F;
    if (c.kind(e) == NodeKind::Number) {
        F = c.mul({e, var});
    } else if (e == var) {
        F = c.mul({c.number(Rational(keel::i64{1}, BigInt(2))),
                   c.pow(var, c.number(keel::i64{2}))});
    } else if (c.kind(e) == NodeKind::Mul &&
               c.kind(c.child(e, 0)) == NodeKind::Number) {
        keel::Array<Expr> rest;
        for (keel::usize i = 1; i < c.child_count(e); ++i)
            rest.push_back(c.child(e, i));
        const Expr inner =
            rubiApplyDepth(t, c, c.mul(rest), var, depth + 1, budget);
        if (inner.is_null())
            return Expr();
        F = c.mul({c.child(e, 0), inner});
    } else if (c.kind(e) == NodeKind::Add) {
        keel::Array<Expr> pieces;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr p =
                rubiApplyDepth(t, c, c.child(e, i), var, depth + 1, budget);
            if (p.is_null())
                return Expr();
            pieces.push_back(p);
        }
        F = c.add(pieces);
    } else {
        return Expr();
    }
    return certificateHolds(c, F, e, var) ? F : Expr();
}

Expr rubiApplyDepth(const RuleTables &t, Ctx &c, Expr e, Expr var, keel::i32 depth,
                    Budget *budget)
{
    if (depth > kMaxRubiDepth)
        return Expr();
    if (budget &&
        (!budget->step() || !budget->record_arena_bytes(c.node_count() * 32)))
        return Expr();
    // Rubi 9.1 constant-factor pull-out FIRST: canonical Mul sorts its
    // lone numeric factor at child(0), and pulling it out before trie
    // matching ensures (c*x)^m * (...) (where Ctx::pow distributed c^m
    // into a separate Number child) presents the exact factor count
    // the binomial rules expect.
    if (c.kind(e) == NodeKind::Mul && c.child_count(e) >= 2 &&
        c.kind(c.child(e, 0)) == NodeKind::Number) {
        keel::Array<Expr> rest;
        rest.reserve(c.child_count(e) - 1);
        for (keel::usize i = 1; i < c.child_count(e); ++i)
            rest.push_back(c.child(e, i));
        const Expr inner =
            rubiApplyDepth(t, c, c.mul(rest), var, depth + 1, budget);
        if (inner.is_null())
            return Expr();
        const Expr F = c.mul({c.child(e, 0), inner});
        return certificateHolds(c, F, e, var) ? F : Expr();
    }

    struct CandidateHit
    {
        keel::i32 rule;
        keel::Array<Binding> bnd;
    };
    keel::Array<CandidateHit> hits;
    keel::Array<Expr> work{e};
    keel::Array<Binding> acc;
    matchStep(
        t, c, var, 0, work, acc,
        [&](keel::i32 firstRule, keel::ArrayRef<Binding> bnd) {
            for (keel::i32 rule = firstRule; rule >= 0;
                 rule = t.rule_row(rule, 3)) {
                hits.push_back(CandidateHit{rule, keel::Array<Binding>::from(bnd)});
            }
            return false;
        });
    keel::stable_sort(hits.begin(), hits.end(),
                     [](const CandidateHit &a, const CandidateHit &b) {
                         return a.rule < b.rule;
                     });
    for (const CandidateHit &h : hits) {
        if (budget &&
            (!budget->step() || !budget->record_arena_bytes(c.node_count() * 32)))
            return Expr();
        const keel::i32 repOff = t.rule_row(h.rule, 0);
        const keel::i32 condOff = t.rule_row(h.rule, 1);
        if (condOff >= 0 &&
            !evalCondition(t, t.cond_terms, c, e, var, h.bnd, condOff, depth))
            continue;
        const Expr F = buildReplacement(
            t, t.rep_terms, c, e, var, h.bnd, repOff, depth, budget);
        if (F.is_null())
            continue;
        if (certificateHolds(c, F, e, var))
            return F;
    }
    return rubiLinearityFallback(t, c, e, var, depth, budget);
}

} // namespace

Result<Expr> rubi_apply(Ctx &c, const RuleTables &t, Expr e, Expr var, Budget *budget)
{
    const Expr out = rubiApplyDepth(t, c, e, var, 0, budget);
    if (out.is_null()) {
        if (budget && !budget->is_ok()) {
            return budget->to_error();
        }
        return Error{ErrorCode::NotFound};
    }
    return out;
}

} // namespace stem::cas::rubi
