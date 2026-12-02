// integrate/verify.cpp — Tier-2a certified interval evaluation.
#include "keel/core.h"
#include "keel/hash_map.h"
#include "stem/cas/integrate/verify.h"

#include "stem/cas/poly/sturm.h"
#include "stem/cas/poly/upoly.h"

#include "keel/static_array.h"

#include "cas_internal.h"

using namespace keel;

namespace stem::cas {
namespace {

// Certified rational enclosure [lo, hi], lo <= hi, outward semantics.
struct RIval
{
    Rational lo, hi;
};

const Rational &rmin(const Rational &a, const Rational &b)
{
    return a < b ? a : b;
}

const Rational &rmax(const Rational &a, const Rational &b)
{
    return a < b ? b : a;
}

RIval iAdd(const RIval &a, const RIval &b)
{
    return {a.lo + b.lo, a.hi + b.hi};
}

RIval iMul(const RIval &a, const RIval &b)
{
    const Rational l1 = a.lo * b.lo, l2 = a.lo * b.hi, l3 = a.hi * b.lo,
                  l4 = a.hi * b.hi;
    return {rmin(rmin(l1, l2), rmin(l3, l4)),
            rmax(rmax(l1, l2), rmax(l3, l4))};
}

bool containsZero(const RIval &a)
{
    return a.lo <= Rational(keel::i64{0}) && a.hi >= Rational(keel::i64{0});
}

RIval iDiv(const RIval &a, const RIval &b)
{
    KEEL_DEBUG_ASSERT(!containsZero(b));
    return iMul(a, RIval{Rational(keel::i64{1}) / b.hi,
                         Rational(keel::i64{1}) / b.lo});
}

RIval iPowInt(const RIval &a, keel::i64 n)
{
    if (n == 0)
        return {Rational(keel::i64{1}), Rational(keel::i64{1})};
    keel::u64 mag = n < 0 ? keel::as<keel::u64>(-(n + 1)) + 1 : keel::as<keel::u64>(n);
    RIval r{Rational(keel::i64{1}), Rational(keel::i64{1})};
    RIval base = a;
    while (mag > 0) {
        if (mag & 1u)
            r = iMul(r, base);
        mag >>= 1;
        if (mag > 0)
            base = iMul(base, base);
    }
    if (n > 0)
        return r;
    return iDiv({Rational(keel::i64{1}), Rational(keel::i64{1})}, r);
}

// q-th root of a NON-NEGATIVE rational by bisection; the returned
// enclosure satisfies lo^q <= r <= hi^q.
RIval qRoot(const Rational &r, keel::i64 q)
{
    KEEL_DEBUG_ASSERT(q >= 2);
    KEEL_DEBUG_ASSERT(r >= Rational(keel::i64{0}));
    const Rational one(1);
    Rational lo(0), hi = r < one ? one : r;
    const keel::u64 qe = keel::as<keel::u64>(q);
    // 24 bisection steps: width <= max(1, r)/2^24 - far finer than
    // any genuine value difference the check needs to separate
    // (real form bugs differ by >= 2x, not in the 7th decimal).
    for (keel::i32 i = 0; i < 24; ++i) {
        const Rational mid = (lo + hi) * Rational(keel::i64{1}, BigInt(2));
        // mid^q <= r  <=>  mid.num^q * r.den <= r.num * mid.den^q
        // (r.den to the FIRST power - r.den^q here would bisect
        // toward the root of r/r.den^(q-1), wrong for every
        // non-integer rational; see
        // bugs/../tier2a-zero-divisor-fractional-pow)
        if (BigInt::pow_u64(mid.num(), qe) * r.den() <=
            r.num() * BigInt::pow_u64(mid.den(), qe))
            lo = mid;
        else
            hi = mid;
    }
    return {lo, hi};
}

// (p/q)-th power of a non-negative interval (x^(p/q) is monotone
// on x >= 0; a zero lower end with positive p stays zero). FALSE
// when p < 0 and the powered enclosure has a zero lower end: qRoot
// keeps lo = 0 whenever the true q-th root sits below the 24-step
// bisection resolution, and dividing by that enclosure would be a
// division by a zero-containing interval - the caller must skip
// the sample point (the honest-decline flow), not assert/UB.
bool iPowRatPos(const RIval &a, keel::i64 p, keel::i64 q, RIval &out)
{
    const keel::u64 pe = keel::as<keel::u64>(p < 0 ? -p : p);
    const bool zeroLo = a.lo == Rational(keel::i64{0});
    const RIval rl = zeroLo ? RIval{Rational(0), Rational(0)} : qRoot(a.lo, q);
    const RIval rh = qRoot(a.hi, q);
    auto fracPow = [](const Rational &x, keel::u64 e) {
        return Rational(BigInt::pow_u64(x.num(), e),
                        BigInt::pow_u64(x.den(), e));
    };
    RIval base{fracPow(rl.lo, pe), fracPow(rh.hi, pe)};
    if (p >= 0) {
        out = base;
        return true;
    }
    if (base.lo == Rational(keel::i64{0}))
        return false;
    out = iDiv({Rational(keel::i64{1}), Rational(keel::i64{1})}, base);
    return true;
}

// Per-check cache: the SAME RootOf atom appears many times in a form
// (in N2, in the atan argument, in log arguments) and across the
// sample points; refine once. SUCCESSFUL enclosures only - a failed
// lookup (complex root) must keep failing, never turn into a
// cached [0,0] that would silently null the whole form.
using RootOfCache = keel::HashMap<keel::u32, RIval>;

bool evalRootOf(const Ctx &c, Expr e, RootOfCache &cache, RIval &out)
{
    if (const RIval *hit = cache.get(c.id(e))) {
        out = *hit;
        return true;
    }
    const keel::ArrayRef<Rational> poly = c.root_of_poly(e);
    const keel::i32 index = c.root_of_index(e);
    UPoly p = UPoly(poly).squarefree_part();
    p.make_monic();
    const keel::Array<RootInterval> ivs = isolate_real_roots(p);
    if (index < 0 || index >= keel::as<keel::i32>(ivs.size()))
        return false; // complex root or out of range: Unknown
        // (deliberately NOT cached: the enclosing evalIval fails the
        // whole sample, and a cached failure marker would later read
        // as a success with a bogus value)
    // 2^-24 refinement: mismatch detection only needs to separate
    // values that genuinely differ (real form bugs are >= 2x
    // coefficient errors); polynomial-cascade overestimation stays
    // orders of magnitude below any true difference.
    const RootInterval iv =
        refine_root(p, ivs[keel::as<keel::usize>(index)],
                   Rational(keel::i64{1}, BigInt(1) << 24));
    out = {iv.lo, iv.hi};
    cache.try_insert(c.id(e), out);
    return true;
}

// Enclosure of e at x = x0; false = a subtree outside the algebraic
// fragment (free symbol, Func, unsupported exponent shape) - the
// caller counts the point as unusable, never as failure.
bool evalIval(const Ctx &c, Expr e, Expr var, const Rational &x0,
              RootOfCache &cache, RIval &out)
{
    switch (c.kind(e)) {
    case NodeKind::Number:
        out = {c.number_value(e), c.number_value(e)};
        return true;
    case NodeKind::Symbol:
        if (!(e == var))
            return false;
        out = {x0, x0};
        return true;
    case NodeKind::RootOf:
        return evalRootOf(c, e, cache, out);
    case NodeKind::Pow: {
        RIval base;
        if (!evalIval(c, c.child(e, 0), var, x0, cache, base))
            return false;
        if (c.kind(c.child(e, 1)) != NodeKind::Number)
            return false;
        const Rational &v = c.number_value(c.child(e, 1));
        keel::i64 p = 0;
        if (v.den() == BigInt(1) && detail::fits_i64_into(v.num(), p)) {
            if (p < -64 || p > 64)
                return false;
            if (p < 0 && containsZero(base))
                return false;
            out = iPowInt(base, p);
            return true;
        }
        keel::i64 q = 0;
        if (!detail::fits_i64_into(v.den(), q) || q <= 0 || q > 16 ||
            !detail::fits_i64_into(v.num(), p) || p < -64 || p > 64)
            return false;
        if (base.lo < Rational(keel::i64{0}) ||
            (base.lo == Rational(keel::i64{0}) && p < 0))
            return false; // fractional power needs x >= 0 here
        return iPowRatPos(base, p, q, out);
    }
    case NodeKind::Add:
    case NodeKind::Mul: {
        const bool isAdd = c.kind(e) == NodeKind::Add;
        RIval acc = isAdd ? RIval{Rational(keel::i64{0}),
                                  Rational(keel::i64{0})}
                          : RIval{Rational(keel::i64{1}),
                                  Rational(keel::i64{1})};
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            RIval v;
            if (!evalIval(c, c.child(e, i), var, x0, cache, v))
                return false;
            acc = isAdd ? iAdd(acc, v) : iMul(acc, v);
        }
        out = acc;
        return true;
    }
    default:
        return false;
    }
}

bool disjoint(const RIval &a, const RIval &b)
{
    return a.hi < b.lo || b.hi < a.lo;
}

} // namespace

Tier2aStatus tier2a_form_check(Ctx &c, Expr F, Expr f, Expr var)
{
    if (F.is_null())
        return Tier2aStatus::Unknown;
    const Expr dF = c.diff(F, var);

    // Positive rational sample points. Poles of rational integrands
    // are algebraic numbers, so small positive rationals are almost
    // always pole-free; every unusable point (zero-crossing divisor,
    // fractional power of a negative, complex RootOf) just reduces
    // the compatible count - it can never turn into Mismatch.
    const keel::StaticArray<Rational, 6> kSamples = {{
        Rational(keel::i64{1}, BigInt(2)),
        Rational(keel::i64{5}, BigInt(4)),
        Rational(keel::i64{3}, BigInt(2)),
        Rational(keel::i64{3}),
        Rational(keel::i64{17}, BigInt(6)),
        Rational(keel::i64{9}, BigInt(2)),
    }};

    RootOfCache cache;
    keel::i32 compatible = 0;
    for (const Rational &x0 : kSamples) {
        RIval a, b;
        if (!evalIval(c, dF, var, x0, cache, a) ||
            !evalIval(c, f, var, x0, cache, b))
            continue;
        if (disjoint(a, b))
            // Proven: the form's derivative differs from the
            // integrand at x0. Overestimation only ever widens
            // enclosures, so disjoint is CERTIFIED.
            return Tier2aStatus::Mismatch;
        ++compatible;
    }
    return compatible >= 3 ? Tier2aStatus::Match : Tier2aStatus::Unknown;
}

} // namespace stem::cas
