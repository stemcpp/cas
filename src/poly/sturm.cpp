#include "keel/core.h"
#include "keel/algo.h"
#include "stem/cas/poly/sturm.h"


#include "cas_internal.h"

using namespace keel;

namespace stem::cas {

keel::Array<UPoly> sturm_sequence(const UPoly &p)
{
    keel::Array<UPoly> s;
    if (p.is_zero() || p.deg() < 1)
        return s;
    s.push_back(p);
    UPoly cur = p.derivative();
    if (cur.is_zero())
        return s;
    s.push_back(cur);
    while (true) {
        UPoly q, r;
        detail::upoly_div_mod_into(s[s.size() - 2], s[s.size() - 1], q, r);
        if (r.is_zero())
            break;
        s.push_back(-r);
    }
    return s;
}

Rational cauchy_root_bound(const UPoly &p)
{
    KEEL_DEBUG_ASSERT(!p.is_zero());
    const Rational an = p.lc().abs();
    Rational m(0);
    for (keel::usize i = 0; i + 1 < p.coeffs().size(); ++i)
        if (p.coeff(i).abs() > m)
            m = p.coeff(i).abs();
    return Rational(keel::i64{1}) + m / an;
}

namespace {

keel::i32 signOfR(const Rational &r)
{
    return r.signum();
}

// Sign variations of the Sturm chain at x (zeros skipped).
keel::usize variations(keel::ArrayRef<UPoly> sturm, const Rational &x)
{
    keel::usize v = 0;
    keel::i32 prev = 0;
    for (const UPoly &s : sturm) {
        const keel::i32 sg = signOfR(s.eval(x));
        if (sg == 0)
            continue;
        if (prev != 0 && sg != prev)
            ++v;
        prev = sg;
    }
    return v;
}

} // namespace

keel::usize count_real_roots(keel::ArrayRef<UPoly> sturm,
                           const Rational &a, const Rational &b)
{
    KEEL_DEBUG_ASSERT(!sturm.empty());
    KEEL_DEBUG_ASSERT(a < b);
    const keel::usize va = variations(sturm, a);
    const keel::usize vb = variations(sturm, b);
    return va >= vb ? va - vb : 0;
}

keel::Array<RootInterval> isolate_real_roots(const UPoly &p0)
{
    keel::Array<RootInterval> out;
    if (p0.is_zero())
        return out;
    const UPoly p = p0.squarefree_part();
    if (p.is_const())
        return out;

    const keel::Array<UPoly> sturm = sturm_sequence(p);
    const Rational B = cauchy_root_bound(p);

    // Work items carry (lo, hi, rootAtHi): count(lo, hi) has (lo, hi]
    // semantics, so an interval whose right endpoint is an already
    // recorded exact root must subtract it. The left endpoint is never
    // a root: (a, b] excludes a.
    struct Item
    {
        Rational lo, hi;
        bool rootAtHi;
    };
    keel::Array<Item> work;
    work.push_back({-B, B, false});
    while (!work.empty()) {
        const Item it = keel::move(work.back());
        work.pop_back();
        const keel::usize n =
            count_real_roots(sturm, it.lo, it.hi) - (it.rootAtHi ? 1 : 0);
        if (n == 0)
            continue;
        if (n == 1) {
            out.push_back(RootInterval{it.lo, it.hi});
            continue;
        }
        const Rational mid = (it.lo + it.hi) * Rational(keel::i64{1}, BigInt(2));
        if (p.eval(mid).is_zero()) {
            out.push_back(RootInterval{mid, mid});
            work.push_back({it.lo, mid, true});
            work.push_back({mid, it.hi, it.rootAtHi});
        } else {
            work.push_back({it.lo, mid, false});
            work.push_back({mid, it.hi, it.rootAtHi});
        }
    }

    keel::sort(out.begin(), out.end(),
              [](const RootInterval &a, const RootInterval &b) {
                  return a.lo < b.lo;
              });
    return out;
}

RootInterval refine_root(const UPoly &p, RootInterval iv,
                        const Rational &targetWidth)
{
    if (iv.is_exact() || targetWidth.signum() <= 0 || p.is_zero() || p.deg() < 1)
        return iv;
    // Endpoints of an isolated interval may themselves be recorded exact
    // roots; the (a, b] Sturm count excludes a, so half selection by
    // counting stays correct with root endpoints.
    const UPoly psf = p.squarefree_part();
    if (psf.deg() < 1)
        return iv;
    const keel::Array<UPoly> sturm = sturm_sequence(psf);
    for (keel::i32 iter = 0; iter < 4096 && iv.hi - iv.lo > targetWidth; ++iter) {
        const Rational mid = (iv.lo + iv.hi) * Rational(keel::i64{1}, BigInt(2));
        if (psf.eval(mid).is_zero())
            return RootInterval{mid, mid};
        if (count_real_roots(sturm, iv.lo, mid) > 0)
            iv.hi = mid;
        else
            iv.lo = mid;
    }
    return iv;
}

} // namespace stem::cas
