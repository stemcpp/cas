#include "keel/core.h"
#include "stem/cas/poly/algebraic.h"


#include "cas_internal.h"

using namespace keel;

namespace stem::cas {

namespace {

const Rational R0()
{
    return Rational(keel::i64{0});
}

const Rational R1()
{
    return Rational(keel::i64{1});
}

UPoly linearOf(const Rational &r)
{
    return UPoly(keel::Array<Rational>{Rational(-r), R1()});
}

keel::i32 cmpRational(const Rational &a, const Rational &b)
{
    return a < b ? -1 : (b < a ? 1 : 0);
}

} // namespace

Algebraic::Algebraic()
{
    m_poly = linearOf(R0());
    m_iv = RootInterval{R0(), R0()};
}

Algebraic::Algebraic(Rational r)
{
    m_poly = linearOf(r);
    m_iv = RootInterval{r, r};
}

Algebraic::Algebraic(UPoly p, RootInterval iv)
{
    KEEL_DEBUG_ASSERT(!p.is_zero() && p.deg() >= 1);
    KEEL_DEBUG_ASSERT(UPoly::gcd(p, p.derivative()).is_const() &&
           "defining polynomial must be squarefree");
    // Rationals normalize to the canonical linear form.
    if (iv.is_exact()) {
        KEEL_DEBUG_ASSERT(p.eval(iv.lo).is_zero());
        m_poly = linearOf(iv.lo);
        m_iv = RootInterval{iv.lo, iv.lo};
        return;
    }
    if (p.deg() == 1) {
        const Rational r = R0() - p.coeff(0) / p.lc();
        m_poly = linearOf(r);
        m_iv = RootInterval{r, r};
        return;
    }
    p.make_monic();
    m_poly = keel::move(p);
    m_iv = iv;
}

keel::Array<Algebraic> Algebraic::real_roots(const UPoly &p)
{
    const UPoly psf = p.squarefree_part();
    keel::Array<Algebraic> out;
    if (psf.is_const())
        return out;
    for (const RootInterval &iv : isolate_real_roots(p))
        out.emplace_back(psf, iv);
    return out;
}

Rational Algebraic::rational_value() const
{
    KEEL_DEBUG_ASSERT(is_rational());
    return R0() - m_poly.coeff(0);
}

// True iff a's number is a root of g. Any root of g lying strictly
// inside a's open isolating interval is a root of a's own polynomial
// there, hence is a's number itself.
bool Algebraic::contains_root(const UPoly &g, keel::ArrayRef<UPoly> sturmG,
                             const Algebraic &a)
{
    if (a.is_rational())
        return g.eval(a.rational_value()).is_zero();
    keel::usize n = count_real_roots(sturmG, a.m_iv.lo, a.m_iv.hi); // (lo, hi]
    if (g.eval(a.m_iv.hi).is_zero())
        --n; // a root at hi is not the number (open interval)
    return n > 0;
}

// Interval position: -1/+1 when separated, 0 when undecided.
keel::i32 Algebraic::position_compare(const Algebraic &other) const
{
    const RootInterval &A = m_iv;
    const RootInterval &B = other.m_iv;
    if (A.is_exact() && B.is_exact())
        return cmpRational(A.lo, B.lo);
    if (A.is_exact()) {
        if (A.lo <= B.lo)
            return -1; // B's open root is strictly right of B.lo >= A.lo
        if (B.hi <= A.lo)
            return 1;
        return 0; // strictly inside B's interval
    }
    if (B.is_exact())
        return -other.position_compare(*this);
    if (A.hi <= B.lo)
        return -1;
    if (B.hi <= A.lo)
        return 1;
    return 0;
}

void Algebraic::refine_step()
{
    if (m_iv.is_exact())
        return;
    const Rational width = (m_iv.hi - m_iv.lo) * Rational(keel::i64{1}, BigInt(2));
    const RootInterval next = refine_root(m_poly, m_iv, width);
    if (next.is_exact()) {
        // Bisection landed on the root exactly: it is rational.
        const Rational r = next.lo;
        m_poly = linearOf(r);
        m_iv = RootInterval{r, r};
        return;
    }
    m_iv = next;
}

keel::i32 Algebraic::sign() const
{
    if (is_rational())
        return rational_value().signum();
    while (true) {
        if (m_iv.lo.signum() > 0)
            return 1;
        if (m_iv.hi.signum() < 0)
            return -1;
        if (m_iv.lo.signum() == 0)
            return 1; // 0 is the open left endpoint: root strictly right
        if (m_iv.hi.signum() == 0)
            return -1; // 0 is the open right endpoint: root strictly left
        if (m_poly.eval(R0()).is_zero())
            return 0; // 0 strictly inside and a root: it is the number
        const_cast<Algebraic *>(this)->refine_step();
    }
}

keel::i32 Algebraic::compare(const Algebraic &a, const Algebraic &b)
{
    if (a.is_rational() && b.is_rational())
        return cmpRational(a.rational_value(), b.rational_value());

    Algebraic x = a, y = b;
    bool samePoly = false;
    const UPoly g = UPoly::gcd(a.m_poly, b.m_poly);
    if (!g.is_const()) {
        const keel::Array<UPoly> sturmG = sturm_sequence(g);
        // A common root of both polynomials is a root of g. If both
        // numbers live among g's roots, comparing roots of one
        // polynomial decides everything; otherwise they are distinct.
        if (contains_root(g, sturmG, a) && contains_root(g, sturmG, b)) {
            x.m_poly = g;
            y.m_poly = g;
            samePoly = true;
        }
    }
    const keel::Array<UPoly> sturmW =
        samePoly ? sturm_sequence(g) : keel::Array<UPoly>();

    while (true) {
        const keel::i32 pos = x.position_compare(y);
        if (pos != 0)
            return pos;

        if (x.m_iv.is_exact() && !y.m_iv.is_exact()) {
            // Rational strictly inside y's interval: equal iff it is a
            // root of y's polynomial; else refine y until separated.
            if (y.m_poly.eval(x.m_iv.lo).is_zero())
                return 0;
            while (true) {
                y.refine_step();
                const keel::i32 p2 = x.position_compare(y);
                if (p2 != 0)
                    return p2;
            }
        }
        if (y.m_iv.is_exact() && !x.m_iv.is_exact())
            return -compare(y, x);

        if (samePoly) {
            // Both open, overlapping: one root of the common polynomial
            // strictly inside the intersection means it is both numbers.
            const Rational lo = x.m_iv.lo > y.m_iv.lo ? x.m_iv.lo : y.m_iv.lo;
            const Rational hi = x.m_iv.hi < y.m_iv.hi ? x.m_iv.hi : y.m_iv.hi;
            keel::usize n = count_real_roots(sturmW, lo, hi); // (lo, hi]
            if (g.eval(hi).is_zero())
                --n;
            if (n == 1)
                return 0;
        }
        // Distinct (or not yet equal-decided): refine apart. Distinctness
        // was proven when !samePoly, and the samePoly branch detects the
        // shared root, so both loops terminate.
        x.refine_step();
        y.refine_step();
    }
}

void Algebraic::refine_to(const Rational &width)
{
    if (m_iv.is_exact())
        return;
    const RootInterval next = refine_root(m_poly, m_iv, width);
    if (next.is_exact()) {
        const Rational r = next.lo;
        m_poly = linearOf(r);
        m_iv = RootInterval{r, r};
        return;
    }
    m_iv = next;
}

keel::f64 Algebraic::approx() const
{
    if (m_iv.is_exact())
        return m_iv.lo.to_f64();
    const_cast<Algebraic *>(this)->refine_to(
        Rational(keel::i64{1}, BigInt(1000000)));
    const keel::f64 lo = m_iv.lo.to_f64();
    const keel::f64 hi = m_iv.hi.to_f64();
    return 0.5 * (lo + hi);
}

} // namespace stem::cas
