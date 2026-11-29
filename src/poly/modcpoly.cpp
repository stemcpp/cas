#include "keel/core.h"
#include "keel/cas/poly/modcpoly.h"


#include "cas_internal.h"

namespace keel::cas {

namespace {

const Rational R1()
{
    return Rational(keel::i64{1});
}

} // namespace

void ModCPoly::check_same_ring(const ModCPoly &a, const ModCPoly &b)
{
    (void)a;
    (void)b;
    KEEL_CAS_ASSERT((!a.has_ring() || !b.has_ring() || a.m_ring == b.m_ring) &&
           "ModCPoly operands from different rings");
}

// ── ModCRing ───────────────────────────────────────────────────

ModCRing::ModCRing(UPoly c)
{
    KEEL_CAS_ASSERT(!c.is_zero() && c.deg() >= 1);
    c.make_monic();
    m_c = keel::move(c);
    m_zero = UPoly();
    m_one = UPoly(R1());
}

UPoly ModCRing::add(const UPoly &a, const UPoly &b) const
{
    return reduce(a + b);
}

UPoly ModCRing::sub(const UPoly &a, const UPoly &b) const
{
    return reduce(a - b);
}

UPoly ModCRing::neg(const UPoly &a) const
{
    return -a;
}

UPoly ModCRing::mul(const UPoly &a, const UPoly &b) const
{
    if (m_c.deg() == 2) {
        // Closed form for the quadratic modulus t^2 = -p*t - q: no
        // division-based reduction inside the hot Euclidean loops
        // (thousands of ring multiplications per gcd, each formerly
        // paying a full polynomial division in reduce()).
        KEEL_CAS_ASSERT(a.deg() < 2 && b.deg() < 2 && "ring element out of normal form");
        const Rational &p = m_c.coeff(1);
        const Rational &q = m_c.coeff(0);
        const Rational &a0 = a.coeff(0);
        const Rational a1 = a.coeff(1);
        const Rational &b0 = b.coeff(0);
        const Rational b1 = b.coeff(1);
        const Rational t2 = a1 * b1; // coefficient of t^2 before reduction
        const Rational m0 = a0 * b0 - q * t2;
        const Rational m1 = a0 * b1 + a1 * b0 - p * t2;
        return UPoly(keel::Array<Rational>{m0, m1});
    }
    if (m_c.deg() == 3) {
        // Closed form for the cubic modulus t^3 = -k2*t^2 - k1*t - k0
        // (same rationale as the quadratic case: the RootOf branch's
        // per-point loops pay thousands of ring multiplications, and
        // reduce() is a division there).
        KEEL_CAS_ASSERT(a.deg() < 3 && b.deg() < 3 && "ring element out of normal form");
        const Rational &k2 = m_c.coeff(2);
        const Rational &k1 = m_c.coeff(1);
        const Rational &k0 = m_c.coeff(0);
        const Rational a0 = a.coeff(0), a1 = a.coeff(1), a2 = a.coeff(2);
        const Rational b0 = b.coeff(0), b1 = b.coeff(1), b2 = b.coeff(2);
        const Rational p0 = a0 * b0;
        const Rational p1 = a0 * b1 + a1 * b0;
        const Rational p2 = a0 * b2 + a1 * b1 + a2 * b0;
        const Rational p3 = a1 * b2 + a2 * b1;
        const Rational p4 = a2 * b2;
        // t^4 = t*t^3 -> (k2^2 - k1)t^2 + (k2*k1 - k0)t + k2*k0
        const Rational m0 = p0 - k0 * p3 + k0 * k2 * p4;
        const Rational m1 = p1 - k1 * p3 + (k2 * k1 - k0) * p4;
        const Rational m2 = p2 - k2 * p3 + (k2 * k2 - k1) * p4;
        return UPoly(keel::Array<Rational>{m0, m1, m2});
    }
    return reduce(a * b);
}

UPoly ModCRing::div(const UPoly &a, const UPoly &b) const
{
    return mul(a, inv(b));
}

UPoly ModCRing::inv(const UPoly &a) const
{
    KEEL_CAS_ASSERT(!a.is_zero());
    if (m_c.deg() == 2) {
        // Quadratic conjugate t -> -p - t: (a0 + a1*t) * conj(a) is
        // the rational norm N = a0^2 - p*a0*a1 + q*a1^2, nonzero for
        // a != 0 because c is irreducible (the ring is a field), so
        // the inverse is conj(a)/N — no extended Euclid.
        KEEL_CAS_ASSERT(a.deg() < 2 && "ring element out of normal form");
        const Rational &p = m_c.coeff(1);
        const Rational &q = m_c.coeff(0);
        const Rational &a0 = a.coeff(0);
        const Rational a1 = a.coeff(1);
        const Rational n = a0 * a0 - p * a0 * a1 + q * a1 * a1;
        KEEL_CAS_ASSERT(!n.is_zero() && "nonzero element has zero norm: c reducible?");
        const Rational i0 = (a0 - p * a1) / n;
        const Rational i1 = Rational(keel::i64{-1}) * a1 / n;
        return UPoly(keel::Array<Rational>{i0, i1});
    }
    return UPoly::inv_mod(a, m_c);
}

bool ModCRing::is_one(const UPoly &a) const
{
    return a == m_one;
}

// ── ModCPoly ───────────────────────────────────────────────────

const ModCRing &ModCPoly::ring() const
{
    KEEL_CAS_ASSERT(m_ring != nullptr);
    return *m_ring;
}

void ModCPoly::trim()
{
    while (!m_c.empty() && m_c.back().is_zero())
        m_c.pop_back();
}

ModCPoly::ModCPoly(const ModCRing &ring, ArrayRef<UPoly> coeffs)
    : m_ring(&ring), m_c(Array<UPoly>::from(coeffs))
{
    for (UPoly &c : m_c) {
        KEEL_CAS_ASSERT(c.deg() < m_ring->modulus().deg() && "unreduced coefficient");
        c = m_ring->reduce(c);
    }
    trim();
}

ModCPoly::ModCPoly(const ModCRing &ring, keel::Array<UPoly>&& coeffs)
    : m_ring(&ring), m_c(keel::move(coeffs))
{
    for (UPoly &c : m_c) {
        KEEL_CAS_ASSERT(c.deg() < m_ring->modulus().deg() && "unreduced coefficient");
        c = m_ring->reduce(c);
    }
    trim();
}

ModCPoly ModCPoly::constant(const ModCRing &ring, UPoly c0)
{
    keel::Array<UPoly> cs;
    cs.push_back(keel::move(c0));
    return ModCPoly(ring, keel::move(cs));
}

ModCPoly ModCPoly::monomial(const ModCRing &ring, UPoly c0, keel::usize exp)
{
    keel::Array<UPoly> cs(exp + 1, ring.zero());
    cs[exp] = keel::move(c0);
    return ModCPoly(ring, keel::move(cs));
}

const UPoly &ModCPoly::lc() const
{
    KEEL_CAS_ASSERT(!is_zero());
    return m_c.back();
}

ModCPoly operator+(const ModCPoly &a, const ModCPoly &b)
{
    ModCPoly::check_same_ring(a, b);
    const ModCRing *rg = a.has_ring() ? a.m_ring : b.m_ring;
    KEEL_CAS_ASSERT(rg != nullptr);
    keel::Array<UPoly> cs;
    cs.reserve(keel::max(a.m_c.size(), b.m_c.size()));
    for (keel::usize i = 0; i < keel::max(a.m_c.size(), b.m_c.size()); ++i)
        cs.push_back(rg->add(a.coeff(i), b.coeff(i)));
    return ModCPoly(*rg, keel::move(cs));
}

ModCPoly operator-(const ModCPoly &a, const ModCPoly &b)
{
    ModCPoly::check_same_ring(a, b);
    const ModCRing *rg = a.has_ring() ? a.m_ring : b.m_ring;
    KEEL_CAS_ASSERT(rg != nullptr);
    keel::Array<UPoly> cs;
    cs.reserve(keel::max(a.m_c.size(), b.m_c.size()));
    for (keel::usize i = 0; i < keel::max(a.m_c.size(), b.m_c.size()); ++i)
        cs.push_back(rg->sub(a.coeff(i), b.coeff(i)));
    return ModCPoly(*rg, keel::move(cs));
}

ModCPoly ModCPoly::operator-() const
{
    if (!has_ring())
        return *this;
    ModCPoly out;
    out.m_ring = m_ring;
    out.m_c.reserve(m_c.size());
    for (const UPoly &c : m_c)
        out.m_c.push_back(m_ring->neg(c));
    return out;
}

ModCPoly operator*(const ModCPoly &a, const ModCPoly &b)
{
    ModCPoly::check_same_ring(a, b);
    if (a.is_zero() || b.is_zero())
        return ModCPoly();
    const ModCRing &r = a.ring();
    keel::Array<UPoly> cs(a.m_c.size() + b.m_c.size() - 1, r.zero());
    for (keel::usize i = 0; i < a.m_c.size(); ++i)
        for (keel::usize j = 0; j < b.m_c.size(); ++j)
            cs[i + j] = r.add(cs[i + j], r.mul(a.m_c[i], b.m_c[j]));
    return ModCPoly(r, keel::move(cs));
}

void ModCPoly::div_mod(const ModCPoly &a, const ModCPoly &b,
                      ModCPoly &q, ModCPoly &r)
{
    ModCPoly::check_same_ring(a, b);
    KEEL_CAS_ASSERT(!b.is_zero() && b.has_ring());
    const ModCRing &ring = b.ring();
    r = a;
    q = ModCPoly();
    q.m_ring = &ring;
    if (a.is_zero() || a.deg() < b.deg())
        return;
    q.m_c.assign(keel::as<keel::usize>(a.deg() - b.deg()) + 1, ring.zero());
    const UPoly blcInv = ring.inv(b.lc());
    while (!r.is_zero() && r.deg() >= b.deg()) {
        const keel::i32 shift = r.deg() - b.deg();
        const UPoly f = ring.mul(r.lc(), blcInv);
        q.m_c[keel::as<keel::usize>(shift)] = ring.add(q.m_c[keel::as<keel::usize>(shift)], f);
        for (keel::usize j = 0; j < b.m_c.size(); ++j)
            r.m_c[j + keel::as<keel::usize>(shift)] =
                ring.sub(r.m_c[j + keel::as<keel::usize>(shift)],
                         ring.mul(f, b.m_c[j]));
        r.trim();
    }
}

void ModCPoly::make_monic()
{
    KEEL_CAS_ASSERT(!is_zero());
    const UPoly k = m_ring->inv(lc());
    for (UPoly &c : m_c)
        c = m_ring->mul(c, k);
}

ModCPoly ModCPoly::gcd(const ModCPoly &a, const ModCPoly &b)
{
    // Monic Euclidean loop, same rationale as UPoly::gcd: normalizing
    // every remainder keeps the ring-coefficient fractions at
    // polynomial growth (the raw loop let them explode - the second
    // divMod alone cost 3x the first on the profile task).
    ModCPoly::check_same_ring(a, b);
    ModCPoly x = a, y = b;
    if (!y.is_zero())
        y.make_monic();
    while (!y.is_zero()) {
        ModCPoly q, r;
        div_mod(x, y, q, r);
        x = y;
        y = r;
        if (!y.is_zero())
            y.make_monic();
    }
    if (!x.is_zero())
        x.make_monic();
    return x;
}

bool operator==(const ModCPoly &a, const ModCPoly &b)
{
    if (a.is_zero() || b.is_zero())
        return a.m_c.empty() && b.m_c.empty();
    ModCPoly::check_same_ring(a, b);
    return a.m_c == b.m_c;
}

bool operator!=(const ModCPoly &a, const ModCPoly &b)
{
    return !(a == b);
}

keel::String ModCPoly::to_string(Allocator* alloc) const
{
    keel::String out(alloc);
    for (const UPoly &c : m_c) {
        if (!out.empty())
            out.push_back('|');
        bool first = true;
        for (const Rational &q : c.coeffs()) {
            if (!first)
                out.push_back(',');
            out.append(q.to_string());
            first = false;
        }
    }
    return out;
}

} // namespace keel::cas
