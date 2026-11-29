#include "keel/core.h"
#include "keel/format.h"
#include "keel/cas/poly/upoly.h"


#include "cas_internal.h"

namespace keel::cas {

UPoly::UPoly(Rational c, Allocator* alloc)
    : m_c(alloc)
{
    if (!c.is_zero())
        m_c.push_back(keel::move(c));
}

UPoly::UPoly(ArrayRef<Rational> coeffs, Allocator* alloc)
    : m_c(Array<Rational>::from(coeffs, alloc))
{
    trim();
}

UPoly UPoly::monomial(Rational c, keel::u64 exp, Allocator* alloc)
{
    UPoly out(alloc);
    if (!c.is_zero()) {
        out.m_c.assign(keel::as<keel::usize>(exp) + 1,
                      Rational(keel::i64{0}));
        out.m_c[keel::as<keel::usize>(exp)] = keel::move(c);
    }
    return out;
}

void UPoly::trim()
{
    while (!m_c.empty() && m_c.back().is_zero())
        m_c.pop_back();
}

void UPoly::make_monic()
{
    KEEL_CAS_ASSERT(!is_zero());
    const Rational inv = Rational(keel::i64{1}) / lc();
    for (Rational &c : m_c)
        c *= inv;
    trim();
}

const Rational &UPoly::lc() const
{
    KEEL_CAS_ASSERT(!is_zero());
    return m_c.back();
}

Rational UPoly::eval(const Rational &x) const
{
    Rational acc(keel::i64{0});
    for (keel::usize i = m_c.size(); i-- > 0;)
        acc = acc * x + m_c[i];
    return acc;
}

UPoly operator+(const UPoly &a, const UPoly &b)
{
    UPoly out;
    out.m_c.reserve(keel::max(a.m_c.size(), b.m_c.size()));
    for (keel::usize i = 0; i < keel::max(a.m_c.size(), b.m_c.size()); ++i)
        out.m_c.push_back(a.coeff(i) + b.coeff(i));
    out.trim();
    return out;
}

UPoly operator-(const UPoly &a, const UPoly &b)
{
    UPoly out;
    out.m_c.reserve(keel::max(a.m_c.size(), b.m_c.size()));
    for (keel::usize i = 0; i < keel::max(a.m_c.size(), b.m_c.size()); ++i)
        out.m_c.push_back(a.coeff(i) - b.coeff(i));
    out.trim();
    return out;
}

UPoly UPoly::operator-() const
{
    UPoly out;
    out.m_c.reserve(m_c.size());
    for (const Rational &c : m_c)
        out.m_c.push_back(-c);
    return out;
}

UPoly operator*(const UPoly &a, const UPoly &b)
{
    if (a.is_zero() || b.is_zero())
        return UPoly();
    UPoly out;
    out.m_c.assign(a.m_c.size() + b.m_c.size() - 1, Rational(keel::i64{0}));
    for (keel::usize i = 0; i < a.m_c.size(); ++i)
        for (keel::usize j = 0; j < b.m_c.size(); ++j)
            out.m_c[i + j] += a.m_c[i] * b.m_c[j];
    out.trim();
    return out;
}

UPoly operator*(const UPoly &a, const Rational &k)
{
    if (k.is_zero())
        return UPoly();
    UPoly out;
    out.m_c.reserve(a.m_c.size());
    for (const Rational &c : a.m_c)
        out.m_c.push_back(c * k);
    return out;
}

UPoly operator*(const Rational &k, const UPoly &a)
{
    return a * k;
}

void UPoly::div_mod(const UPoly &a, const UPoly &b, UPoly &q, UPoly &r)
{
    KEEL_CAS_ASSERT(!b.is_zero() && "UPoly division by zero");
    const UPoly aCopy = a;
    const UPoly bCopy = b;
    r = aCopy;
    q = UPoly();
    if (aCopy.is_zero() || aCopy.deg() < bCopy.deg())
        return;
    q.m_c.assign(keel::as<keel::usize>(aCopy.deg() - bCopy.deg()) + 1,
                Rational(keel::i64{0}));
    const Rational blcInv = Rational(keel::i64{1}) / bCopy.lc();
    while (!r.is_zero() && r.deg() >= bCopy.deg()) {
        const keel::i32 shift = r.deg() - bCopy.deg();
        const Rational f = r.lc() * blcInv;
        q.m_c[keel::as<keel::usize>(shift)] += f;
        for (keel::usize j = 0; j < bCopy.m_c.size(); ++j)
            r.m_c[j + keel::as<keel::usize>(shift)] -= f * bCopy.m_c[j];
        r.trim();
    }
}

Error UPoly::checked_div_mod(const UPoly &a, const UPoly &b, UPoly &q, UPoly &r)
{
    if (b.is_zero()) return Error{ErrorCode::Singular};
    div_mod(a, b, q, r);
    return Error::ok();
}

UPoly operator%(const UPoly &a, const UPoly &b)
{
    UPoly q, r;
    UPoly::div_mod(a, b, q, r);
    return r;
}

UPoly UPoly::inv_mod(const UPoly &u, const UPoly &m)
{
    KEEL_CAS_ASSERT(!m.is_zero());
    // Monic extended Euclid: normalizing the remainder chain keeps the
    // cofactor coefficients at polynomial growth instead of the
    // exponential blow-up of the raw PRS (the quadratic/cubic ring
    // inversions sit inside every ModCPoly division). The ideal (m)
    // is unchanged by taking the monic associate, and each
    // normalization of r is compensated in the s cofactor so the
    // Bezout identity s*u = r (mod m) holds throughout.
    UPoly mm = m;
    mm.make_monic();
    UPoly r0 = mm;
    UPoly r1 = u % mm;
    UPoly s0, s1(Rational(keel::i64{1}));
    if (!r1.is_zero()) {
        s1 = s1 * (Rational(keel::i64{1}) / r1.lc());
        r1.make_monic();
    }
    while (!r1.is_zero()) {
        UPoly q, r;
        UPoly::div_mod(r0, r1, q, r);
        UPoly s2 = s0 - q * s1;
        r0 = r1;
        s0 = s1;
        s1 = s2;
        if (!r.is_zero()) {
            s1 = s1 * (Rational(keel::i64{1}) / r.lc());
            r.make_monic();
        }
        r1 = r;
    }
    KEEL_CAS_ASSERT(r0.is_const() && !r0.is_zero() && "invMod: gcd is not a constant");
    return s0; // r0 is the monic constant 1, so s0*u == 1 (mod m)
}

UPoly UPoly::derivative() const
{
    UPoly out;
    if (m_c.size() <= 1)
        return out;
    out.m_c.reserve(m_c.size() - 1);
    for (keel::usize i = 1; i < m_c.size(); ++i)
        out.m_c.push_back(m_c[i] * Rational(keel::as<keel::i64>(i)));
    out.trim();
    return out;
}

UPoly UPoly::pow_u64(keel::u64 n) const
{
    UPoly result(Rational(keel::i64{1}));
    UPoly base = *this;
    while (n != 0) {
        if (n & 1)
            result = result * base;
        n >>= 1;
        if (n != 0)
            base = base * base;
    }
    return result;
}

UPoly UPoly::gcd(const UPoly &a, const UPoly &b)
{
    // Monic Euclidean loop: normalizing every remainder keeps the
    // rational coefficients at polynomial growth instead of the
    // exponential blow-up of the raw PRS — the residue sweeps call
    // this gcd once per rational residue with big fractional inputs.
    UPoly x = a, y = b;
    if (!y.is_zero())
        y.make_monic();
    while (!y.is_zero()) {
        UPoly q, r;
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

UPoly UPoly::squarefree_part() const
{
    if (is_zero())
        return UPoly();
    const UPoly g = gcd(*this, derivative());
    if (g.is_const())
        return *this;
    UPoly q, r;
    div_mod(*this, g, q, r);
    KEEL_CAS_ASSERT(r.is_zero());
    return q;
}

keel::Array<UPoly> UPoly::squarefree_decomposition() const
{
    KEEL_CAS_ASSERT(!is_zero() && "squarefreeDecomposition of zero");
    // Yun's algorithm operates on the monic associate; the identity
    // A == lc(A) * F_1^1 * ... * F_k^k carries the scalar separately.
    UPoly am = *this;
    am.make_monic();
    const UPoly d = am.derivative();
    const UPoly c = gcd(am, d);

    UPoly q, r;
    div_mod(am, c, q, r);
    UPoly w = q;
    div_mod(d, c, q, r);
    UPoly v = q;

    keel::Array<UPoly> out;
    const UPoly one(Rational(keel::i64{1}));
    while (!(w == one)) {
        const UPoly z = v - w.derivative();
        const UPoly f = gcd(w, z);
        out.push_back(f);
        div_mod(w, f, q, r);
        w = q;
        div_mod(z, f, q, r);
        v = q;
    }
    return out;
}

// Resultant via the exact Euclidean recursion over Q:
//   res(A, B) = (-1)^(deg A * deg B) * res(B, A)
//   res(A, c) = c^(deg A)                    (constant c)
//   res(A, B) = lc(B)^(deg A - deg R) * res(R, B),  A = Q*B + R
// Coefficients stay exact (Rational); the subresultant/PRS form over Z
// is a performance upgrade, not a correctness one.
Rational UPoly::resultant(const UPoly &a, const UPoly &b)
{
    if (a.is_zero() || b.is_zero())
        return Rational(keel::i64{0});

    const UPoly *hi = &a, *lo = &b;
    if (hi->deg() < lo->deg()) {
        keel::swap(hi, lo);
        const keel::i64 mn = keel::as<keel::i64>(a.deg()) *
                             keel::as<keel::i64>(b.deg());
        if (mn & 1)
            return -resultant(*hi, *lo);
        return resultant(*hi, *lo);
    }

    if (lo->deg() == 0)
        return Rational::pow_u64(lo->lc(), keel::as<keel::u64>(hi->deg()));

    UPoly q, r;
    div_mod(*hi, *lo, q, r);
    if (r.is_zero())
        return Rational(keel::i64{0});
    const Rational factor = Rational::pow_u64(
        lo->lc(), keel::as<keel::u64>(hi->deg() - r.deg()));
    return factor * resultant(r, *lo);
}

bool operator==(const UPoly &a, const UPoly &b)
{
    return a.m_c == b.m_c;
}

bool operator!=(const UPoly &a, const UPoly &b)
{
    return !(a == b);
}

keel::String UPoly::to_string(StringRef var, Allocator* alloc) const
{
    if (is_zero())
        return keel::String::from("0", alloc);
    keel::String out(alloc);
    for (keel::usize k = m_c.size(); k-- > 0;) {
        if (m_c[k].is_zero())
            continue;
        const bool negative = m_c[k].signum() < 0;
        const Rational mag = m_c[k].abs();
        if (out.empty()) {
            if (negative)
                out.push_back('-');
        } else {
            out.append(negative ? " - " : " + ");
        }
        const bool is_one = mag == Rational(keel::i64{1});
        if (k == 0 || !is_one)
            out.append(mag.to_string());
        if (k > 0) {
            if (!is_one)
                out.push_back('*');
            out.append(var);
            if (k > 1) {
                keel::format_into(out, "^{}", k);
            }
        }
    }
    return out;
}

} // namespace keel::cas
