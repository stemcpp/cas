#include "keel/core.h"
#include "keel/format.h"
#include "stem/cas/poly/upoly.h"


#include "cas_internal.h"

using namespace keel;

namespace stem::cas {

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
    KEEL_DEBUG_ASSERT(!is_zero());
    const Rational inv = Rational(keel::i64{1}) / lc();
    for (Rational &c : m_c)
        c *= inv;
    trim();
}

const Rational &UPoly::lc() const
{
    KEEL_DEBUG_ASSERT(!is_zero());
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

Result<UPolyDivMod> UPoly::div_mod(const UPoly &a, const UPoly &b)
{
    if (b.is_zero())
        return Error{ErrorCode::Singular};
    UPolyDivMod out{};
    out.r = a;
    if (a.is_zero() || a.deg() < b.deg())
        return out;
    out.q.m_c.assign(keel::as<keel::usize>(a.deg() - b.deg()) + 1,
                     Rational(keel::i64{0}));
    const Rational blcInv = Rational(keel::i64{1}) / b.lc();
    while (!out.r.is_zero() && out.r.deg() >= b.deg()) {
        const keel::i32 shift = out.r.deg() - b.deg();
        const Rational f = out.r.lc() * blcInv;
        out.q.m_c[keel::as<keel::usize>(shift)] += f;
        for (keel::usize j = 0; j < b.m_c.size(); ++j)
            out.r.m_c[j + keel::as<keel::usize>(shift)] -= f * b.m_c[j];
        out.r.trim();
    }
    return out;
}

UPoly operator%(const UPoly &a, const UPoly &b)
{
    KEEL_DEBUG_ASSERT(!b.is_zero() && "UPoly modulo by zero");
    auto dm = UPoly::div_mod(a, b);
    return dm.is_ok() ? keel::move(dm.value().r) : UPoly();
}

Result<UPoly> UPoly::inv_mod(const UPoly &u, const UPoly &m)
{
    if (m.is_zero())
        return Error{ErrorCode::Singular};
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
        KEEL_TRY_ASSIGN(UPolyDivMod dm, UPoly::div_mod(r0, r1));
        UPoly s2 = s0 - dm.q * s1;
        r0 = keel::move(r1);
        s0 = keel::move(s1);
        s1 = keel::move(s2);
        if (!dm.r.is_zero()) {
            s1 = s1 * (Rational(keel::i64{1}) / dm.r.lc());
            dm.r.make_monic();
        }
        r1 = keel::move(dm.r);
    }
    if (!r0.is_const() || r0.is_zero())
        return Error{ErrorCode::Singular};
    return s0;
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
    UPoly x = a, y = b;
    if (!y.is_zero())
        y.make_monic();
    while (!y.is_zero()) {
        UPoly q, r;
        detail::upoly_div_mod_into(x, y, q, r);
        x = keel::move(y);
        y = keel::move(r);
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
    detail::upoly_div_mod_into(*this, g, q, r);
    KEEL_DEBUG_ASSERT(r.is_zero());
    return q;
}

keel::Array<UPoly> UPoly::squarefree_decomposition() const
{
    KEEL_DEBUG_ASSERT(!is_zero() && "squarefreeDecomposition of zero");
    UPoly am = *this;
    am.make_monic();
    const UPoly d = am.derivative();
    const UPoly c = gcd(am, d);

    UPoly q, r;
    detail::upoly_div_mod_into(am, c, q, r);
    UPoly w = keel::move(q);
    detail::upoly_div_mod_into(d, c, q, r);
    UPoly v = keel::move(q);

    keel::Array<UPoly> out;
    const UPoly one(Rational(keel::i64{1}));
    while (!(w == one)) {
        const UPoly z = v - w.derivative();
        const UPoly f = gcd(w, z);
        out.push_back(f);
        detail::upoly_div_mod_into(w, f, q, r);
        w = keel::move(q);
        detail::upoly_div_mod_into(z, f, q, r);
        v = keel::move(q);
    }
    return out;
}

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
    detail::upoly_div_mod_into(*hi, *lo, q, r);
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

} // namespace stem::cas
