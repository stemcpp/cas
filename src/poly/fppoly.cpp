#include "keel/core.h"
#include "keel/algo.h"
#include "stem/cas/poly/fppoly.h"


#include "cas_internal.h"

using namespace keel;

namespace stem::cas {

namespace {

keel::u64 addMod(keel::u64 a, keel::u64 b, keel::u64 p)
{
    const keel::u64 s = a + b;
    return s >= p ? s - p : s;
}

keel::u64 subMod(keel::u64 a, keel::u64 b, keel::u64 p)
{
    return a >= b ? a - b : a + p - b;
}

keel::u64 mulMod(keel::u64 a, keel::u64 b, keel::u64 p)
{
    return (a * b) % p;
}

// Deterministic PRNG for Cantor-Zassenhaus (fixed seed per call chain).
keel::u64 fpNext(keel::u64 &state)
{
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1DULL;
}

} // namespace

void FpPoly::check_same_field(const FpPoly &a, const FpPoly &b)
{
    (void)a;
    (void)b;
    KEEL_DEBUG_ASSERT((!a.has_p() || !b.has_p() || a.m_p == b.m_p) && "FpPoly field mismatch");
}

FpPoly FpPoly::derivative() const
{
    FpPoly out;
    out.m_p = m_p;
    if (m_c.size() <= 1)
        return out;
    for (keel::usize i = 1; i < m_c.size(); ++i)
        out.m_c.push_back(mulMod(m_c[i], i % m_p, m_p));
    out.trim();
    return out;
}

FpPoly::FpPoly(keel::u64 p, ArrayRef<keel::u64> coeffs, Allocator* alloc)
    : m_p(p), m_c(Array<keel::u64>::from(coeffs, alloc))
{
    KEEL_DEBUG_ASSERT(p >= 3 && p < (keel::u64{1} << 31));
    for (keel::u64 &c : m_c)
        c %= p;
    trim();
}

FpPoly::FpPoly(keel::u64 p, keel::Array<keel::u64>&& coeffs)
    : m_p(p), m_c(keel::move(coeffs))
{
    KEEL_DEBUG_ASSERT(p >= 3 && p < (keel::u64{1} << 31));
    for (keel::u64 &c : m_c)
        c %= p;
    trim();
}

void FpPoly::trim()
{
    while (!m_c.empty() && m_c.back() == 0)
        m_c.pop_back();
}

FpPoly FpPoly::constant(keel::u64 p, keel::u64 c)
{
    return FpPoly(p, keel::Array<keel::u64>{c});
}

FpPoly FpPoly::monomial(keel::u64 p, keel::u64 c, keel::usize exp)
{
    keel::Array<keel::u64> cs(exp + 1, keel::u64{0});
    cs[exp] = c % p;
    return FpPoly(p, keel::move(cs));
}

FpPoly FpPoly::x(keel::u64 p)
{
    return monomial(p, 1, 1);
}

keel::u64 FpPoly::lc() const
{
    KEEL_DEBUG_ASSERT(!is_zero());
    return m_c.back();
}

FpPoly operator+(const FpPoly &a, const FpPoly &b)
{
    FpPoly::check_same_field(a, b);
    const keel::u64 p = a.has_p() ? a.m_p : b.m_p;
    FpPoly out;
    out.m_p = p;
    out.m_c.reserve(keel::max(a.m_c.size(), b.m_c.size()));
    for (keel::usize i = 0; i < keel::max(a.m_c.size(), b.m_c.size()); ++i)
        out.m_c.push_back(addMod(a.coeff(i), b.coeff(i), p));
    out.trim();
    return out;
}

FpPoly operator-(const FpPoly &a, const FpPoly &b)
{
    FpPoly::check_same_field(a, b);
    const keel::u64 p = a.has_p() ? a.m_p : b.m_p;
    FpPoly out;
    out.m_p = p;
    out.m_c.reserve(keel::max(a.m_c.size(), b.m_c.size()));
    for (keel::usize i = 0; i < keel::max(a.m_c.size(), b.m_c.size()); ++i)
        out.m_c.push_back(subMod(a.coeff(i), b.coeff(i), p));
    out.trim();
    return out;
}

FpPoly FpPoly::operator-() const
{
    FpPoly out;
    out.m_p = m_p;
    out.m_c.reserve(m_c.size());
    for (keel::u64 v : m_c)
        out.m_c.push_back(v == 0 ? 0 : m_p - v);
    return out;
}

FpPoly operator*(const FpPoly &a, const FpPoly &b)
{
    FpPoly::check_same_field(a, b);
    if (a.is_zero() || b.is_zero())
        return FpPoly();
    const keel::u64 p = a.m_p;
    FpPoly out;
    out.m_p = p;
    out.m_c.assign(a.m_c.size() + b.m_c.size() - 1, 0);
    for (keel::usize i = 0; i < a.m_c.size(); ++i)
        for (keel::usize j = 0; j < b.m_c.size(); ++j) {
            const keel::u64 v = mulMod(a.m_c[i], b.m_c[j], p);
            out.m_c[i + j] = addMod(out.m_c[i + j], v, p);
        }
    out.trim();
    return out;
}

FpPoly FpPoly::operator*(keel::u64 k) const
{
    FpPoly out;
    out.m_p = m_p;
    out.m_c.reserve(m_c.size());
    const keel::u64 kk = k % m_p;
    for (keel::u64 v : m_c)
        out.m_c.push_back(mulMod(v, kk, m_p));
    out.trim();
    return out;
}

keel::u64 FpPoly::inv_mod_p(keel::u64 a, keel::u64 p)
{
    KEEL_DEBUG_ASSERT(a % p != 0);
    keel::i64 t = 0, newt = 1;
    keel::i64 r = keel::as<keel::i64>(p), newr = keel::as<keel::i64>(a % p);
    while (newr != 0) {
        const keel::i64 q = r / newr;
        keel::i64 tmp = t - q * newt;
        t = newt;
        newt = tmp;
        tmp = r - q * newr;
        r = newr;
        newr = tmp;
    }
    KEEL_DEBUG_ASSERT(r == 1 && "inverse of a non-invertible element");
    keel::i64 result = t;
    if (result < 0)
        result += keel::as<keel::i64>(p);
    return keel::as<keel::u64>(result);
}

Result<FpPolyDivMod> FpPoly::div_mod(const FpPoly &a, const FpPoly &b)
{
    FpPoly::check_same_field(a, b);
    if (b.is_zero() || !b.has_p())
        return Error{ErrorCode::Singular};
    const keel::u64 p = b.m_p;
    FpPolyDivMod out{};
    out.r = a;
    out.r.m_p = p;
    out.q = FpPoly();
    out.q.m_p = p;
    if (a.is_zero() || a.deg() < b.deg())
        return out;
    out.q.m_c.assign(keel::as<keel::usize>(a.deg() - b.deg()) + 1, 0);
    const keel::u64 blcInv = inv_mod_p(b.lc(), p);
    while (!out.r.is_zero() && out.r.deg() >= b.deg()) {
        const keel::i32 shift = out.r.deg() - b.deg();
        const keel::u64 f = mulMod(out.r.lc(), blcInv, p);
        out.q.m_c[keel::as<keel::usize>(shift)] =
            addMod(out.q.m_c[keel::as<keel::usize>(shift)], f, p);
        for (keel::usize j = 0; j < b.m_c.size(); ++j)
            out.r.m_c[j + keel::as<keel::usize>(shift)] =
                subMod(out.r.m_c[j + keel::as<keel::usize>(shift)], mulMod(f, b.m_c[j], p), p);
        out.r.trim();
    }
    return out;
}

FpPoly operator%(const FpPoly &a, const FpPoly &b)
{
    FpPoly q, r;
    detail::fppoly_div_mod_into(a, b, q, r);
    return r;
}

FpPoly FpPoly::gcd(const FpPoly &a, const FpPoly &b)
{
    FpPoly::check_same_field(a, b);
    const keel::u64 p = a.has_p() ? a.m_p : b.m_p;
    FpPoly x = a, y = b;
    x.m_p = p;
    y.m_p = p;
    while (!y.is_zero()) {
        FpPoly q, r;
        detail::fppoly_div_mod_into(x, y, q, r);
        x = keel::move(y);
        y = keel::move(r);
    }
    if (!x.is_zero())
        x = x * inv_mod_p(x.lc(), p);
    return x;
}

Result<FpPolyExtGcd> FpPoly::ext_gcd(const FpPoly &a, const FpPoly &b)
{
    check_same_field(a, b);
    const keel::u64 p = a.has_p() ? a.m_p : b.m_p;
    if (p == 0)
        return Error{ErrorCode::InvalidArgument};
    FpPoly r0 = a, r1 = b;
    r0.m_p = p;
    r1.m_p = p;
    FpPoly s0 = constant(p, 1), s1 = constant(p, 0);
    FpPoly t0 = constant(p, 0), t1 = constant(p, 1);
    while (!r1.is_zero()) {
        KEEL_TRY_ASSIGN(FpPolyDivMod dm, div_mod(r0, r1));
        FpPoly s2 = s0 - dm.q * s1;
        FpPoly t2 = t0 - dm.q * t1;
        r0 = keel::move(r1);
        r1 = keel::move(dm.r);
        s0 = keel::move(s1);
        s1 = keel::move(s2);
        t0 = keel::move(t1);
        t1 = keel::move(t2);
    }
    if (r0.is_zero())
        return Error{ErrorCode::Singular};
    const keel::u64 inv = inv_mod_p(r0.lc(), p);
    FpPolyExtGcd out{};
    out.g = r0 * inv;
    out.s = s0 * inv;
    out.t = t0 * inv;
    return out;
}

FpPoly FpPoly::pow_mod(const BigInt &e, const FpPoly &m) const
{
    KEEL_DEBUG_ASSERT(!m.is_zero() && m.has_p());
    FpPoly result = constant(m.m_p, 1);
    FpPoly base = *this;
    base.m_p = m.m_p;
    base = base % m;
    BigInt n = e;
    while (n.signum() > 0) {
        BigInt q2, r2;
        detail::bigint_div_mod_into(n, BigInt(2), q2, r2);
        if (!r2.is_zero())
            result = (result * base) % m;
        base = (base * base) % m;
        n = keel::move(q2);
    }
    return result;
}

keel::u64 FpPoly::eval(keel::u64 x0) const
{
    keel::u64 acc = 0;
    for (keel::usize i = m_c.size(); i-- > 0;)
        acc = addMod(mulMod(acc, x0 % m_p, m_p), m_c[i], m_p);
    return acc;
}

bool operator==(const FpPoly &a, const FpPoly &b)
{
    if (a.is_zero() || b.is_zero())
        return a.m_c.empty() && b.m_c.empty();
    return a.m_p == b.m_p && a.m_c == b.m_c;
}

bool operator!=(const FpPoly &a, const FpPoly &b)
{
    return !(a == b);
}

// ── factorization ──────────────────────────────────────────────

namespace {

// Cantor-Zassenhaus equal-degree splitting: all irreducible factors of
// g have degree d. Deterministic via the fixed-seed PRNG.
void edf(const FpPoly &g, keel::i32 d, keel::Array<FpPoly> &out, keel::u64 &rng)
{
    KEEL_DEBUG_ASSERT(!g.is_zero());
    if (g.deg() < d) {
        out.push_back(g);
        return;
    }
    if (g.deg() == d) {
        out.push_back(g);
        return;
    }
    const keel::u64 p = g.p();
    while (true) {
        // random poly of degree < deg(g), not constant
        const keel::i32 degA = 1 + keel::as<keel::i32>(fpNext(rng) % keel::as<keel::u64>(g.deg()));
        keel::Array<keel::u64> cs;
        for (keel::i32 i = 0; i <= degA; ++i)
            cs.push_back(fpNext(rng) % p);
        const FpPoly a(p, keel::move(cs));
        if (a.is_zero() || a.deg() == 0)
            continue;
        // exponent (p^d - 1)/2
        BigInt e = BigInt::pow_u64(BigInt(p), keel::as<keel::u64>(d));
        e = (e - BigInt(1)) >> 1;
        const FpPoly b = a.pow_mod(e, g);
        const FpPoly h = FpPoly::gcd(b - FpPoly::constant(p, 1), g);
        if (!h.is_zero() && h.deg() > 0 && h.deg() < g.deg()) {
            FpPoly q, r;
            detail::fppoly_div_mod_into(g, h, q, r);
            KEEL_DEBUG_ASSERT(r.is_zero());
            edf(h, d, out, rng);
            edf(q, d, out, rng);
            return;
        }
    }
}

} // namespace

keel::Array<FpPoly> FpPoly::factor(const FpPoly &f)
{
    KEEL_DEBUG_ASSERT(f.has_p() && !f.is_zero());
    const keel::u64 p = f.p();
    keel::Array<FpPoly> out;
    if (f.deg() < 1)
        return out;

    // Squarefree part: f / gcd(f, f').
    FpPoly d = f.derivative();
    FpPoly g = FpPoly::gcd(f, d);
    FpPoly sf;
    if (g.is_one() || g.is_zero()) {
        sf = f;
    } else {
        FpPoly q, r;
        detail::fppoly_div_mod_into(f, g, q, r);
        KEEL_DEBUG_ASSERT(r.is_zero());
        sf = keel::move(q);
    }
    if (sf.deg() < 1)
        return out;
    sf = sf * inv_mod_p(sf.lc(), p); // monic

    // Distinct-degree factorization: h tracks x^(p^k) mod sf.
    keel::u64 rng = 0x9E3779B97F4A7C15ULL;
    FpPoly h = FpPoly::x(p) % sf;
    FpPoly rest = sf;
    keel::i32 degd = 0;
    while (rest.deg() >= 1) {
        ++degd;
        h = h.pow_mod(BigInt(p), rest);
        FpPoly fac = FpPoly::gcd(h - FpPoly::x(p), rest);
        if (fac.deg() > 0) {
            if (fac.deg() == degd)
                out.push_back(fac);
            else
                edf(fac, degd, out, rng);
            FpPoly q, r;
            detail::fppoly_div_mod_into(rest, fac, q, r);
            KEEL_DEBUG_ASSERT(r.is_zero());
            rest = keel::move(q);
            h = h % rest;
        }
        if (rest.deg() == 0)
            break;
    }
    keel::sort(out.begin(), out.end(), [](const FpPoly &a, const FpPoly &b) {
        if (a.deg() != b.deg())
            return a.deg() < b.deg();
        for (keel::usize i = a.size(); i-- > 0;)
            if (a.coeff(i) != b.coeff(i))
                return a.coeff(i) < b.coeff(i);
        return false;
    });
    return out;
}

bool FpPoly::is_irreducible() const
{
    if (deg() < 1)
        return false;
    FpPoly m = *this;
    if (m.lc() != 1)
        m = m * inv_mod_p(m.lc(), m_p);
    // x^(p^d) == x (mod g)?
    const BigInt pd = BigInt::pow_u64(BigInt(m_p), keel::as<keel::u64>(deg()));
    const FpPoly h = FpPoly::x(m_p).pow_mod(pd, m);
    if ((h - FpPoly::x(m_p)) % m != FpPoly())
        return false;
    // gcd(x^(p^(d/q)) - x, g) == 1 for each prime q | d.
    keel::i32 dd = deg();
    for (keel::i32 q = 2; q * q <= dd; ++q) {
        if (dd % q != 0)
            continue;
        while (dd % q == 0)
            dd /= q;
        const BigInt pk = BigInt::pow_u64(BigInt(m_p), keel::as<keel::u64>(deg() / q));
        const FpPoly hq = FpPoly::x(m_p).pow_mod(pk, m);
        if (!(FpPoly::gcd(hq - FpPoly::x(m_p), m)).is_one())
            return false;
    }
    if (dd > 1) {
        const BigInt pk = BigInt::pow_u64(BigInt(m_p), keel::as<keel::u64>(deg() / dd));
        const FpPoly hq = FpPoly::x(m_p).pow_mod(pk, m);
        if (!(FpPoly::gcd(hq - FpPoly::x(m_p), m)).is_one())
            return false;
    }
    return true;
}

} // namespace stem::cas
