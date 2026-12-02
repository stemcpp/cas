#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/result.h"

namespace stem::cas {

struct FpPolyDivMod;
struct FpPolyExtGcd;

class FpPoly {
public:
    FpPoly() noexcept = default;
    explicit FpPoly(Allocator* alloc) noexcept : m_c(alloc) {}
    FpPoly(const FpPoly& o) : m_p(o.m_p), m_c(o.m_c.clone()) {}
    FpPoly& operator=(const FpPoly& o) {
        if (this != &o) {
            m_p = o.m_p;
            m_c = o.m_c.clone();
        }
        return *this;
    }
    FpPoly(FpPoly&&) noexcept = default;
    FpPoly& operator=(FpPoly&&) noexcept = default;

    FpPoly(u64 p, ArrayRef<u64> coeffs, Allocator* alloc = nullptr);
    FpPoly(u64 p, Array<u64>&& coeffs);

    [[nodiscard]] FpPoly clone(Allocator* alloc = nullptr) const {
        FpPoly out(alloc);
        out.m_p = m_p;
        out.m_c = m_c.clone(alloc);
        return out;
    }

    [[nodiscard]] static FpPoly constant(u64 p, u64 c);
    [[nodiscard]] static FpPoly monomial(u64 p, u64 c, usize exp);
    [[nodiscard]] static FpPoly x(u64 p);

    [[nodiscard]] u64 p() const noexcept { return m_p; }
    [[nodiscard]] bool has_p() const noexcept { return m_p != 0; }
    [[nodiscard]] i32 deg() const noexcept { return as<i32>(m_c.size()) - 1; }
    [[nodiscard]] bool is_zero() const noexcept { return m_c.empty(); }
    [[nodiscard]] bool is_one() const noexcept { return m_c.size() == 1 && m_c[0] == 1; }
    [[nodiscard]] u64 coeff(usize i) const noexcept { return i < m_c.size() ? m_c[i] : 0; }
    [[nodiscard]] u64 lc() const;

    friend FpPoly operator+(const FpPoly& a, const FpPoly& b);
    friend FpPoly operator-(const FpPoly& a, const FpPoly& b);
    friend FpPoly operator*(const FpPoly& a, const FpPoly& b);
    [[nodiscard]] FpPoly operator-() const;
    [[nodiscard]] FpPoly operator*(u64 k) const;

    [[nodiscard]] static Result<FpPolyDivMod> div_mod(const FpPoly& a, const FpPoly& b);
    friend FpPoly operator%(const FpPoly& a, const FpPoly& b);

    [[nodiscard]] static FpPoly gcd(const FpPoly& a, const FpPoly& b);
    [[nodiscard]] static Result<FpPolyExtGcd> ext_gcd(const FpPoly& a, const FpPoly& b);

    [[nodiscard]] FpPoly pow_mod(const BigInt& e, const FpPoly& m) const;
    [[nodiscard]] u64 eval(u64 x0) const;
    [[nodiscard]] FpPoly derivative() const;

    friend bool operator==(const FpPoly& a, const FpPoly& b);
    friend bool operator!=(const FpPoly& a, const FpPoly& b);

    [[nodiscard]] static Array<FpPoly> factor(const FpPoly& f);
    [[nodiscard]] bool is_irreducible() const;

    [[nodiscard]] usize size() const noexcept { return m_c.size(); }
    [[nodiscard]] ArrayRef<u64> coeffs() const noexcept KEEL_LIFETIMEBOUND { return m_c; }

private:
    static void check_same_field(const FpPoly& a, const FpPoly& b);
    void trim();
    static u64 inv_mod_p(u64 a, u64 p);

    u64 m_p = 0;
    Array<u64> m_c;
};

[[nodiscard]] FpPoly operator+(const FpPoly& a, const FpPoly& b);
[[nodiscard]] FpPoly operator-(const FpPoly& a, const FpPoly& b);
[[nodiscard]] FpPoly operator*(const FpPoly& a, const FpPoly& b);
[[nodiscard]] FpPoly operator%(const FpPoly& a, const FpPoly& b);
[[nodiscard]] bool operator==(const FpPoly& a, const FpPoly& b);
[[nodiscard]] bool operator!=(const FpPoly& a, const FpPoly& b);

struct FpPolyDivMod {
    FpPoly q{};
    FpPoly r{};
};

struct FpPolyExtGcd {
    FpPoly g{};
    FpPoly s{};
    FpPoly t{};
};

} // namespace stem::cas
