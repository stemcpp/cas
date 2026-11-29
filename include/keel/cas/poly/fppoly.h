#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/core.h"

namespace keel::cas {

class FpPoly {
public:
    FpPoly() noexcept = default;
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

    FpPoly(u64 p, ArrayRef<u64> coeffs);
    FpPoly(u64 p, Array<u64>&& coeffs);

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

    [[nodiscard]] friend FpPoly operator+(const FpPoly& a, const FpPoly& b);
    [[nodiscard]] friend FpPoly operator-(const FpPoly& a, const FpPoly& b);
    [[nodiscard]] friend FpPoly operator*(const FpPoly& a, const FpPoly& b);
    [[nodiscard]] FpPoly operator-() const;
    [[nodiscard]] FpPoly operator*(u64 k) const;

    static void div_mod(const FpPoly& a, const FpPoly& b, FpPoly& q, FpPoly& r);
    [[nodiscard]] friend FpPoly operator%(const FpPoly& a, const FpPoly& b);

    [[nodiscard]] static FpPoly gcd(const FpPoly& a, const FpPoly& b);
    static void ext_gcd(const FpPoly& a, const FpPoly& b, FpPoly& s, FpPoly& t);

    [[nodiscard]] FpPoly pow_mod(const BigInt& e, const FpPoly& m) const;
    [[nodiscard]] u64 eval(u64 x0) const;
    [[nodiscard]] FpPoly derivative() const;

    [[nodiscard]] friend bool operator==(const FpPoly& a, const FpPoly& b);
    [[nodiscard]] friend bool operator!=(const FpPoly& a, const FpPoly& b);

    [[nodiscard]] static Array<FpPoly> factor(const FpPoly& f);
    [[nodiscard]] bool is_irreducible() const;

    [[nodiscard]] usize size() const noexcept { return m_c.size(); }
    [[nodiscard]] ArrayRef<u64> coeffs() const noexcept { return m_c; }

private:
    static void check_same_field(const FpPoly& a, const FpPoly& b);
    void trim();
    static u64 inv_mod_p(u64 a, u64 p);

    u64 m_p = 0;
    Array<u64> m_c;
};

} // namespace keel::cas
