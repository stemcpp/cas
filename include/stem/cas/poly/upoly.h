#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

struct UPolyDivMod;

// Dense ascending univariate polynomial over Q (exact arithmetic).
class UPoly {
public:
    UPoly() noexcept = default;
    explicit UPoly(Allocator* alloc) noexcept : m_c(alloc) {}
    UPoly(const UPoly& o) : m_c(o.m_c.clone()) {}
    UPoly& operator=(const UPoly& o) {
        if (this != &o) {
            m_c = o.m_c.clone();
        }
        return *this;
    }
    UPoly(UPoly&&) noexcept = default;
    UPoly& operator=(UPoly&&) noexcept = default;

    explicit UPoly(Rational c, Allocator* alloc = nullptr);
    explicit UPoly(ArrayRef<Rational> coeffs, Allocator* alloc = nullptr);

    template <typename Arr>
        requires(IsSame<RemoveCvRef<Arr>, Array<Rational>> && !IsReference<Arr>)
    explicit UPoly(Arr&& coeffs) : m_c(keel::move(coeffs)) {
        trim();
    }

    [[nodiscard]] static UPoly monomial(Rational c, u64 exp, Allocator* alloc = nullptr);

    [[nodiscard]] i32 deg() const noexcept { return as<i32>(m_c.size()) - 1; }
    [[nodiscard]] bool is_zero() const noexcept { return m_c.empty(); }
    [[nodiscard]] bool is_const() const noexcept { return m_c.size() <= 1; }
    [[nodiscard]] Rational coeff(usize i) const {
        return i < m_c.size() ? m_c[i] : Rational(i64{0});
    }
    [[nodiscard]] const Rational& lc() const KEEL_LIFETIMEBOUND;
    [[nodiscard]] ArrayRef<Rational> coeffs() const noexcept KEEL_LIFETIMEBOUND { return m_c; }

    [[nodiscard]] Rational eval(const Rational& x) const;

    friend UPoly operator+(const UPoly& a, const UPoly& b);
    friend UPoly operator-(const UPoly& a, const UPoly& b);
    friend UPoly operator*(const UPoly& a, const UPoly& b);
    friend UPoly operator*(const UPoly& a, const Rational& k);
    friend UPoly operator*(const Rational& k, const UPoly& a);
    [[nodiscard]] UPoly operator-() const;

    [[nodiscard]] UPoly clone(Allocator* alloc = nullptr) const {
        return UPoly(m_c.as_ref(), alloc);
    }

    [[nodiscard]] static Result<UPolyDivMod> div_mod(const UPoly& a, const UPoly& b);

    friend UPoly operator%(const UPoly& a, const UPoly& b);

    [[nodiscard]] static Result<UPoly> inv_mod(const UPoly& u, const UPoly& m);

    [[nodiscard]] UPoly derivative() const;
    [[nodiscard]] UPoly pow_u64(u64 n) const;

    [[nodiscard]] static UPoly gcd(const UPoly& a, const UPoly& b);

    void make_monic();
    [[nodiscard]] UPoly squarefree_part() const;
    [[nodiscard]] Array<UPoly> squarefree_decomposition() const;
    [[nodiscard]] static Rational resultant(const UPoly& a, const UPoly& b);

    friend bool operator==(const UPoly& a, const UPoly& b);
    friend bool operator!=(const UPoly& a, const UPoly& b);

    [[nodiscard]] String to_string(StringRef var = "x", Allocator* alloc = nullptr) const;

private:
    void trim();

    Array<Rational> m_c;
};

[[nodiscard]] UPoly operator+(const UPoly& a, const UPoly& b);
[[nodiscard]] UPoly operator-(const UPoly& a, const UPoly& b);
[[nodiscard]] UPoly operator*(const UPoly& a, const UPoly& b);
[[nodiscard]] UPoly operator*(const UPoly& a, const Rational& k);
[[nodiscard]] UPoly operator*(const Rational& k, const UPoly& a);
[[nodiscard]] UPoly operator%(const UPoly& a, const UPoly& b);
[[nodiscard]] bool operator==(const UPoly& a, const UPoly& b);
[[nodiscard]] bool operator!=(const UPoly& a, const UPoly& b);

struct UPolyDivMod {
    UPoly q{};
    UPoly r{};
};

} // namespace stem::cas
