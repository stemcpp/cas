#pragma once

#include "keel/array.h"
#include "keel/cas/poly/sturm.h"
#include "keel/core.h"

namespace keel::cas {

class Algebraic {
public:
    Algebraic();
    explicit Algebraic(Rational r);
    Algebraic(UPoly p, RootInterval iv);

    [[nodiscard]] static Array<Algebraic> real_roots(const UPoly& p);

    [[nodiscard]] bool is_rational() const noexcept { return m_poly.deg() <= 1; }
    [[nodiscard]] Rational rational_value() const;
    [[nodiscard]] const UPoly& poly() const noexcept KEEL_LIFETIMEBOUND { return m_poly; }
    [[nodiscard]] const RootInterval& interval() const noexcept KEEL_LIFETIMEBOUND { return m_iv; }

    [[nodiscard]] i32 sign() const;
    [[nodiscard]] bool is_zero() const { return sign() == 0; }

    [[nodiscard]] static i32 compare(const Algebraic& a, const Algebraic& b);

    void refine_to(const Rational& width);
    [[nodiscard]] f64 approx() const;

private:
    static bool contains_root(const UPoly& g, ArrayRef<UPoly> sturm_g, const Algebraic& a);
    i32 position_compare(const Algebraic& other) const;
    void refine_step();

    UPoly m_poly{};
    RootInterval m_iv{};
};

} // namespace keel::cas
