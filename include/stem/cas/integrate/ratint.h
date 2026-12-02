#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "stem/cas/core/expr.h"
#include "stem/cas/poly/upoly.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

struct RationalIntegral {
    CasStatus status = CasStatus::Unevaluated;
    Expr antideriv{};
    String reason{};

    RationalIntegral() noexcept = default;
    explicit RationalIntegral(Allocator* alloc) noexcept : reason(alloc) {}
    RationalIntegral(const RationalIntegral& o)
        : status(o.status), antideriv(o.antideriv), reason(o.reason.clone()) {}
    RationalIntegral& operator=(const RationalIntegral& o) {
        if (this != &o) {
            status = o.status;
            antideriv = o.antideriv;
            reason = o.reason.clone();
        }
        return *this;
    }
    RationalIntegral(RationalIntegral&&) noexcept = default;
    RationalIntegral& operator=(RationalIntegral&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return antideriv;
    }
};

struct RationalPolyPair {
    UPoly num{};
    UPoly den{};
};

[[nodiscard]] Result<RationalPolyPair> to_rational(Ctx& c, Expr e, Expr var);
[[nodiscard]] Expr to_expr(Ctx& c, const UPoly& p, Expr var);

struct HermiteResult {
    UPoly rn{};
    UPoly rd{};
    UPoly gn{};
    UPoly s{};
};

[[nodiscard]] HermiteResult hermite_reduce(const UPoly& n, const UPoly& d);
[[nodiscard]] UPoly resultant_t(const UPoly& p, const UPoly& q, const UPoly& m);

[[nodiscard]] RationalIntegral integrate_rational(
    Ctx& c,
    Expr f,
    Expr var,
    Budget* budget = nullptr
);

[[nodiscard]] RationalIntegral integrate(
    Ctx& c,
    Expr f,
    Expr var,
    Budget* budget = nullptr
);

struct DefiniteIntegral {
    CasStatus status = CasStatus::Unevaluated;
    Expr value{};
    Expr antideriv{};
    String reason{};

    DefiniteIntegral() noexcept = default;
    explicit DefiniteIntegral(Allocator* alloc) noexcept : reason(alloc) {}
    DefiniteIntegral(const DefiniteIntegral& o)
        : status(o.status)
        , value(o.value)
        , antideriv(o.antideriv)
        , reason(o.reason.clone()) {}
    DefiniteIntegral& operator=(const DefiniteIntegral& o) {
        if (this != &o) {
            status = o.status;
            value = o.value;
            antideriv = o.antideriv;
            reason = o.reason.clone();
        }
        return *this;
    }
    DefiniteIntegral(DefiniteIntegral&&) noexcept = default;
    DefiniteIntegral& operator=(DefiniteIntegral&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return value;
    }
};

[[nodiscard]] DefiniteIntegral definite_integrate(
    Ctx& c,
    Expr f,
    Expr var,
    Expr a,
    Expr b,
    Budget* budget = nullptr
);

struct DefiniteBound {
    Expr var{};
    Expr a{};
    Expr b{};
};

[[nodiscard]] RationalIntegral integrate_multi(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars,
    Budget* budget = nullptr
);

[[nodiscard]] DefiniteIntegral definite_integrate_multi(
    Ctx& c,
    Expr f,
    ArrayRef<DefiniteBound> bounds,
    Budget* budget = nullptr
);

[[nodiscard]] DefiniteIntegral line_integral_scalar(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> curve,
    Expr t,
    Expr a,
    Expr b,
    Budget* budget = nullptr
);

[[nodiscard]] DefiniteIntegral line_integral_vector(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> curve,
    Expr t,
    Expr a,
    Expr b,
    Budget* budget = nullptr
);

[[nodiscard]] inline DefiniteIntegral line_integral(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> curve,
    Expr t,
    Expr a,
    Expr b,
    Budget* budget = nullptr
) {
    return line_integral_scalar(c, f, vars, curve, t, a, b, budget);
}

[[nodiscard]] inline DefiniteIntegral line_integral(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> curve,
    Expr t,
    Expr a,
    Expr b,
    Budget* budget = nullptr
) {
    return line_integral_vector(c, field, vars, curve, t, a, b, budget);
}

[[nodiscard]] DefiniteIntegral surface_integral_scalar(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    Budget* budget = nullptr
);

[[nodiscard]] DefiniteIntegral surface_integral_vector(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    Budget* budget = nullptr
);

[[nodiscard]] inline DefiniteIntegral surface_integral(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    Budget* budget = nullptr
) {
    return surface_integral_scalar(c, f, vars, surface, u_bound, v_bound, budget);
}

[[nodiscard]] inline DefiniteIntegral surface_integral(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    Budget* budget = nullptr
) {
    return surface_integral_vector(c, field, vars, surface, u_bound, v_bound, budget);
}

struct ParametricCurveSegment {
    Array<Expr> curve{};
    Expr t{};
    Expr a{};
    Expr b{};

    ParametricCurveSegment() noexcept = default;
    explicit ParametricCurveSegment(Allocator* alloc) noexcept : curve(alloc) {}
    ParametricCurveSegment(ArrayRef<Expr> curve_in, Expr t_in, Expr a_in, Expr b_in, Allocator* alloc = nullptr)
        : curve(Array<Expr>::from(curve_in, alloc)), t(t_in), a(a_in), b(b_in) {}
    ParametricCurveSegment(const ParametricCurveSegment& o)
        : curve(o.curve.clone()), t(o.t), a(o.a), b(o.b) {}
    ParametricCurveSegment& operator=(const ParametricCurveSegment& o) {
        if (this != &o) {
            curve = o.curve.clone();
            t = o.t;
            a = o.a;
            b = o.b;
        }
        return *this;
    }
    ParametricCurveSegment(ParametricCurveSegment&&) noexcept = default;
    ParametricCurveSegment& operator=(ParametricCurveSegment&&) noexcept = default;
};

struct ParametricSurfacePatch {
    Array<Expr> surface{};
    DefiniteBound u_bound{};
    DefiniteBound v_bound{};

    ParametricSurfacePatch() noexcept = default;
    explicit ParametricSurfacePatch(Allocator* alloc) noexcept : surface(alloc) {}
    ParametricSurfacePatch(ArrayRef<Expr> surface_in, DefiniteBound u_in, DefiniteBound v_in, Allocator* alloc = nullptr)
        : surface(Array<Expr>::from(surface_in, alloc)), u_bound(u_in), v_bound(v_in) {}
    ParametricSurfacePatch(const ParametricSurfacePatch& o)
        : surface(o.surface.clone()), u_bound(o.u_bound), v_bound(o.v_bound) {}
    ParametricSurfacePatch& operator=(const ParametricSurfacePatch& o) {
        if (this != &o) {
            surface = o.surface.clone();
            u_bound = o.u_bound;
            v_bound = o.v_bound;
        }
        return *this;
    }
    ParametricSurfacePatch(ParametricSurfacePatch&&) noexcept = default;
    ParametricSurfacePatch& operator=(ParametricSurfacePatch&&) noexcept = default;
};

struct IntegralTheoremResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr lhs{};
    Expr rhs{};
    String reason{};

    IntegralTheoremResult() noexcept = default;
    explicit IntegralTheoremResult(Allocator* alloc) noexcept : reason(alloc) {}
    IntegralTheoremResult(const IntegralTheoremResult& o)
        : status(o.status), lhs(o.lhs), rhs(o.rhs), reason(o.reason.clone()) {}
    IntegralTheoremResult& operator=(const IntegralTheoremResult& o) {
        if (this != &o) {
            status = o.status;
            lhs = o.lhs;
            rhs = o.rhs;
            reason = o.reason.clone();
        }
        return *this;
    }
    IntegralTheoremResult(IntegralTheoremResult&&) noexcept = default;
    IntegralTheoremResult& operator=(IntegralTheoremResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] IntegralTheoremResult verify_green_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<ParametricCurveSegment> boundary_curves,
    ArrayRef<DefiniteBound> domain_bounds,
    Budget* budget = nullptr
);

[[nodiscard]] inline IntegralTheoremResult verify_green_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> boundary_curve,
    Expr t,
    Expr a,
    Expr b,
    ArrayRef<DefiniteBound> domain_bounds,
    Budget* budget = nullptr
) {
    ParametricCurveSegment seg{boundary_curve, t, a, b};
    return verify_green_theorem(
        c, field, vars, ArrayRef<ParametricCurveSegment>(&seg, 1), domain_bounds, budget
    );
}

[[nodiscard]] IntegralTheoremResult verify_stokes_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<ParametricCurveSegment> boundary_curves,
    ArrayRef<Expr> surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    Budget* budget = nullptr
);

[[nodiscard]] inline IntegralTheoremResult verify_stokes_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> boundary_curve,
    Expr t,
    Expr a,
    Expr b,
    ArrayRef<Expr> surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    Budget* budget = nullptr
) {
    ParametricCurveSegment seg{boundary_curve, t, a, b};
    return verify_stokes_theorem(
        c, field, vars, ArrayRef<ParametricCurveSegment>(&seg, 1), surface, u_bound, v_bound, budget
    );
}

[[nodiscard]] IntegralTheoremResult verify_gauss_divergence_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<ParametricSurfacePatch> boundary_patches,
    ArrayRef<DefiniteBound> volume_bounds,
    Budget* budget = nullptr
);

[[nodiscard]] IntegralTheoremResult verify_gauss_divergence_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<ParametricSurfacePatch> boundary_patches,
    ArrayRef<Expr> volume_map,
    ArrayRef<DefiniteBound> volume_bounds,
    Budget* budget = nullptr
);

[[nodiscard]] inline IntegralTheoremResult verify_gauss_divergence_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> closed_surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    ArrayRef<DefiniteBound> volume_bounds,
    Budget* budget = nullptr
) {
    ParametricSurfacePatch patch{closed_surface, u_bound, v_bound};
    return verify_gauss_divergence_theorem(
        c, field, vars, ArrayRef<ParametricSurfacePatch>(&patch, 1), volume_bounds, budget
    );
}

[[nodiscard]] inline IntegralTheoremResult verify_gauss_divergence_theorem(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> closed_surface,
    const DefiniteBound& u_bound,
    const DefiniteBound& v_bound,
    ArrayRef<Expr> volume_map,
    ArrayRef<DefiniteBound> volume_bounds,
    Budget* budget = nullptr
) {
    ParametricSurfacePatch patch{closed_surface, u_bound, v_bound};
    return verify_gauss_divergence_theorem(
        c, field, vars, ArrayRef<ParametricSurfacePatch>(&patch, 1), volume_map, volume_bounds, budget
    );
}

[[nodiscard]] Result<Expr> factor_expr(Ctx& c, Expr e, Expr var);

} // namespace stem::cas
