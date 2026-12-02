#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "stem/cas/core/expr.h"
#include "stem/cas/linalg/symmatrix.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

struct OdeResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr y{};
    String reason{};

    OdeResult() noexcept = default;
    explicit OdeResult(Allocator* alloc) noexcept : reason(alloc) {}
    OdeResult(const OdeResult& o)
        : status(o.status), y(o.y), reason(o.reason.clone()) {}
    OdeResult& operator=(const OdeResult& o) {
        if (this != &o) {
            status = o.status;
            y = o.y;
            reason = o.reason.clone();
        }
        return *this;
    }
    OdeResult(OdeResult&&) noexcept = default;
    OdeResult& operator=(OdeResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return y;
    }
};

[[nodiscard]] OdeResult dsolve1(Ctx& c, Expr rhs, Expr x, Expr y, Budget* budget = nullptr);

[[nodiscard]] OdeResult dsolve1_riccati(
    Ctx& c,
    Expr rhs,
    Expr x,
    Expr y,
    Expr y_part = Expr{},
    Budget* budget = nullptr
);

struct ClairautResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr general{};
    Expr singular{};
    String reason{};

    ClairautResult() noexcept = default;
    explicit ClairautResult(Allocator* alloc) noexcept : reason(alloc) {}
    ClairautResult(const ClairautResult& o)
        : status(o.status), general(o.general), singular(o.singular), reason(o.reason.clone()) {}
    ClairautResult& operator=(const ClairautResult& o) {
        if (this != &o) {
            status = o.status;
            general = o.general;
            singular = o.singular;
            reason = o.reason.clone();
        }
        return *this;
    }
    ClairautResult(ClairautResult&&) noexcept = default;
    ClairautResult& operator=(ClairautResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] ClairautResult dsolve1_clairaut(
    Ctx& c,
    Expr g_of_p,
    Expr x,
    Expr p,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve1_ivp(
    Ctx& c,
    Expr rhs,
    Expr x,
    Expr y,
    Expr x0,
    Expr y0,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_linear(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_linear_ivp(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Expr x0,
    Expr y0,
    Expr dy0,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_euler_cauchy(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_euler_cauchy_ivp(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Expr x0,
    Expr y0,
    Expr dy0,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_special(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_special_ivp(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Expr x0,
    Expr y0,
    Expr dy0,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve_series(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Expr x0,
    i32 order = 6,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve_series_ivp(
    Ctx& c,
    Expr a,
    Expr b,
    Expr d,
    Expr f,
    Expr x,
    Expr x0,
    Expr y0,
    Expr dy0,
    i32 order = 6,
    Budget* budget = nullptr
);

// Solves sum_{k=0}^{N} coeffs[k] * y^{(k)}(x) = f(x) (ascending order in derivative order k,
// matching UPoly / rsolve conventions).
[[nodiscard]] OdeResult dsolve_n_linear(
    Ctx& c,
    ArrayRef<Expr> coeffs,
    Expr f,
    Expr x,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve_n_linear_ivp(
    Ctx& c,
    ArrayRef<Expr> coeffs,
    Expr f,
    Expr x,
    Expr x0,
    ArrayRef<Expr> init_vals,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_nonlinear(
    Ctx& c,
    Expr rhs,
    Expr x,
    Expr y,
    Expr dy,
    Budget* budget = nullptr
);

[[nodiscard]] OdeResult dsolve2_nonlinear_ivp(
    Ctx& c,
    Expr rhs,
    Expr x,
    Expr y,
    Expr dy,
    Expr x0,
    Expr y0,
    Expr dy0,
    Budget* budget = nullptr
);

struct OdeSystemResult {
    CasStatus status = CasStatus::Unevaluated;
    Array<Expr> y{};
    SymMatrix fundamental{};
    String reason{};

    OdeSystemResult() noexcept = default;
    explicit OdeSystemResult(Allocator* alloc) noexcept
        : y(alloc), fundamental(alloc), reason(alloc) {}
    OdeSystemResult(const OdeSystemResult& o)
        : status(o.status)
        , y(o.y.clone())
        , fundamental(o.fundamental.clone())
        , reason(o.reason.clone()) {}
    OdeSystemResult& operator=(const OdeSystemResult& o) {
        if (this != &o) {
            status = o.status;
            y = o.y.clone();
            fundamental = o.fundamental.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    OdeSystemResult(OdeSystemResult&&) noexcept = default;
    OdeSystemResult& operator=(OdeSystemResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] OdeSystemResult dsolve_system1_linear(
    Ctx& c,
    const SymMatrix& a,
    Expr x,
    Budget* budget = nullptr
);

[[nodiscard]] OdeSystemResult dsolve_system1_linear(
    Ctx& c,
    const SymMatrix& a,
    ArrayRef<Expr> f,
    Expr x,
    Budget* budget = nullptr
);

[[nodiscard]] OdeSystemResult dsolve_system1_linear_ivp(
    Ctx& c,
    const SymMatrix& a,
    Expr x,
    Expr x0,
    ArrayRef<Expr> y0,
    Budget* budget = nullptr
);

[[nodiscard]] OdeSystemResult dsolve_system1_linear_ivp(
    Ctx& c,
    const SymMatrix& a,
    ArrayRef<Expr> f,
    Expr x,
    Expr x0,
    ArrayRef<Expr> y0,
    Budget* budget = nullptr
);

} // namespace stem::cas
