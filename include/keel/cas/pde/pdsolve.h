#pragma once

#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/result.h"
#include "keel/string.h"

namespace keel::cas {

struct PdeResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr u{};
    Expr char_invariant{};
    String reason{};

    PdeResult() noexcept = default;
    explicit PdeResult(Allocator* alloc) noexcept : reason(alloc) {}
    PdeResult(const PdeResult& o)
        : status(o.status)
        , u(o.u)
        , char_invariant(o.char_invariant)
        , reason(o.reason.clone()) {}
    PdeResult& operator=(const PdeResult& o) {
        if (this != &o) {
            status = o.status;
            u = o.u;
            char_invariant = o.char_invariant;
            reason = o.reason.clone();
        }
        return *this;
    }
    PdeResult(PdeResult&&) noexcept = default;
    PdeResult& operator=(PdeResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return u;
    }
};

enum class PdeBoundaryKind : u8 {
    Dirichlet = 0,
    Neumann,
};

[[nodiscard]] PdeResult pdsolve1_quasilinear(
    Ctx& c,
    Expr a,
    Expr b,
    Expr rhs,
    Expr x,
    Expr y,
    Expr u,
    Budget* budget = nullptr
);

[[nodiscard]] PdeResult pdsolve1_cauchy(
    Ctx& c,
    Expr a,
    Expr b,
    Expr rhs,
    Expr x,
    Expr y,
    Expr u,
    Expr s,
    Expr x0_s,
    Expr y0_s,
    Expr u0_s,
    Budget* budget = nullptr
);

[[nodiscard]] PdeResult pdsolve_wave_dalembert(
    Ctx& c,
    Expr c_wave,
    Expr x,
    Expr t,
    Expr phi = Expr{},
    Expr psi = Expr{},
    Expr forcing = Expr{},
    Budget* budget = nullptr
);

[[nodiscard]] PdeResult pdsolve_heat_1d(
    Ctx& c,
    Expr alpha,
    Expr length,
    Expr init_u,
    Expr x,
    Expr t,
    PdeBoundaryKind bc = PdeBoundaryKind::Dirichlet,
    i32 max_modes = 5,
    Budget* budget = nullptr
);

[[nodiscard]] PdeResult pdsolve_wave_1d(
    Ctx& c,
    Expr c_wave,
    Expr length,
    Expr init_u,
    Expr init_ut,
    Expr x,
    Expr t,
    PdeBoundaryKind bc = PdeBoundaryKind::Dirichlet,
    i32 max_modes = 5,
    Budget* budget = nullptr
);

[[nodiscard]] PdeResult pdsolve_laplace_2d_rect(
    Ctx& c,
    Expr a,
    Expr b,
    Expr top_profile,
    Expr x,
    Expr y,
    i32 max_modes = 5,
    Budget* budget = nullptr
);

} // namespace keel::cas
