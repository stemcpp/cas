#pragma once

#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/string.h"

namespace keel::cas {

struct PdeResult {
    enum class Status : u8 {
        Unevaluated = 0,
        Proved,
    };

    Status status = Status::Unevaluated;
    Expr u{};
    Expr char_invariant{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::Proved; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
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
