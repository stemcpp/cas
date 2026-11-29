#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/cas/linalg/symmatrix.h"
#include "keel/string.h"

namespace keel::cas {

struct OdeResult {
    enum class Status : u8 {
        Unevaluated = 0,
        Proved,
    };

    Status status = Status::Unevaluated;
    Expr y{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::Proved; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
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
    enum class Status : u8 { Unevaluated = 0, Proved };

    Status status = Status::Unevaluated;
    Expr general{};
    Expr singular{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::Proved; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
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
    enum class Status : u8 {
        Unevaluated = 0,
        Proved,
    };

    Status status = Status::Unevaluated;
    Array<Expr> y{};
    SymMatrix fundamental{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::Proved; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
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

} // namespace keel::cas
