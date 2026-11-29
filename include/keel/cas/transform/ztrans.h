#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/string.h"

namespace keel::cas {

struct ZTransResult {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    Expr expr{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] ZTransResult ztrans(Ctx& c, Expr f, Expr n, Expr z, Budget* budget = nullptr);
[[nodiscard]] ZTransResult iztrans(Ctx& c, Expr f, Expr z, Expr n, Budget* budget = nullptr);

struct RsolveResult {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    Expr y{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] RsolveResult rsolve(
    Ctx& c,
    ArrayRef<Expr> coeffs,
    Expr rhs,
    Expr n,
    Budget* budget = nullptr
);

[[nodiscard]] RsolveResult rsolve_ivp(
    Ctx& c,
    ArrayRef<Expr> coeffs,
    Expr rhs,
    Expr n,
    ArrayRef<Expr> init_vals,
    Budget* budget = nullptr
);

} // namespace keel::cas
