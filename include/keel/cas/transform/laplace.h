#pragma once

#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/string.h"

namespace keel::cas {

struct LaplaceResult {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    Expr expr{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] LaplaceResult laplace(Ctx& c, Expr f, Expr t, Expr s, Budget* budget = nullptr);
[[nodiscard]] LaplaceResult ilaplace(Ctx& c, Expr f, Expr s, Expr t, Budget* budget = nullptr);

} // namespace keel::cas
