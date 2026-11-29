#pragma once

#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/string.h"

namespace keel::cas {

struct FourierResult {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    Expr expr{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] FourierResult fourier(Ctx& c, Expr f, Expr t, Expr w, Budget* budget = nullptr);
[[nodiscard]] FourierResult ifourier(Ctx& c, Expr f, Expr w, Expr t, Budget* budget = nullptr);

} // namespace keel::cas
