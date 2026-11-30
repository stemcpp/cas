#pragma once

#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/result.h"
#include "keel/string.h"

namespace keel::cas {

struct FourierResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr expr{};
    String reason{};

    FourierResult() noexcept = default;
    explicit FourierResult(Allocator* alloc) noexcept : reason(alloc) {}
    FourierResult(const FourierResult& o)
        : status(o.status), expr(o.expr), reason(o.reason.clone()) {}
    FourierResult& operator=(const FourierResult& o) {
        if (this != &o) {
            status = o.status;
            expr = o.expr;
            reason = o.reason.clone();
        }
        return *this;
    }
    FourierResult(FourierResult&&) noexcept = default;
    FourierResult& operator=(FourierResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return expr;
    }
};

[[nodiscard]] FourierResult fourier(Ctx& c, Expr f, Expr t, Expr w, Budget* budget = nullptr);
[[nodiscard]] FourierResult ifourier(Ctx& c, Expr f, Expr w, Expr t, Budget* budget = nullptr);

} // namespace keel::cas
