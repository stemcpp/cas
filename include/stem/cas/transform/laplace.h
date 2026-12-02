#pragma once

#include "stem/cas/core/budget.h"
#include "stem/cas/core/expr.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

struct LaplaceResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr expr{};
    String reason{};

    LaplaceResult() noexcept = default;
    explicit LaplaceResult(Allocator* alloc) noexcept : reason(alloc) {}
    LaplaceResult(const LaplaceResult& o)
        : status(o.status), expr(o.expr), reason(o.reason.clone()) {}
    LaplaceResult& operator=(const LaplaceResult& o) {
        if (this != &o) {
            status = o.status;
            expr = o.expr;
            reason = o.reason.clone();
        }
        return *this;
    }
    LaplaceResult(LaplaceResult&&) noexcept = default;
    LaplaceResult& operator=(LaplaceResult&&) noexcept = default;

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

[[nodiscard]] LaplaceResult laplace(Ctx& c, Expr f, Expr t, Expr s, Budget* budget = nullptr);
[[nodiscard]] LaplaceResult ilaplace(Ctx& c, Expr f, Expr s, Expr t, Budget* budget = nullptr);

} // namespace stem::cas
