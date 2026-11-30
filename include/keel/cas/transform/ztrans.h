#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/result.h"
#include "keel/string.h"

namespace keel::cas {

struct ZTransResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr expr{};
    String reason{};

    ZTransResult() noexcept = default;
    explicit ZTransResult(Allocator* alloc) noexcept : reason(alloc) {}
    ZTransResult(const ZTransResult& o)
        : status(o.status), expr(o.expr), reason(o.reason.clone()) {}
    ZTransResult& operator=(const ZTransResult& o) {
        if (this != &o) {
            status = o.status;
            expr = o.expr;
            reason = o.reason.clone();
        }
        return *this;
    }
    ZTransResult(ZTransResult&&) noexcept = default;
    ZTransResult& operator=(ZTransResult&&) noexcept = default;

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

[[nodiscard]] ZTransResult ztrans(Ctx& c, Expr f, Expr n, Expr z, Budget* budget = nullptr);
[[nodiscard]] ZTransResult iztrans(Ctx& c, Expr f, Expr z, Expr n, Budget* budget = nullptr);

struct RsolveResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr y{};
    String reason{};

    RsolveResult() noexcept = default;
    explicit RsolveResult(Allocator* alloc) noexcept : reason(alloc) {}
    RsolveResult(const RsolveResult& o)
        : status(o.status), y(o.y), reason(o.reason.clone()) {}
    RsolveResult& operator=(const RsolveResult& o) {
        if (this != &o) {
            status = o.status;
            y = o.y;
            reason = o.reason.clone();
        }
        return *this;
    }
    RsolveResult(RsolveResult&&) noexcept = default;
    RsolveResult& operator=(RsolveResult&&) noexcept = default;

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

// Solves sum_{k=0}^{N} coeffs[k] * y(n + k) = rhs(n) (ascending order in shift k,
// matching UPoly / dsolve_n_linear conventions).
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
