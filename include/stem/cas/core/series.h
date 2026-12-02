#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "stem/cas/core/expr.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

[[nodiscard]] Result<Expr> taylor(
    Ctx& c,
    Expr f,
    Expr var,
    Expr x0,
    i32 order,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> laurent(
    Ctx& c,
    Expr f,
    Expr var,
    Expr x0,
    i32 order,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> residue(
    Ctx& c,
    Expr f,
    Expr var,
    Expr z0,
    Budget* budget = nullptr
);

struct LimitResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr value{};
    i32 pole_order = 0;
    String reason{};

    LimitResult() noexcept = default;
    explicit LimitResult(Allocator* alloc) noexcept : reason(alloc) {}
    LimitResult(const LimitResult& o)
        : status(o.status), value(o.value), pole_order(o.pole_order), reason(o.reason.clone()) {}
    LimitResult& operator=(const LimitResult& o) {
        if (this != &o) {
            status = o.status;
            value = o.value;
            pole_order = o.pole_order;
            reason = o.reason.clone();
        }
        return *this;
    }
    LimitResult(LimitResult&&) noexcept = default;
    LimitResult& operator=(LimitResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return value;
    }
};

[[nodiscard]] LimitResult limit(
    Ctx& c,
    Expr f,
    Expr var,
    Expr x0,
    Budget* budget = nullptr
);

[[nodiscard]] LimitResult limit_one_sided(
    Ctx& c,
    Expr f,
    Expr var,
    Expr x0,
    i32 dir,
    Budget* budget = nullptr
);

[[nodiscard]] LimitResult limit_at_infinity(
    Ctx& c,
    Expr f,
    Expr var,
    i32 dir = +1,
    Budget* budget = nullptr
);

struct SymSumResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr value{};
    Expr antidiff{};
    String reason{};

    SymSumResult() noexcept = default;
    explicit SymSumResult(Allocator* alloc) noexcept : reason(alloc) {}
    SymSumResult(const SymSumResult& o)
        : status(o.status), value(o.value), antidiff(o.antidiff), reason(o.reason.clone()) {}
    SymSumResult& operator=(const SymSumResult& o) {
        if (this != &o) {
            status = o.status;
            value = o.value;
            antidiff = o.antidiff;
            reason = o.reason.clone();
        }
        return *this;
    }
    SymSumResult(SymSumResult&&) noexcept = default;
    SymSumResult& operator=(SymSumResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return value;
    }
};

[[nodiscard]] SymSumResult symsum(
    Ctx& c,
    Expr f,
    Expr var,
    Expr a,
    Expr b,
    Budget* budget = nullptr
);

struct PadeResult {
    CasStatus status = CasStatus::Unevaluated;
    Expr value{};
    Expr numerator{};
    Expr denominator{};
    String reason{};

    PadeResult() noexcept = default;
    explicit PadeResult(Allocator* alloc) noexcept : reason(alloc) {}
    PadeResult(const PadeResult& o)
        : status(o.status)
        , value(o.value)
        , numerator(o.numerator)
        , denominator(o.denominator)
        , reason(o.reason.clone()) {}
    PadeResult& operator=(const PadeResult& o) {
        if (this != &o) {
            status = o.status;
            value = o.value;
            numerator = o.numerator;
            denominator = o.denominator;
            reason = o.reason.clone();
        }
        return *this;
    }
    PadeResult(PadeResult&&) noexcept = default;
    PadeResult& operator=(PadeResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return value;
    }
};

[[nodiscard]] PadeResult pade(
    Ctx& c,
    Expr f,
    Expr var,
    Expr x0,
    i32 m,
    i32 n,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> mtaylor(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> x0s,
    i32 order,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> finite_diff(
    Ctx& c,
    Expr f,
    Expr var,
    i32 order = 1,
    Expr step = Expr{}
);

struct EulerMaclaurinResult {
    Expr integral_term{};
    Expr endpoint_term{};
    Expr bernoulli_terms{};
    Expr approximation{};
    bool exact_for_poly = false;
};

[[nodiscard]] Result<EulerMaclaurinResult> euler_maclaurin(
    Ctx& c,
    Expr f,
    Expr var,
    Expr a,
    Expr b,
    i32 order = 4,
    Budget* budget = nullptr
);

} // namespace stem::cas
