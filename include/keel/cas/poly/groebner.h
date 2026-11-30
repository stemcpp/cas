#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace keel::cas {

enum class MonomialOrder : u8 {
    Lex = 0,
    GrevLex,
};

struct GroebnerResult {
    CasStatus status = CasStatus::Unevaluated;
    Array<Expr> basis{};
    String reason{};

    GroebnerResult() noexcept = default;
    explicit GroebnerResult(Allocator* alloc) noexcept : basis(alloc), reason(alloc) {}
    GroebnerResult(const GroebnerResult& o)
        : status(o.status), basis(o.basis.clone()), reason(o.reason.clone()) {}
    GroebnerResult& operator=(const GroebnerResult& o) {
        if (this != &o) {
            status = o.status;
            basis = o.basis.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    GroebnerResult(GroebnerResult&&) noexcept = default;
    GroebnerResult& operator=(GroebnerResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] GroebnerResult groebner_basis(
    Ctx& c,
    ArrayRef<Expr> polys,
    ArrayRef<Expr> vars,
    MonomialOrder order = MonomialOrder::Lex,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> poly_reduce_multi(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> g,
    ArrayRef<Expr> vars,
    MonomialOrder order = MonomialOrder::Lex,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> div_exact_multi(
    Ctx& c,
    Expr f,
    Expr g,
    ArrayRef<Expr> vars = {},
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> gcd_multi(
    Ctx& c,
    Expr f,
    Expr g,
    ArrayRef<Expr> vars = {},
    Budget* budget = nullptr
);

struct FactorMultiItem {
    Expr factor{};
    i32 multiplicity = 1;
};

struct FactorMultiResult {
    CasStatus status = CasStatus::Unevaluated;
    Rational content{i64{1}};
    Array<FactorMultiItem> factors{};
    Expr expr{};
    String reason{};

    FactorMultiResult() noexcept = default;
    explicit FactorMultiResult(Allocator* alloc) noexcept : factors(alloc), reason(alloc) {}
    FactorMultiResult(const FactorMultiResult& o)
        : status(o.status)
        , content(o.content)
        , factors(o.factors.clone())
        , expr(o.expr)
        , reason(o.reason.clone()) {}
    FactorMultiResult& operator=(const FactorMultiResult& o) {
        if (this != &o) {
            status = o.status;
            content = o.content;
            factors = o.factors.clone();
            expr = o.expr;
            reason = o.reason.clone();
        }
        return *this;
    }
    FactorMultiResult(FactorMultiResult&&) noexcept = default;
    FactorMultiResult& operator=(FactorMultiResult&&) noexcept = default;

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

[[nodiscard]] FactorMultiResult factor_multi(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars = {},
    Budget* budget = nullptr
);

} // namespace keel::cas
