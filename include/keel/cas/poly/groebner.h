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
    enum class Status : u8 {
        Unevaluated = 0,
        ProvedSymbolic,
    };

    Status status = Status::Unevaluated;
    Array<Expr> basis{};
    String reason{};

    GroebnerResult() noexcept = default;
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

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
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
    enum class Status : u8 {
        Unevaluated = 0,
        ProvedSymbolic,
    };

    Status status = Status::Unevaluated;
    Rational content{i64{1}};
    Array<FactorMultiItem> factors{};
    Expr expr{};
    String reason{};

    FactorMultiResult() noexcept = default;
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

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] FactorMultiResult factor_multi(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars = {},
    Budget* budget = nullptr
);

} // namespace keel::cas
