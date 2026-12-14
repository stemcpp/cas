#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "stem/cas/core/expr.h"
#include "keel/string.h"

namespace stem::cas {

[[nodiscard]] Expr simplify(Ctx& c, Expr e, Budget* budget = nullptr);

struct NumDenResult {
    Expr num{};
    Expr den{};
};

[[nodiscard]] NumDenResult numden(Ctx& c, Expr e, Budget* budget = nullptr);

struct PolyCoeffsResult {
    Array<Expr> coefficients{};
    Array<Expr> terms{};
    Array<Expr> dense{};

    PolyCoeffsResult() noexcept = default;
    explicit PolyCoeffsResult(Allocator* alloc) noexcept
        : coefficients(alloc), terms(alloc), dense(alloc) {}
    PolyCoeffsResult(const PolyCoeffsResult& o)
        : coefficients(o.coefficients.clone())
        , terms(o.terms.clone())
        , dense(o.dense.clone()) {}
    PolyCoeffsResult& operator=(const PolyCoeffsResult& o) {
        if (this != &o) {
            coefficients = o.coefficients.clone();
            terms = o.terms.clone();
            dense = o.dense.clone();
        }
        return *this;
    }
    PolyCoeffsResult(PolyCoeffsResult&&) noexcept = default;
    PolyCoeffsResult& operator=(PolyCoeffsResult&&) noexcept = default;
};

[[nodiscard]] PolyCoeffsResult coeffs(Ctx& c, Expr e, Expr var);
[[nodiscard]] Expr collect(Ctx& c, Expr e, Expr var);
[[nodiscard]] Expr partfrac(Ctx& c, Expr e, Expr var, Budget* budget = nullptr);
[[nodiscard]] Expr partfrac(Ctx& c, Expr e, Expr var, i32 factor_mode, Budget* budget = nullptr);

[[nodiscard]] String to_latex(const Ctx& c, Expr e, Allocator* alloc = nullptr);
[[nodiscard]] String to_c_code(const Ctx& c, Expr e, Allocator* alloc = nullptr);

} // namespace stem::cas
