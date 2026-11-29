#pragma once

#include "keel/cas.h"

namespace keel::cas::detail {

[[nodiscard]] inline bool fits_i64_into(const BigInt& x, i64& out) noexcept {
    const auto r = x.to_i64();
    if (r.is_err()) return false;
    out = r.value();
    return true;
}

[[nodiscard]] inline bool fits_i64_into(const Rational& x, i64& out) noexcept {
    const auto r = x.to_i64();
    if (r.is_err()) return false;
    out = r.value();
    return true;
}

[[nodiscard]] inline bool fits_u64_into(const BigInt& x, u64& out) noexcept {
    const auto r = x.to_u64();
    if (r.is_err()) return false;
    out = r.value();
    return true;
}

[[nodiscard]] inline bool sqrt_exact_into(const BigInt& x, BigInt& out) {
    auto r = x.sqrt_exact();
    if (r.is_err()) return false;
    out = keel::move(r.value());
    return true;
}

[[nodiscard]] inline bool try_parse_bigint(BigInt& out, StringRef s) {
    auto r = BigInt::parse(s);
    if (r.is_err()) return false;
    out = keel::move(r.value());
    return true;
}

[[nodiscard]] inline bool try_parse_rational(Rational& out, StringRef s) {
    auto r = Rational::parse(s);
    if (r.is_err()) return false;
    out = keel::move(r.value());
    return true;
}

[[nodiscard]] inline bool eval_exact_into(
    Ctx& c,
    Expr e,
    ArrayRef<Pair<StringRef, Rational>> vals,
    Rational& out
) {
    auto r = c.eval_exact(e, vals);
    if (r.is_err()) return false;
    out = keel::move(r.value());
    return true;
}

[[nodiscard]] inline bool eval_f64_into(
    const Ctx& c,
    Expr e,
    ArrayRef<Pair<StringRef, f64>> vals,
    f64& out
) {
    auto r = c.eval_f64(e, vals);
    if (r.is_err()) return false;
    out = r.value();
    return true;
}

[[nodiscard]] inline bool to_rational_into(Ctx& c, Expr e, Expr var, UPoly& num, UPoly& den) {
    auto r = to_rational(c, e, var);
    if (r.is_err()) return false;
    num = keel::move(r.value().num);
    den = keel::move(r.value().den);
    return true;
}

[[nodiscard]] inline bool factor_expr_into(Ctx& c, Expr e, Expr var, Expr& out) {
    auto r = factor_expr(c, e, var);
    if (r.is_err()) return false;
    out = r.value();
    return true;
}

[[nodiscard]] inline Expr expr_or_null(const Result<Expr>& r) noexcept {
    return r.is_ok() ? r.value() : Expr{};
}

[[nodiscard]] inline SymMatrix mat_or_empty(Result<SymMatrix>&& r) noexcept {
    return r.is_ok() ? keel::move(r.value()) : SymMatrix{};
}

[[nodiscard]] inline Array<PrimeFactor> factorize_or_empty(const BigInt& n) {
    auto r = BigInt::factorize(n);
    return r.is_ok() ? keel::move(r.value()) : Array<PrimeFactor>{};
}

[[nodiscard]] inline EulerMaclaurinResult euler_maclaurin_or_default(
    Result<EulerMaclaurinResult>&& r
) noexcept {
    return r.is_ok() ? keel::move(r.value()) : EulerMaclaurinResult{};
}

[[nodiscard]] inline SymMatrix rref_into(
    Ctx& c,
    const SymMatrix& A,
    Array<usize>* pivs = nullptr,
    Budget* budget = nullptr
) {
    auto r = rref(c, A, budget);
    if (r.is_err()) {
        if (pivs) pivs->clear();
        return SymMatrix{};
    }
    if (pivs) *pivs = keel::move(r.value().pivot_cols);
    return keel::move(r.value().matrix);
}

[[nodiscard]] inline i32 match_first_into(
    const rubi::RuleTables& t,
    Ctx& c,
    Expr e,
    Array<rubi::Binding>& out
) {
    auto r = rubi::match_first(t, c, e);
    if (r.is_err()) {
        out.clear();
        return -1;
    }
    out = keel::move(r.value().bindings);
    return r.value().rule_id;
}

} // namespace keel::cas::detail
