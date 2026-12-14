#pragma once

#include "keel/array.h"
#include "keel/core.h"
#include "keel/ref.h"
#include "stem/cas/core/expr.h"
#include "stem/cas/linalg/symmatrix.h"
#include "stem/cas/toolbox/common.h"

namespace stem::cas::toolbox {

[[nodiscard]] bool abstract_diff_step(Ctx& c, Expr e, Expr var, Expr& out);
[[nodiscard]] bool apply_diff_ops(
    Ctx& c,
    Expr start,
    keel::ArrayRef<Expr> vars,
    keel::ArrayRef<keel::i32> orders,
    Expr& out
);

[[nodiscard]] bool exp_product_integrate(Ctx& c, Expr expr, Expr v, Expr& out);
[[nodiscard]] bool exp_product_integrate_def(
    Ctx& c,
    Expr expr,
    Expr v,
    Expr a,
    Expr b,
    Expr& out
);

[[nodiscard]] Expr subs_multi_rec(
    Ctx& c,
    Expr e,
    keel::ArrayRef<Expr> from_list,
    keel::ArrayRef<Expr> to_list
);
[[nodiscard]] Expr poly_from_coeffs(Ctx& c, keel::ArrayRef<Expr> cf, Expr var);
[[nodiscard]] bool sym2poly_doubles(
    Ctx& c,
    Expr p,
    Expr var,
    keel::Array<keel::f64>& out_desc,
    ToolboxStatus& err
);
enum class FactorMode : keel::u8 {
    Rational = 0,
    Real = 1,
    Complex = 2,
    Full = 3,
};

void factor_unpack(
    Ctx& c,
    Expr f,
    keel::ArrayRef<Expr> vars,
    FactorMode mode,
    keel::Array<Expr>& factors_out,
    keel::Array<keel::f64>* mults_out
);
void factor_unpack(
    Ctx& c,
    Expr f,
    keel::ArrayRef<Expr> vars,
    keel::Array<Expr>& factors_out,
    keel::Array<keel::f64>* mults_out
);
void numden_matrix(Ctx& c, const SymMatrix& m, SymMatrix& num_out, SymMatrix& den_out);

void filter_real_roots(const Ctx& c, keel::ArrayRef<Expr> roots, keel::Array<Expr>& out);
void filter_real_tuples(
    const Ctx& c,
    keel::ArrayRef<keel::Array<Expr>> tuples,
    keel::Array<keel::Array<Expr>>& out
);
void extract_tuple_column(
    keel::ArrayRef<keel::Array<Expr>> tuples,
    keel::usize col_idx,
    keel::Array<Expr>& col_out
);

[[nodiscard]] bool symmatrix_pow_int(
    Ctx& c,
    const SymMatrix& a,
    keel::i32 exp_val,
    SymMatrix& out,
    ToolboxStatus& err
);
void eig_pairs_to_matrices(
    Ctx& c,
    keel::usize n,
    keel::ArrayRef<EigenPair> pairs,
    SymMatrix& v_out,
    SymMatrix& d_out
);
void nullspace_to_matrix(
    Ctx& c,
    keel::usize cols,
    keel::ArrayRef<SymMatrix> basis,
    SymMatrix& z_out
);
void rref_pivots_to_f64(keel::ArrayRef<keel::usize> pivots, keel::MutArrayRef<keel::f64> out);
void reverse_exprs(keel::ArrayRef<Expr> in, keel::Array<Expr>& out);
void strip_eq_list(Ctx& c, keel::ArrayRef<Expr> in, keel::Array<Expr>& out);

[[nodiscard]] bool is_sym_relational_expr(const Ctx& c, Expr e) noexcept;
[[nodiscard]] bool is_sym_relational_all(const Ctx& c, keel::ArrayRef<Expr> exprs) noexcept;

} // namespace stem::cas::toolbox
