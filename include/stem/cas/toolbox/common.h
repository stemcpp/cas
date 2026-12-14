#pragma once

#include "keel/array.h"
#include "keel/complex.h"
#include "keel/core.h"
#include "keel/memory.h"
#include "keel/ref.h"
#include "keel/string.h"
#include "stem/cas/core/expr.h"
#include "stem/cas/linalg/symmatrix.h"

namespace stem::cas::toolbox {

struct ToolboxStatus {
    bool ok = true;
    keel::String tag;
    keel::String msg;
};

[[nodiscard]] keel::String trim_ascii(keel::StringRef s);
[[nodiscard]] keel::String to_lower_ascii(keel::StringRef s);
[[nodiscard]] bool is_valid_identifier(keel::StringRef s) noexcept;
[[nodiscard]] bool is_reserved_constant_symbol(keel::StringRef name) noexcept;
[[nodiscard]] keel::i32 symvar_distance(keel::StringRef a) noexcept;

void insert_sorted_unique(keel::Array<keel::String>& items, keel::StringRef s);
void collect_symbols_rec(const Ctx& c, Expr e, keel::Array<keel::String>& out);
[[nodiscard]] Expr pick_default_symvar(
    Ctx& c,
    keel::ArrayRef<keel::String> syms,
    keel::StringRef fallback = "x"
);
void sort_and_truncate_symvars(keel::Array<keel::String>& names, keel::usize max_count);

[[nodiscard]] bool eval_complex_expr_rec(const Ctx& c, Expr e, keel::c64& out) noexcept;
[[nodiscard]] bool double_to_rational(keel::f64 v, Rational& out, ToolboxStatus& err);
[[nodiscard]] bool double_to_sym_expr(Ctx& c, keel::f64 v, Expr& out, ToolboxStatus& err);
[[nodiscard]] bool double_to_sym_expr_mode(
    Ctx& c,
    keel::f64 v,
    char mode,
    keel::i32 digits,
    Expr& out,
    ToolboxStatus& err
);
[[nodiscard]] bool complex_to_sym_expr(Ctx& c, keel::c64 z, Expr& out, ToolboxStatus& err);
[[nodiscard]] bool doubles_to_sym_exprs(
    Ctx& c,
    keel::ArrayRef<keel::f64> src,
    keel::Array<Expr>& out,
    ToolboxStatus& err
);
[[nodiscard]] bool complexes_to_sym_exprs(
    Ctx& c,
    keel::ArrayRef<keel::c64> src,
    keel::Array<Expr>& out,
    ToolboxStatus& err
);

[[nodiscard]] bool parse_expr_flexible(
    Ctx& c,
    keel::StringRef raw,
    keel::StringRef fn_name,
    Expr& out,
    ToolboxStatus& err
);
[[nodiscard]] bool parse_sym_matrix_string(
    Ctx& c,
    keel::StringRef raw,
    keel::StringRef fn_name,
    SymMatrix& out,
    ToolboxStatus& err
);

[[nodiscard]] bool parse_assume_domain(
    keel::StringRef raw,
    AssumeDomain& dom_out,
    bool& is_clear_out
) noexcept;
void apply_assume_domain(Ctx& c, keel::ArrayRef<keel::String> names, AssumeDomain dom);
void assume_matrix_conditions(Ctx& c, const SymMatrix& m);

[[nodiscard]] SymMatrix create_prefix_symbol_matrix(
    Ctx& c,
    keel::StringRef base,
    keel::usize rows,
    keel::usize cols
);
[[nodiscard]] keel::String format_eval_source(const Ctx& c, const SymMatrix& m);
[[nodiscard]] bool eval_exprs_to_complex(
    const Ctx& c,
    keel::ArrayRef<Expr> exprs,
    keel::Array<keel::c64>& out_vals,
    bool& any_complex,
    ToolboxStatus& err
);
[[nodiscard]] Expr vpa_eval_expr(Ctx& c, Expr e, keel::i32 digits = 32);
[[nodiscard]] keel::String format_latex_matrix(const Ctx& c, const SymMatrix& m);
[[nodiscard]] keel::String format_ccode_matrix(const Ctx& c, const SymMatrix& m);

void split_top_level_commas(keel::StringRef raw, keel::Array<keel::String>& out);
[[nodiscard]] bool build_nd_subscript_linear_indices(
    keel::ArrayRef<keel::usize> src_dims,
    keel::ArrayRef<keel::Array<keel::usize>> dim_idxs,
    keel::Array<keel::usize>& lin_out,
    keel::Array<keel::usize>& out_dims
);

} // namespace stem::cas::toolbox
