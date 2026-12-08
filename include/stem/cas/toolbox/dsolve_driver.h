#pragma once

#include "keel/array.h"
#include "keel/core.h"
#include "keel/ref.h"
#include "keel/string.h"
#include "stem/cas/core/expr.h"
#include "stem/cas/toolbox/common.h"

namespace stem::cas::toolbox {

struct DsolveDriverResult {
    bool handled = false;
    bool ok = true;
    bool is_struct = false;
    Expr scalar_sol;
    keel::Array<keel::String> field_names;
    keel::Array<Expr> field_vals;
    ToolboxStatus err;
};

[[nodiscard]] DsolveDriverResult solve_string_dsolve(
    Ctx& c,
    keel::ArrayRef<keel::StringRef> str_args
);
[[nodiscard]] DsolveDriverResult solve_symeq_dsolve(
    Ctx& c,
    keel::ArrayRef<Expr> items
);

[[nodiscard]] bool expr_mentions_symbol(const Ctx& c, Expr e, Expr sym) noexcept;
[[nodiscard]] bool contains_abstract_func_rec(const Ctx& c, Expr e) noexcept;
[[nodiscard]] Expr laplace_with_abstract_fallback(Ctx& c, Expr f, Expr t, Expr s);
[[nodiscard]] bool fourier_abs_distributional(Ctx& c, Expr f, Expr t, Expr w, Expr& out);
[[nodiscard]] bool ifourier_inv_w2_distributional(Ctx& c, Expr f, Expr w, Expr t, Expr& out);

} // namespace stem::cas::toolbox
