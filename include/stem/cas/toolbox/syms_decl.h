#pragma once

#include "keel/array.h"
#include "keel/core.h"
#include "keel/ref.h"
#include "keel/string.h"
#include "stem/cas/core/expr.h"
#include "stem/cas/linalg/symmatrix.h"
#include "stem/cas/toolbox/common.h"

namespace stem::cas::toolbox {

struct SymsBinding {
    keel::String name;
    Expr expr;
    keel::Array<Expr> fun_params;
    bool is_fun = false;
};

void extract_syms_vardecl_names(
    keel::ArrayRef<keel::StringRef> args,
    keel::Array<keel::String>& out
);

[[nodiscard]] bool execute_syms_command(
    Ctx& c,
    keel::ArrayRef<keel::StringRef> tokens,
    bool& cleared_out,
    keel::Array<SymsBinding>& bindings_out,
    ToolboxStatus& err
);

enum class TriBool : keel::u8 {
    False = 0,
    True = 1,
    Unknown = 2,
};

[[nodiscard]] TriBool expr_is_always_tri(Ctx& c, Expr e);
[[nodiscard]] bool matrix_is_always_tri(
    Ctx& c,
    const SymMatrix& m,
    TriBool unknown_policy,
    bool error_on_unknown,
    keel::MutArrayRef<keel::u8> col_major_out,
    ToolboxStatus& err
);

[[nodiscard]] bool expr_is_always(Ctx& c, Expr e);
void matrix_is_always(
    Ctx& c,
    const SymMatrix& m,
    keel::MutArrayRef<keel::u8> col_major_out
);

[[nodiscard]] keel::String format_vectorized_function_source(
    Ctx& c,
    SymMatrix& m,
    keel::ArrayRef<keel::String> param_names,
    keel::ArrayRef<Expr> vec_from,
    keel::ArrayRef<keel::String> vec_to
);
[[nodiscard]] keel::String format_vectorized_multi_function_source(
    Ctx& c,
    keel::MutArrayRef<SymMatrix> ms,
    keel::ArrayRef<keel::String> param_names,
    keel::ArrayRef<Expr> vec_from,
    keel::ArrayRef<keel::String> vec_to
);

} // namespace stem::cas::toolbox
