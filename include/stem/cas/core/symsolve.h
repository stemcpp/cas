#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "stem/cas/core/expr.h"

namespace stem::cas {

[[nodiscard]] Array<Expr> solve_symbolic(
    Ctx& c,
    Expr eqn,
    Expr var,
    Budget* budget = nullptr
);

[[nodiscard]] Array<Pair<Expr, Expr>> solve_system_2(
    Ctx& c,
    Expr eq1,
    Expr eq2,
    Expr x,
    Expr y,
    Budget* budget = nullptr
);

[[nodiscard]] Array<Array<Expr>> solve_system(
    Ctx& c,
    ArrayRef<Expr> eqs,
    ArrayRef<Expr> vars,
    Budget* budget = nullptr
);

} // namespace stem::cas
