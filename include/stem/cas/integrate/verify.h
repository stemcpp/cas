#pragma once

#include "stem/cas/core/expr.h"

namespace stem::cas {

enum class Tier2aStatus : u8 {
    Match = 0,
    Mismatch,
    Unknown,
};

[[nodiscard]] Tier2aStatus tier2a_form_check(Ctx& c, Expr antideriv, Expr f, Expr var);

} // namespace stem::cas
