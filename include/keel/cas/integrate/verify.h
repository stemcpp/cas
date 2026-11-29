#pragma once

#include "keel/cas/core/expr.h"

namespace keel::cas {

enum class Tier2aStatus : u8 {
    Match = 0,
    Mismatch,
    Unknown,
};

[[nodiscard]] Tier2aStatus tier2a_form_check(Ctx& c, Expr antideriv, Expr f, Expr var);

} // namespace keel::cas
