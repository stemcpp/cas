// Test-only non-throwing parseExpr adapter over stem::cas::parse_expr.
#pragma once

#include "gtest/gtest.h"
#include "stem/cas/core/parser.h"
#include "keel/core.h"
#include "keel/string.h"

namespace stem::cas {

inline Expr parseExpr(Ctx &c, keel::StringRef src)
{
    auto r = parse_expr(c, src);
    EXPECT_TRUE(r.is_ok());
    return r.is_ok() ? r.value() : Expr{};
}

} // namespace stem::cas
