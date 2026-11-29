// Test-only non-throwing parseExpr adapter over keel::cas::parse_expr.
#pragma once

#include "gtest/gtest.h"
#include "keel/cas/core/parser.h"
#include "keel/core.h"
#include "keel/string.h"

namespace keel::cas {

inline Expr parseExpr(Ctx &c, keel::StringRef src)
{
    auto r = parse_expr(c, src);
    EXPECT_TRUE(r.is_ok());
    return r.is_ok() ? r.value() : Expr{};
}

} // namespace keel::cas
