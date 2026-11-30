#pragma once

#include "keel/cas/core/expr.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace keel::cas {

// Returned by parse_expr on malformed input; `offset` is the 0-based byte offset
// of the offending token or `src.size()` on unexpected end-of-input.
struct CasParseError {
    ErrorCode code = ErrorCode::InvalidData;
    usize offset = 0;
    FixedString<128> message{};

    [[nodiscard]] constexpr bool is_ok() const noexcept { return code == ErrorCode::Ok; }
    [[nodiscard]] constexpr bool is_err() const noexcept { return code != ErrorCode::Ok; }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return code == ErrorCode::Ok; }
    [[nodiscard]] constexpr Error to_error() const noexcept { return Error{code}; }
};

// Exception-free Pratt parser from source text into hash-consed Ctx nodes.
[[nodiscard]] Result<Expr, CasParseError> parse_expr(Ctx& c, StringRef src);

} // namespace keel::cas
