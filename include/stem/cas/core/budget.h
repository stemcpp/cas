#pragma once

#include "keel/array.h"
#include "keel/bigint.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/memory.h"
#include "keel/rational.h"
#include "keel/ref.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

using keel::Allocator;
using keel::Array;
using keel::ArrayRef;
using keel::as;
using keel::default_allocator;
using keel::Error;
using keel::ErrorCode;
using keel::f32;
using keel::f64;
using keel::FixedString;
using keel::i8;
using keel::i16;
using keel::i32;
using keel::i64;
using keel::IsReference;
using keel::IsSame;
using keel::MutArrayRef;
using keel::Pair;
using keel::RemoveCvRef;
using keel::Result;
using keel::String;
using keel::StringRef;
using keel::u8;
using keel::u16;
using keel::u32;
using keel::u64;
using keel::usize;

using BigInt = keel::bignum::BigInt;
using PrimeFactor = keel::bignum::PrimeFactor;
using Rational = keel::bignum::Rational;

enum class BudgetStatus : u8 {
    Ok = 0,
    StepExhausted = 1,
    ArenaExhausted = 2,
};

enum class CasStatus : u8 {
    Unevaluated = 0,
    Proved = 1,
    Divergent = 2,
};

[[nodiscard]] constexpr Error cas_status_to_error(CasStatus s) noexcept {
    switch (s) {
        case CasStatus::Proved:      return Error::ok();
        case CasStatus::Divergent:   return Error{ErrorCode::NotConverged};
        case CasStatus::Unevaluated: return Error{ErrorCode::NotSupported};
    }
    return Error{ErrorCode::NotSupported};
}

// Cooperative step & arena-memory budget for long-running symbolic algorithms.
// `max_steps < 0` means unlimited steps; `max_arena_bytes == 0` means unlimited memory.
class Budget {
public:
    constexpr Budget() noexcept = default;
    constexpr explicit Budget(
        i64 max_steps,
        usize max_arena_bytes = 0
    ) noexcept
        : m_steps_remaining(max_steps)
        , m_max_arena_bytes(max_arena_bytes) {}

    [[nodiscard]] constexpr i64 steps_remaining() const noexcept { return m_steps_remaining; }
    [[nodiscard]] constexpr usize max_arena_bytes() const noexcept { return m_max_arena_bytes; }

    [[nodiscard]] constexpr bool is_unlimited() const noexcept {
        return m_steps_remaining < 0 && m_max_arena_bytes == 0;
    }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return m_status == BudgetStatus::Ok; }
    [[nodiscard]] constexpr BudgetStatus status() const noexcept { return m_status; }
    [[nodiscard]] constexpr usize steps_used() const noexcept { return m_steps_used; }
    [[nodiscard]] constexpr usize arena_bytes_used() const noexcept { return m_arena_bytes_used; }

    [[nodiscard]] constexpr Error to_error() const noexcept {
        switch (m_status) {
            case BudgetStatus::Ok:             return Error::ok();
            case BudgetStatus::StepExhausted:  return Error{ErrorCode::Cancelled};
            case BudgetStatus::ArenaExhausted: return Error{ErrorCode::Overflow};
        }
        return Error{ErrorCode::Cancelled};
    }

    // Consumes one algorithmic step; returns false when the budget is exhausted.
    [[nodiscard]] bool try_consume() noexcept {
        if (m_status != BudgetStatus::Ok) return false;
        if (m_steps_remaining == 0) {
            m_status = BudgetStatus::StepExhausted;
            return false;
        }
        if (m_steps_remaining > 0) {
            --m_steps_remaining;
        }
        ++m_steps_used;
        return true;
    }

    [[nodiscard]] bool step() noexcept { return try_consume(); }

    [[nodiscard]] bool record_arena_bytes(usize bytes) noexcept {
        if (m_status != BudgetStatus::Ok) return false;
        if (bytes > m_arena_bytes_used) {
            m_arena_bytes_used = bytes;
        }
        if (m_max_arena_bytes > 0 && m_arena_bytes_used > m_max_arena_bytes) {
            m_status = BudgetStatus::ArenaExhausted;
            return false;
        }
        return true;
    }

private:
    i64 m_steps_remaining = -1;
    usize m_max_arena_bytes = 0;
    usize m_steps_used = 0;
    usize m_arena_bytes_used = 0;
    BudgetStatus m_status = BudgetStatus::Ok;
};

} // namespace stem::cas
