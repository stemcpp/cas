#pragma once

#include "keel/bigint.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/memory.h"
#include "keel/rational.h"

#if !defined(KEEL_CAS_ASSERT)
#if defined(NDEBUG)
#define KEEL_CAS_ASSERT(cond) ((void)0)
#else
#define KEEL_CAS_ASSERT(cond) KEEL_ASSERT(cond)
#endif
#endif

namespace keel::cas {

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
        usize max_arena_bytes = 0,
        Allocator* alloc = nullptr
    ) noexcept
        : m_steps_remaining(max_steps)
        , m_max_arena_bytes(max_arena_bytes)
        , m_alloc(alloc) {}

    [[nodiscard]] constexpr Allocator* allocator() const noexcept { return m_alloc; }
    constexpr void set_allocator(Allocator* alloc) noexcept { m_alloc = alloc; }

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
    Allocator* m_alloc = nullptr;
};

} // namespace keel::cas
