#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/hash_map.h"
#include "keel/memory.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

using keel::HashMap;

namespace detail {

// Pointer-stable append-only chunked storage for DAG nodes and interned names.
template <typename T, usize BlockSize = 64>
class StableBlocks {
public:
    StableBlocks() noexcept : StableBlocks(nullptr) {}
    explicit StableBlocks(Allocator* alloc) noexcept
        : m_alloc(alloc ? alloc : default_allocator())
        , m_blocks(m_alloc) {}

    ~StableBlocks() noexcept {
        for (usize i = 0; i < m_blocks.size(); ++i) {
            if (m_blocks[i] != nullptr) {
                m_alloc->destroy(m_blocks[i]);
            }
        }
    }

    StableBlocks(const StableBlocks&) = delete;
    StableBlocks& operator=(const StableBlocks&) = delete;

    StableBlocks(StableBlocks&& other) noexcept
        : m_alloc(other.m_alloc)
        , m_blocks(keel::move(other.m_blocks))
        , m_count(other.m_count) {
        other.m_count = 0;
    }

    StableBlocks& operator=(StableBlocks&& other) noexcept {
        if (this != &other) {
            for (usize i = 0; i < m_blocks.size(); ++i) {
                if (m_blocks[i] != nullptr) {
                    m_alloc->destroy(m_blocks[i]);
                }
            }
            m_alloc = other.m_alloc;
            m_blocks = keel::move(other.m_blocks);
            m_count = other.m_count;
            other.m_count = 0;
        }
        return *this;
    }

    [[nodiscard]] usize size() const noexcept { return m_count; }
    [[nodiscard]] bool empty() const noexcept { return m_count == 0; }

    void push_back(T val) {
        if (m_blocks.empty() || m_blocks.back()->size() == BlockSize) {
            auto* blk = m_alloc->create<Array<T>>(m_alloc);
            blk->reserve(BlockSize);
            m_blocks.push_back(blk);
        }
        m_blocks.back()->push_back(keel::move(val));
        ++m_count;
    }

    [[nodiscard]] T& operator[](usize idx) noexcept {
        return (*m_blocks[idx / BlockSize])[idx % BlockSize];
    }
    [[nodiscard]] const T& operator[](usize idx) const noexcept {
        return (*m_blocks[idx / BlockSize])[idx % BlockSize];
    }

private:
    Allocator* m_alloc = nullptr;
    Array<Array<T>*> m_blocks;
    usize m_count = 0;
};

} // namespace detail

enum class NodeKind : u8 {
    Number, // Rational atom
    Symbol, // Named variable / constant
    Pow,    // Pow(base, exp); canonical rules fold numeric cases
    Func,   // Func(name, args...): sin, cos, tan, atan, exp, log, ...
    Add,    // n-ary, AC, children canonical + sorted
    Mul,    // n-ary, AC, children canonical + sorted
    RootOf, // Algebraic number atom: root #index of a monic polynomial
};

enum class AssumeDomain : u8 {
    Any = 0,     // Unconstrained symbol (default)
    Real,        // x in R
    Positive,    // x in R, x > 0
    Negative,    // x in R, x < 0
    NonNegative, // x in R, x >= 0
    Integer,     // x in Z
};

struct BoundAssumption {
    bool has_lo = false;
    bool lo_strict = false;
    bool has_hi = false;
    bool hi_strict = false;
    f64 lo = 0.0;
    f64 hi = 0.0;
};

class Ctx;

// Thin handle into a Ctx-owned hash-consed expression arena.
class Expr {
public:
    constexpr Expr() noexcept = default;

    [[nodiscard]] constexpr bool is_null() const noexcept { return m_ctx == nullptr; }
    [[nodiscard]] Ctx& ctx() const noexcept {
        KEEL_DEBUG_ASSERT(m_ctx != nullptr);
        return *m_ctx;
    }

    [[nodiscard]] friend bool operator==(const Expr& a, const Expr& b) noexcept {
        KEEL_DEBUG_ASSERT((a.m_ctx == b.m_ctx || a.m_ctx == nullptr || b.m_ctx == nullptr) &&
                        "Expr from different Ctx");
        return a.m_ctx == b.m_ctx && a.m_id == b.m_id;
    }
    [[nodiscard]] friend bool operator!=(const Expr& a, const Expr& b) noexcept {
        return !(a == b);
    }

private:
    friend class Ctx;
    constexpr Expr(Ctx* ctx, u32 id) noexcept : m_ctx(ctx), m_id(id) {}

    Ctx* m_ctx = nullptr;
    u32 m_id = 0;
};

namespace detail {

struct Node {
    NodeKind kind = NodeKind::Number;
    u32 aux = 0;
    u32 child_off = 0;
    u32 child_count = 0;
    u32 hash = 0;
    Rational num{};
};

} // namespace detail

// Hash-consed symbolic expression DAG context.
class Ctx {
public:
    Ctx();
    explicit Ctx(Allocator* alloc);

    [[nodiscard]] Allocator* allocator() const noexcept { return m_alloc; }

    // Construction
    [[nodiscard]] Expr number(i64 v);
    [[nodiscard]] Expr number(Rational v);
    [[nodiscard]] Expr zero() { return number(i64{0}); }
    [[nodiscard]] Expr one() { return number(i64{1}); }

    [[nodiscard]] Expr symbol(StringRef name);

    // Algebraic number atom: 0-based root #index (ascending real order) of a monic
    // polynomial of degree >= 2 with ascending rational coefficients.
    [[nodiscard]] Expr root_of(ArrayRef<Rational> poly, i32 index);
    [[nodiscard]] ArrayRef<Rational> root_of_poly(Expr e) const KEEL_LIFETIMEBOUND;
    [[nodiscard]] i32 root_of_index(Expr e) const;

    [[nodiscard]] Expr add(ArrayRef<Expr> children) { return make_add(children); }
    [[nodiscard]] Expr mul(ArrayRef<Expr> children) { return make_mul(children); }
    [[nodiscard]] Expr pow(Expr base, Expr exp);
    [[nodiscard]] Expr func(StringRef name, Expr arg);
    [[nodiscard]] Expr func(StringRef name, Expr arg0, Expr arg1);
    [[nodiscard]] Expr func(StringRef name, ArrayRef<Expr> args);

    [[nodiscard]] Expr neg(Expr a);
    [[nodiscard]] Expr div(Expr a, Expr b);

    // Observation
    [[nodiscard]] NodeKind kind(Expr e) const { return node(e).kind; }
    [[nodiscard]] const Rational& number_value(Expr e) const KEEL_LIFETIMEBOUND { return node(e).num; }
    [[nodiscard]] StringRef symbol_name(Expr e) const KEEL_LIFETIMEBOUND;
    [[nodiscard]] StringRef func_name(Expr e) const KEEL_LIFETIMEBOUND;
    [[nodiscard]] usize child_count(Expr e) const { return node(e).child_count; }
    [[nodiscard]] Expr child(Expr e, usize i) const;

    [[nodiscard]] i32 compare(Expr a, Expr b) const;

    [[nodiscard]] bool is_zero(Expr e) const {
        return !e.is_null() && kind(e) == NodeKind::Number && number_value(e).is_zero();
    }

    // Calculus & Rewriting
    [[nodiscard]] Expr diff(Expr e, Expr var);
    [[nodiscard]] Expr subs(Expr e, Expr from, Expr to);
    [[nodiscard]] Expr expand(Expr e);
    [[nodiscard]] Expr simplify(Expr e);

    // Evaluation & Rendering
    [[nodiscard]] Result<Rational> eval_exact(
        Expr e,
        ArrayRef<Pair<StringRef, Rational>> vals = {}
    );
    [[nodiscard]] Result<f64> eval_f64(
        Expr e,
        ArrayRef<Pair<StringRef, f64>> vals = {}
    ) const;

    [[nodiscard]] String to_string(Expr e, Allocator* alloc = nullptr) const;

    [[nodiscard]] usize leaf_count(Expr e) const;
    [[nodiscard]] usize expr_cost(Expr e) const;
    [[nodiscard]] usize node_count() const noexcept { return m_nodes.size(); }

    [[nodiscard]] u32 id(Expr e) const noexcept {
        KEEL_DEBUG_ASSERT(e.m_ctx == this && !e.is_null());
        return e.m_id;
    }

    // Symbol Assumptions
    void assume(StringRef name, AssumeDomain dom);
    void assume(Expr sym, AssumeDomain dom);
    void assume_bound(StringRef name, bool is_lower, f64 val, bool strict);
    [[nodiscard]] AssumeDomain assumption(StringRef name) const;
    [[nodiscard]] AssumeDomain assumption(Expr sym) const;
    [[nodiscard]] bool has_bound(StringRef name) const;
    [[nodiscard]] BoundAssumption bound(StringRef name) const;
    void clear_assumption(StringRef name);
    void clear_assumptions();

    [[nodiscard]] bool is_assumed_positive(Expr e) const;
    [[nodiscard]] bool is_assumed_negative(Expr e) const;
    [[nodiscard]] bool is_assumed_non_negative(Expr e) const;
    [[nodiscard]] bool is_assumed_real(Expr e) const;
    [[nodiscard]] bool is_assumed_integer(Expr e) const;

private:
    friend class Expr;

    [[nodiscard]] const detail::Node& node(Expr e) const {
        KEEL_DEBUG_ASSERT(e.m_ctx == this && !e.is_null());
        return m_nodes[e.m_id - 1];
    }

    u32 intern_name(
        StringRef name,
        HashMap<String, u32>& ids,
        detail::StableBlocks<String>& names
    );

    Expr make_node(NodeKind kind, u32 aux, ArrayRef<Expr> children, const Rational& num);
    bool equal_node(
        const detail::Node& n,
        NodeKind kind,
        u32 aux,
        ArrayRef<Expr> children,
        const Rational& num
    ) const;

    Expr make_add(ArrayRef<Expr> children);
    Expr make_mul(ArrayRef<Expr> children);
    bool small_integer(const Rational& e, i64& n) const;
    Expr diff_rec(Expr e, Expr var, HashMap<u32, Expr>& memo);

    void print(Expr e, String& out) const;
    void print_prec(Expr e, String& out, i32 parent_prec) const;
    static i32 kind_rank(NodeKind k) noexcept;

    struct RootOfDesc {
        Array<Rational> poly;
        i32 index = 0;
        u32 node_id = 0;
    };

    Allocator* m_alloc = nullptr;
    detail::StableBlocks<detail::Node> m_nodes;
    Array<u32> m_child_arena;
    HashMap<u32, u32> m_intern_head;
    Array<u32> m_intern_next;
    HashMap<String, u32> m_symbol_ids;
    HashMap<String, u32> m_func_ids;
    detail::StableBlocks<String> m_symbol_names;
    detail::StableBlocks<String> m_func_names;
    detail::StableBlocks<RootOfDesc> m_rootofs;
    HashMap<String, AssumeDomain> m_assumptions;
    HashMap<String, BoundAssumption> m_bounds;
};

[[nodiscard]] bool eval_zeta_double(f64 s, f64& out);
[[nodiscard]] bool eval_zeta_deriv_double(i32 n, f64 s, f64& out);

} // namespace stem::cas
