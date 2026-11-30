#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace keel::cas::rubi {

enum class Tag : u8 {
    Any = 0,  // Pattern variable (wildcard)
    Op = 1,   // Arithmetic/logic operator by string id
    Head = 2, // Function head by string id
    Num = 3,  // Rational literal (string form)
    Sym = 4,  // Free symbol by string id
};

struct RuleTables {
    ArrayRef<StringRef> strings{};
    ArrayRef<i32> nodes{};
    ArrayRef<i32> edges{};
    ArrayRef<i32> rep_terms{};
    ArrayRef<i32> cond_terms{};
    ArrayRef<i32> rules{};

    [[nodiscard]] StringRef str(i32 id) const noexcept {
        return strings[as<usize>(id)];
    }
    [[nodiscard]] i32 node_row(i32 n, i32 col) const noexcept {
        return nodes[as<usize>(n * 5 + col)];
    }
    [[nodiscard]] i32 edge_row(i32 e, i32 col) const noexcept {
        return edges[as<usize>(e * 5 + col)];
    }
    [[nodiscard]] i32 term_row(ArrayRef<i32> table, i32 t, i32 col) const noexcept {
        return table[as<usize>(t * 4 + col)];
    }
    [[nodiscard]] i32 rule_row(i32 r, i32 col) const noexcept {
        return rules[as<usize>(r * 4 + col)];
    }
    [[nodiscard]] usize rule_count() const noexcept {
        return rules.size() / 4u;
    }
};

[[nodiscard]] RuleTables slice_tables() noexcept;

[[nodiscard]] Result<Expr> rubi_apply(
    Ctx& c,
    const RuleTables& t,
    Expr e,
    Expr var,
    Budget* budget = nullptr
);

struct Binding {
    String name{};
    Expr value{};

    Binding() noexcept = default;
    explicit Binding(Allocator* alloc) noexcept : name(alloc) {}
    Binding(String n, Expr v) noexcept : name(keel::move(n)), value(v) {}
    Binding(StringRef n, Expr v, Allocator* alloc = nullptr) : name(String::from(n, alloc)), value(v) {}
    Binding(const Binding& o) : name(o.name.clone()), value(o.value) {}
    Binding& operator=(const Binding& o) {
        if (this != &o) {
            name = o.name.clone();
            value = o.value;
        }
        return *this;
    }
    Binding(Binding&&) noexcept = default;
    Binding& operator=(Binding&&) noexcept = default;
};

struct RubiMatch {
    i32 rule_id = -1;
    Array<Binding> bindings{};

    RubiMatch() noexcept = default;
    explicit RubiMatch(Allocator* alloc) noexcept : bindings(alloc) {}
    RubiMatch(const RubiMatch& o) : rule_id(o.rule_id), bindings(o.bindings.clone()) {}
    RubiMatch& operator=(const RubiMatch& o) {
        if (this != &o) {
            rule_id = o.rule_id;
            bindings = o.bindings.clone();
        }
        return *this;
    }
    RubiMatch(RubiMatch&&) noexcept = default;
    RubiMatch& operator=(RubiMatch&&) noexcept = default;
};

[[nodiscard]] Result<RubiMatch> match_first(Ctx& c, const RuleTables& t, Expr e);

} // namespace keel::cas::rubi
