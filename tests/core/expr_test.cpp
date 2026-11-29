#include <keel/core.h>
#include "keel/cas/core/expr.h"

#include <algorithm>

#include <gtest/gtest.h>
#include "cas_internal.h"

namespace {

using keel::cas::BigInt;
using keel::cas::Ctx;
using keel::cas::Expr;
using keel::cas::NodeKind;
using keel::cas::Rational;

keel::u64 nextU64(keel::u64 &state)
{
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1DULL;
}

Rational half()
{
    return Rational(keel::i64{1}, BigInt(2));
}

struct ExprTest : public ::testing::Test
{
    Ctx c;
    Expr x, y, z;

    void SetUp() override
    {
        x = c.symbol("x");
        y = c.symbol("y");
        z = c.symbol("z");
    }

    std::string str(Expr e) const { return std::string(c.to_string(e).as_ref()); }

    Expr clone(Expr e)
    {
        switch (c.kind(e)) {
        case NodeKind::Number:
            return c.number(c.number_value(e));
        case NodeKind::Symbol:
            return c.symbol(c.symbol_name(e));
        case NodeKind::Pow:
            return c.pow(clone(c.child(e, 0)), clone(c.child(e, 1)));
        case NodeKind::Func:
            return c.func(c.func_name(e), clone(c.child(e, 0)));
        case NodeKind::Add:
        case NodeKind::Mul: {
            std::vector<Expr> cs;
            for (keel::usize i = 0; i < c.child_count(e); ++i)
                cs.push_back(clone(c.child(e, i)));
            return c.kind(e) == NodeKind::Add ? c.add(cs) : c.mul(cs);
        }
        case NodeKind::RootOf:
            return e;
        }
        return {};
    }
};

} // namespace

TEST_F(ExprTest, AtomBasics)
{
    EXPECT_EQ(str(c.number(keel::i64{7})), "7");
    EXPECT_EQ(str(c.number(half())), "1/2");
    EXPECT_EQ(str(x), "x");
    EXPECT_EQ(c.kind(x), NodeKind::Symbol);
    EXPECT_EQ(c.kind(c.number(keel::i64{0})), NodeKind::Number);
    EXPECT_TRUE(Expr().is_null());
    EXPECT_FALSE(x.is_null());
    EXPECT_EQ(c.symbol_name(x), "x");
    EXPECT_EQ(c.child_count(x), 0u);
}

TEST_F(ExprTest, NumberInterningCanonicalizes)
{
    EXPECT_EQ(c.number(Rational(BigInt(2), BigInt(4))), c.number(half()));
}

TEST_F(ExprTest, AddCanonicalFolding)
{
    EXPECT_EQ(str(c.add({})), "0");
    EXPECT_EQ(str(c.add({x})), "x");
    EXPECT_EQ(str(c.add({x, c.zero()})), "x");
    EXPECT_EQ(str(c.add({c.number(keel::i64{1}), c.number(keel::i64{2})})),
              "3");
    EXPECT_EQ(str(c.add({c.number(keel::i64{1}), c.number(keel::i64{2}), x})),
              "3 + x");
    EXPECT_EQ(str(c.add({x, x})), "2*x");
    EXPECT_EQ(str(c.add({x, x, x})), "3*x");
    EXPECT_EQ(str(c.add({x, y, x, y, y})), "2*x + 3*y");
    EXPECT_EQ(str(c.add({c.add({c.number(keel::i64{1}), x}), y})), "1 + x + y");
    EXPECT_EQ(str(c.add({c.add({x, y}), c.add({z, x})})), "y + z + 2*x");
    EXPECT_EQ(str(c.add({c.number(keel::i64{1}), c.number(keel::i64{-1})})),
              "0");
    // Like-term collection merges coefficient forms, not only equal runs.
    EXPECT_EQ(str(c.add({y, y, c.mul({c.number(keel::i64{2}), y})})), "4*y");
    EXPECT_EQ(str(c.add({c.mul({c.number(keel::i64{3}), x}),
                         c.mul({c.number(keel::i64{5}), x})})),
              "8*x");
    EXPECT_EQ(str(c.add({x, c.neg(x)})), "0");
    EXPECT_EQ(str(c.add({x, c.neg(x), y})), "y");
    EXPECT_EQ(str(c.add({c.mul({c.number(keel::i64{2}), x, y}), x, y})),
              "x + y + 2*x*y");
}

TEST_F(ExprTest, MulCanonicalFolding)
{
    EXPECT_EQ(str(c.mul({})), "1");
    EXPECT_EQ(str(c.mul({x})), "x");
    EXPECT_EQ(str(c.mul({x, c.one()})), "x");
    EXPECT_EQ(str(c.mul({x, c.zero()})), "0");
    EXPECT_EQ(str(c.mul({c.number(keel::i64{2}), c.number(keel::i64{3}), x})),
              "6*x");
    EXPECT_EQ(str(c.mul({c.number(half()), x})), "1/2*x");
    EXPECT_EQ(str(c.mul({x, x})), "x^2");
    EXPECT_EQ(str(c.mul({x, x, x})), "x^3");
    EXPECT_EQ(str(c.mul({x, y, x, y, y})), "x^2*y^3");
    EXPECT_EQ(str(c.mul({c.mul({c.number(keel::i64{2}), x}),
                         c.number(keel::i64{3})})),
              "6*x");
    EXPECT_EQ(str(c.mul({x, y, z})), "x*y*z");
    // Like-base collection merges exponent forms, not only equal runs.
    EXPECT_EQ(str(c.mul({x, x, c.pow(x, c.number(keel::i64{2}))})), "x^4");
    EXPECT_EQ(str(c.mul({c.pow(x, c.number(keel::i64{3})),
                         c.pow(x, c.number(keel::i64{5}))})),
              "x^8");
    EXPECT_EQ(str(c.mul({x, c.div(c.one(), x)})), "1");
    EXPECT_EQ(str(c.mul({c.mul({c.number(keel::i64{2}), x}),
                         c.mul({c.number(keel::i64{3}), x})})),
              "6*x^2");
    // Rational exponents of equal bases combine exactly.
    EXPECT_EQ(str(c.mul({c.pow(x, c.number(half())), c.pow(x, c.number(half()))})),
              "x");
}

TEST_F(ExprTest, NegAndDiv)
{
    EXPECT_EQ(str(c.neg(x)), "-x");
    EXPECT_EQ(str(c.neg(c.number(keel::i64{2}))), "-2");
    EXPECT_EQ(str(c.div(c.one(), x)), "x^-1");
    EXPECT_EQ(str(c.div(x, c.number(keel::i64{2}))), "1/2*x");
    EXPECT_EQ(str(c.div(c.one(), c.number(keel::i64{4}))), "1/4");
    EXPECT_EQ(str(c.mul({c.neg(c.one()), x, y})), "-x*y");
}

TEST_F(ExprTest, PowNumericFolding)
{
    EXPECT_EQ(str(c.pow(x, c.zero())), "1");
    EXPECT_EQ(str(c.pow(x, c.one())), "x");
    EXPECT_EQ(str(c.pow(c.number(keel::i64{2}), c.number(keel::i64{10}))),
              "1024");
    EXPECT_EQ(str(c.pow(c.number(keel::i64{2}), c.number(keel::i64{100}))),
              "1267650600228229401496703205376");
    EXPECT_EQ(str(c.pow(c.number(keel::i64{2}), c.number(keel::i64{-2}))),
              "1/4");
    EXPECT_EQ(str(c.pow(c.number(half()), c.number(keel::i64{-1}))), "2");
    EXPECT_EQ(str(c.pow(c.number(half()), c.number(keel::i64{3}))), "1/8");
    // Beyond the folding bound the Pow stays symbolic, deterministically.
    EXPECT_EQ(str(c.pow(c.number(keel::i64{2}),
                        c.number(keel::i64{1000000}))),
              "2^1000000");
    EXPECT_EQ(c.kind(c.pow(c.number(keel::i64{2}),
                           c.number(keel::i64{1000000}))),
              NodeKind::Pow);
    // Rational (non-integer) exponents stay symbolic even on numbers.
    EXPECT_EQ(str(c.pow(c.number(keel::i64{8}), c.number(half()))), "8^(1/2)");
}

TEST_F(ExprTest, PowStructuralRules)
{
    EXPECT_EQ(str(c.pow(x, c.number(keel::i64{2}))), "x^2");
    EXPECT_EQ(str(c.pow(c.pow(x, c.number(keel::i64{2})),
                        c.number(keel::i64{3}))),
              "x^6");
    EXPECT_EQ(str(c.pow(c.mul({x, y}), c.number(keel::i64{2}))), "x^2*y^2");
    EXPECT_EQ(str(c.pow(c.mul({c.number(keel::i64{2}), x}),
                        c.number(keel::i64{-1}))),
              "1/2*x^-1");
    EXPECT_EQ(str(c.pow(c.add({x, c.one()}), c.number(keel::i64{2}))),
              "(1 + x)^2");
    EXPECT_EQ(str(c.pow(c.add({x, y}), c.one())), "x + y");
    EXPECT_EQ(str(c.pow(c.pow(x, c.number(half())), c.number(keel::i64{2}))),
              "x");
}

TEST_F(ExprTest, PrintingPrecedence)
{
    EXPECT_EQ(str(c.mul({x, c.pow(c.add({x, c.one()}), c.number(keel::i64{2}))})),
              "x*(1 + x)^2");
    EXPECT_EQ(str(c.pow(c.number(half()), x)), "(1/2)^x");
    EXPECT_EQ(str(c.add({c.mul({c.number(keel::i64{2}), x}),
                         c.pow(x, c.number(keel::i64{2}))})),
              "x^2 + 2*x");
    EXPECT_EQ(str(c.func("sin", c.add({x, c.one()}))), "sin(1 + x)");
    EXPECT_EQ(str(c.pow(c.func("sin", x), c.number(keel::i64{2}))),
              "sin(x)^2");
    EXPECT_EQ(str(c.mul({c.pow(x, c.number(keel::i64{2})), y})), "y*x^2");
    EXPECT_EQ(str(c.pow(c.pow(x, c.number(keel::i64{2})),
                        c.number(keel::i64{3}))),
              "x^6");
}

// Guard for bugs/opened/core/expr-neg-pow-base-print.md: a negative
// numeric Pow base must keep parens — without them the string means
// -(base^exp) under the parser's precedence, a different branch.
TEST_F(ExprTest, NegativePowBaseKeepsParens)
{
    const Expr e = c.pow(c.number(Rational(keel::i64{-9})),
                         c.number(Rational(BigInt(-1), BigInt(2))));
    EXPECT_EQ(str(e), "(-9)^(-1/2)");
    // Positive numeric bases and negative exponents are unaffected.
    EXPECT_EQ(str(c.pow(c.number(keel::i64{9}), c.number(half()))),
              "9^(1/2)");
    EXPECT_EQ(str(c.pow(x, c.number(keel::i64{-2}))), "x^-2");
}

TEST_F(ExprTest, InterningAndDeterminism)
{
    const Expr a = c.mul({c.add({x, c.one()}), c.add({x, c.one()})});
    const keel::usize nodesBefore = c.node_count();
    const Expr b = c.mul({c.add({x, c.one()}), c.add({x, c.one()})});
    EXPECT_EQ(a, b);
    EXPECT_EQ(c.node_count(), nodesBefore);

    EXPECT_EQ(c.add({x, y, z}), c.add({z, y, x}));
    EXPECT_EQ(c.mul({x, y, z}), c.mul({z, x, y}));
    EXPECT_EQ(c.add({c.mul({x, y}), z}), c.add({z, c.mul({y, x})}));
    EXPECT_EQ(c.add({x, y, x}), c.add({y, c.add({x, x})}));
    EXPECT_EQ(c.mul({x, y, x}), c.mul({c.mul({x, y}), x}));
}

TEST_F(ExprTest, CompareIsTotalOrder)
{
    const Expr a = c.add({x, c.one()});
    const Expr b = c.mul({x, y});
    const Expr d = c.pow(x, c.number(keel::i64{2}));
    const Expr f = c.func("sin", x);

    EXPECT_EQ(c.compare(a, a), 0);
    EXPECT_EQ(c.compare(a, b), -c.compare(b, a));
    EXPECT_EQ(c.compare(c.number(keel::i64{5}), c.number(keel::i64{6})), -1);
    EXPECT_EQ(c.compare(c.number(keel::i64{5}), x), -1); // Number < Symbol
    EXPECT_EQ(c.compare(x, y), -1);                          // by name

    std::vector<Expr> v = {a, b, d, f, x, y, c.zero(), c.one(), c.add({x, y}),
                           c.mul({x, c.number(keel::i64{3})})};
    std::sort(v.begin(), v.end(),
              [this](Expr p, Expr q) { return c.compare(p, q) < 0; });
    EXPECT_TRUE(std::is_sorted(v.begin(), v.end(), [this](Expr p, Expr q) {
        return c.compare(p, q) < 0;
    }));
    for (keel::usize i = 0; i + 1 < v.size(); ++i)
        EXPECT_LE(c.compare(v[i], v[i + 1]), 0);
}

namespace {

struct RandomExprTest : public ::testing::Test
{
    Ctx c;
    keel::u64 state = 0xABCDEF0123456789ULL;

    Expr rnd(int depth)
    {
        const keel::u64 roll = nextU64(state) % 100;
        if (depth <= 0 || roll < 30) {
            if (nextU64(state) % 2)
                return c.symbol(nextU64(state) % 2 ? "x" : "y");
            return c.number(static_cast<keel::i64>(nextU64(state) % 17) - 8);
        }
        if (roll < 55)
            return c.add({rnd(depth - 1), rnd(depth - 1), rnd(depth - 1)});
        if (roll < 75)
            return c.mul({rnd(depth - 1), rnd(depth - 1)});
        if (roll < 85)
            return c.pow(rnd(depth - 1),
                         c.number(static_cast<keel::i64>(nextU64(state) % 4)));
        if (roll < 93)
            return c.func(nextU64(state) % 2 ? "sin" : "log", rnd(depth - 1));
        return c.neg(rnd(depth - 1));
    }

    Expr clone(Expr e)
    {
        switch (c.kind(e)) {
        case NodeKind::Number:
            return c.number(c.number_value(e));
        case NodeKind::Symbol:
            return c.symbol(c.symbol_name(e));
        case NodeKind::Pow:
            return c.pow(clone(c.child(e, 0)), clone(c.child(e, 1)));
        case NodeKind::Func:
            return c.func(c.func_name(e), clone(c.child(e, 0)));
        case NodeKind::Add:
        case NodeKind::Mul: {
            std::vector<Expr> cs;
            for (keel::usize i = 0; i < c.child_count(e); ++i)
                cs.push_back(clone(c.child(e, i)));
            return c.kind(e) == NodeKind::Add ? c.add(cs) : c.mul(cs);
        }
        case NodeKind::RootOf:
            return e;
        }
        return {};
    }
};

} // namespace

TEST_F(RandomExprTest, CloneRebuildIsIdentical)
{
    for (int iter = 0; iter < 5000; ++iter) {
        const Expr e = rnd(4);
        const keel::usize before = c.node_count();
        const Expr again = clone(e);
        ASSERT_EQ(again, e) << "iter " << iter << ": " << c.to_string(e).c_str()
                            << " vs " << c.to_string(again).c_str();
        ASSERT_EQ(c.node_count(), before) << "interner grew on rebuild";
        ASSERT_EQ(c.to_string(again), c.to_string(e));
        ASSERT_EQ(c.compare(again, e), 0);
    }
}

TEST_F(RandomExprTest, CompareAntisymmetryAndIdentity)
{
    for (int iter = 0; iter < 5000; ++iter) {
        const Expr a = rnd(4);
        const Expr b = rnd(4);
        const int ab = c.compare(a, b);
        const int ba = c.compare(b, a);
        ASSERT_EQ(ab, -ba) << c.to_string(a).c_str() << " vs " << c.to_string(b).c_str();
        ASSERT_EQ(ab == 0, a == b);
    }
}

TEST_F(RandomExprTest, ToStringDeterministic)
{
    for (int iter = 0; iter < 2000; ++iter) {
        const Expr e = rnd(5);
        ASSERT_EQ(c.to_string(e), c.to_string(e));
    }
}

TEST_F(RandomExprTest, RepeatedBuildIsIdentical)
{
    // Build the same random subexpression twice through different paths
    // (direct reuse vs rebuild via clone) — canonical form must coincide.
    for (int iter = 0; iter < 3000; ++iter) {
        const Expr a = rnd(3);
        const Expr b = rnd(3);
        const Expr e1 = c.add({a, b, a});
        const Expr e2 = c.add({clone(a), clone(b), clone(a)});
        ASSERT_EQ(e1, e2) << c.to_string(e1).c_str() << " vs " << c.to_string(e2).c_str();
    }
}

// Guard for bugs/opened/core/div-zero-denominator-release-node.md:
// a numeric-zero denominator / zero-to-negative-power must never
// produce a live node in Release (the Debug assert is the contract
// there; this guard runs the NDEBUG semantics).
TEST_F(ExprTest, ZeroDenominatorIsNullInRelease)
{
#ifdef NDEBUG
    const Expr e = c.div(x, c.zero());
    EXPECT_TRUE(e.is_null());
    const Expr p = c.pow(c.zero(), c.number(keel::i64{-2}));
    EXPECT_TRUE(p.is_null());
#else
    GTEST_SKIP() << "Debug: the assert is the contract";
#endif
}

TEST_F(ExprTest, LeafCountAndExprCostMetrics)
{
    // Null Expr has 0 leaves and 0 cost.
    EXPECT_EQ(c.leaf_count(Expr()), 0u);
    EXPECT_EQ(c.expr_cost(Expr()), 0u);

    // Atoms (Number, Symbol, RootOf) have leafCount = 1, exprCost = 1.
    EXPECT_EQ(c.leaf_count(x), 1u);
    EXPECT_EQ(c.expr_cost(x), 1u);
    EXPECT_EQ(c.leaf_count(c.number(keel::i64{42})), 1u);
    EXPECT_EQ(c.expr_cost(c.number(keel::i64{42})), 1u);

    // Compound tree: Pow(x, 2) -> 1 (Pow) + 1 (x) + 1 (2) = 3 leaves, 3 DAG nodes.
    const Expr x2 = c.pow(x, c.number(keel::i64{2}));
    EXPECT_EQ(c.leaf_count(x2), 3u);
    EXPECT_EQ(c.expr_cost(x2), 3u);

    // DAG sharing vs tree leafCount:
    // u = x + y (leafCount = 3, exprCost = 3: Add, x, y).
    // e = sin(u) + cos(u):
    //   leafCount counts `u` twice: 1(Add) + (1+3) + (1+3) = 9.
    //   exprCost counts unique DAG nodes: Add(1) + sin(3) + cos(3) + u(Add:1, x:1, y:1) = 10.
    const Expr u = c.add({x, y});
    EXPECT_EQ(c.leaf_count(u), 3u);
    EXPECT_EQ(c.expr_cost(u), 3u);
    const Expr trigSum = c.add({c.func("sin", u), c.func("cos", u)});
    EXPECT_EQ(c.leaf_count(trigSum), 9u);
    EXPECT_EQ(c.expr_cost(trigSum), 10u);

    // Elementary function vs abs-inside-log vs special function:
    // abs(x): abs(3) + x(1) = 4.
    // log(abs(x)): log(3) + abs-inside-log(5) + x(1) = 9.
    // erf(x): erf(10) + x(1) = 11.
    const Expr absX = c.func("abs", x);
    EXPECT_EQ(c.expr_cost(absX), 4u);
    const Expr logAbsX = c.func("log", absX);
    EXPECT_EQ(c.expr_cost(logAbsX), 9u);
    const Expr erfX = c.func("erf", x);
    EXPECT_EQ(c.expr_cost(erfX), 11u);
}
