#include <keel/core.h>
#include "test_parse_helper.hpp"
#include "keel/cas/core/series.h"

#include <gtest/gtest.h>

#include <cmath>
#include <cstdint>
#include <random>
#include <string>
#include <vector>
#include "cas_internal.h"

namespace keel::cas {

using namespace keel::cas;
namespace {

bool exprEq(Ctx &c, Expr a, Expr b)
{
    if (a.is_null() || b.is_null())
        return a.is_null() && b.is_null();
    return c.expand(c.add({a, c.neg(b)})) == c.zero();
}

// ============================================================================
// Layer 1: Fixed Oracle Vectors
// ============================================================================

TEST(SeriesTest, TaylorElementaryMaclaurin)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr x0 = c.zero();

    struct Case {
        const char *f;
        int order;
        const char *expected;
    };
    const Case cases[] = {
        {"sin(x)", 5, "x - 1/6*x^3 + 1/120*x^5"},
        {"cos(x)", 5, "1 - 1/2*x^2 + 1/24*x^4"},
        {"tan(x)", 5, "x + 1/3*x^3 + 2/15*x^5"},
        {"exp(x)", 4, "1 + x + 1/2*x^2 + 1/6*x^3 + 1/24*x^4"},
        {"log(1 + x)", 4, "x - 1/2*x^2 + 1/3*x^3 - 1/4*x^4"},
        {"1/(1 - x)", 4, "1 + x + x^2 + x^3 + x^4"},
        {"sqrt(1 + x)", 3, "1 + 1/2*x - 1/8*x^2 + 1/16*x^3"},
        {"(1 + x)^(-1/2)", 3, "1 - 1/2*x + 3/8*x^2 - 5/16*x^3"},
        {"asin(x)", 5, "x + 1/6*x^3 + 3/40*x^5"},
        {"atan(x)", 5, "x - 1/3*x^3 + 1/5*x^5"},
        {"sinh(x)", 5, "x + 1/6*x^3 + 1/120*x^5"},
        {"cosh(x)", 5, "1 + 1/2*x^2 + 1/24*x^4"},
        {"tanh(x)", 5, "x - 1/3*x^3 + 2/15*x^5"},
        {"asinh(x)", 5, "x - 1/6*x^3 + 3/40*x^5"},
        {"atanh(x)", 5, "x + 1/3*x^3 + 1/5*x^5"},
    };

    for (const auto &tc : cases) {
        const Expr f = parseExpr(c, tc.f);
        const Expr want = parseExpr(c, tc.expected);
        const Expr got = keel::cas::detail::expr_or_null(taylor(c, f, x, x0, tc.order));
        ASSERT_FALSE(got.is_null()) << "failed on " << tc.f;
        EXPECT_TRUE(exprEq(c, got, want))
            << "f = " << tc.f << "\n  got:  " << c.to_string(got).c_str()
            << "\n  want: " << c.to_string(want).c_str();
    }
}

TEST(SeriesTest, TaylorCompositeAndRemovableSingularities)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr x0 = c.zero();

    struct Case {
        const char *f;
        int order;
        const char *expected;
    };
    const Case cases[] = {
        {"exp(sin(x))", 4, "1 + x + 1/2*x^2 - 1/8*x^4"},
        {"log(cos(x))", 5, "-1/2*x^2 - 1/12*x^4"},
        {"sin(x)/x", 4, "1 - 1/6*x^2 + 1/120*x^4"},
        {"(1 - cos(x))/x^2", 4, "1/2 - 1/24*x^2 + 1/720*x^4"},
        {"(exp(x) - 1 - x)/x^2", 3, "1/2 + 1/6*x + 1/24*x^2 + 1/120*x^3"},
        {"(tan(x) - sin(x))/x^3", 3, "1/2 + 1/8*x^2"},
    };

    for (const auto &tc : cases) {
        const Expr f = parseExpr(c, tc.f);
        const Expr want = parseExpr(c, tc.expected);
        const Expr got = keel::cas::detail::expr_or_null(taylor(c, f, x, x0, tc.order));
        ASSERT_FALSE(got.is_null()) << "failed on " << tc.f;
        EXPECT_TRUE(exprEq(c, got, want))
            << "f = " << tc.f << "\n  got:  " << c.to_string(got).c_str()
            << "\n  want: " << c.to_string(want).c_str();
    }
}

TEST(SeriesTest, TaylorNonZeroAndSymbolicPoints)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr a = c.symbol("a");

    // log(x) around x0 = 1
    {
        const Expr f = parseExpr(c, "log(x)");
        const Expr got = keel::cas::detail::expr_or_null(taylor(c, f, x, c.one(), 3));
        const Expr want =
            parseExpr(c, "(x - 1) - 1/2*(x - 1)^2 + 1/3*(x - 1)^3");
        ASSERT_FALSE(got.is_null());
        EXPECT_TRUE(exprEq(c, got, want)) << "got: " << c.to_string(got).c_str();
    }

    // 1/x around x0 = 2
    {
        const Expr f = parseExpr(c, "1/x");
        const Expr got = keel::cas::detail::expr_or_null(taylor(c, f, x, c.number(keel::i64{2}), 3));
        const Expr want =
            parseExpr(c, "1/2 - 1/4*(x - 2) + 1/8*(x - 2)^2 - 1/16*(x - 2)^3");
        ASSERT_FALSE(got.is_null());
        EXPECT_TRUE(exprEq(c, got, want)) << "got: " << c.to_string(got).c_str();
    }

    // x^3 around symbolic x0 = a
    {
        const Expr f = parseExpr(c, "x^3");
        const Expr got = keel::cas::detail::expr_or_null(taylor(c, f, x, a, 3));
        const Expr want =
            parseExpr(c, "a^3 + 3*a^2*(x - a) + 3*a*(x - a)^2 + (x - a)^3");
        ASSERT_FALSE(got.is_null());
        EXPECT_TRUE(exprEq(c, got, want)) << "got: " << c.to_string(got).c_str();
    }
}

TEST(SeriesTest, LaurentPolesAndMeromorphicCancellation)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr x0 = c.zero();

    // cot(x) = cos(x)/sin(x) = 1/x - 1/3*x - 1/45*x^3 + O(x^4)
    {
        const Expr f = parseExpr(c, "cos(x)/sin(x)");
        const Expr got = keel::cas::detail::expr_or_null(laurent(c, f, x, x0, 3));
        const Expr want = parseExpr(c, "1/x - 1/3*x - 1/45*x^3");
        ASSERT_FALSE(got.is_null());
        EXPECT_TRUE(exprEq(c, c.mul({got, x}), c.mul({want, x})))
            << "got: " << c.to_string(got).c_str();
    }

    // (exp(x) - 1)/x^3 = 1/x^2 + 1/(2*x) + 1/6 + 1/24*x + O(x^2)
    {
        const Expr f = parseExpr(c, "(exp(x) - 1)/x^3");
        const Expr got = keel::cas::detail::expr_or_null(laurent(c, f, x, x0, 1));
        const Expr want = parseExpr(c, "1/x^2 + 1/2*1/x + 1/6 + 1/24*x");
        ASSERT_FALSE(got.is_null());
        const Expr x2 = c.pow(x, c.number(keel::i64{2}));
        EXPECT_TRUE(exprEq(c, c.mul({got, x2}), c.mul({want, x2})))
            << "got: " << c.to_string(got).c_str();
    }
}

TEST(SeriesTest, LimitFixedVectors)
{
    Ctx c;
    const Expr x = c.symbol("x");

    struct Case {
        const char *f;
        const char *x0;
        const char *expected;
    };
    const Case cases[] = {
        {"sin(x)/x", "0", "1"},
        {"(1 - cos(x))/x^2", "0", "1/2"},
        {"(tan(x) - sin(x))/x^3", "0", "1/2"},
        {"(exp(x) - 1 - x - 1/2*x^2)/x^3", "0", "1/6"},
        {"(log(1 + x) - x)/x^2", "0", "-1/2"},
        {"(sqrt(1 + x) - 1)/x", "0", "1/2"},
        {"(x^3 - 1)/(x - 1)", "1", "3"},
        {"(x^3 - a^3)/(x - a)", "a", "3*a^2"},
        {"1/sin(x) - 1/x", "0", "0"},
        {"1/x^2 - 1/sin(x)^2", "0", "-1/3"},
        {"(asin(x) - x)/x^3", "0", "1/6"},
        {"(atan(x) - x)/x^3", "0", "-1/3"},
        {"x*log(x)", "0", "0"},
        {"x^2*log(x)", "0", "0"},
    };

    for (const auto &tc : cases) {
        const Expr f = parseExpr(c, tc.f);
        const Expr x0 = parseExpr(c, tc.x0);
        const Expr want = parseExpr(c, tc.expected);
        const LimitResult r = limit(c, f, x, x0);
        ASSERT_EQ(r.status, keel::cas::CasStatus::Proved)
            << "failed on " << tc.f << " (" << r.reason.c_str() << ")";
        EXPECT_TRUE(exprEq(c, r.value, want))
            << "f = " << tc.f << " at x0 = " << tc.x0
            << "\n  got:  " << c.to_string(r.value).c_str()
            << "\n  want: " << c.to_string(want).c_str();
    }
}

TEST(SeriesTest, LimitDetectsPoles)
{
    Ctx c;
    const Expr x = c.symbol("x");

    {
        const LimitResult r = limit(c, parseExpr(c, "1/x^3"), x, c.zero());
        EXPECT_EQ(r.status, keel::cas::CasStatus::Divergent);
        EXPECT_EQ(r.pole_order, 3);
    }
    {
        const LimitResult r = limit(c, parseExpr(c, "1/sin(x)^2"), x, c.zero());
        EXPECT_EQ(r.status, keel::cas::CasStatus::Divergent);
        EXPECT_EQ(r.pole_order, 2);
    }
}

TEST(SeriesTest, LimitAtInfinityAndOneSidedVectors)
{
    Ctx c;
    const Expr x = c.symbol("x");

    struct InfCase {
        const char *f;
        const char *x0;
        const char *expected;
    };
    const InfCase infCases[] = {
        {"(3*x^2 + 5*x - 1)/(2*x^2 - 7)", "inf", "3/2"},
        {"(3*x^2 + 5*x - 1)/(2*x^2 - 7)", "-inf", "3/2"},
        {"(x + 1)/(x^2 + 1)", "oo", "0"},
        {"atan(x)", "inf", "1/2*pi"},
        {"atan(x)", "-inf", "-1/2*pi"},
        {"x*(pi/2 - atan(x))", "inf", "1"},
        {"exp(-x)", "inf", "0"},
        {"x^3*exp(-2*x)", "inf", "0"},
        {"exp(2*x)", "-inf", "0"},
        {"tanh(x)", "inf", "1"},
        {"tanh(x)", "-inf", "-1"},
        {"log(x + 1) - log(x + 2)", "inf", "0"},
        {"log(3*x + 1) - log(x + 2)", "inf", "log(3)"},
        {"sin(x)/x", "inf", "0"},
        {"cos(2*x)*exp(-x)", "inf", "0"},
        {"sqrt(x^2 + 2*x) - x", "inf", "1"},
    };

    for (const auto &tc : infCases) {
        const Expr f = parseExpr(c, tc.f);
        const Expr x0 = parseExpr(c, tc.x0);
        const Expr want = parseExpr(c, tc.expected);
        const LimitResult r = limit(c, f, x, x0);
        ASSERT_EQ(r.status, keel::cas::CasStatus::Proved)
            << "failed on " << tc.f << " at " << tc.x0 << " (" << r.reason.c_str() << ")";
        EXPECT_TRUE(exprEq(c, c.simplify(r.value), c.simplify(want)))
            << "f = " << tc.f << " at x0 = " << tc.x0
            << "\n  got:  " << c.to_string(r.value).c_str()
            << "\n  want: " << c.to_string(want).c_str();
    }

    // One-sided limits at branch points and finite points
    {
        const LimitResult r = limit_one_sided(c, parseExpr(c, "sqrt(x)"), x, c.zero(), +1);
        ASSERT_EQ(r.status, keel::cas::CasStatus::Proved) << r.reason.c_str();
        EXPECT_EQ(r.value, c.zero());
    }
    {
        const LimitResult r =
            limit_one_sided(c, parseExpr(c, "sqrt(1 - x)"), x, c.one(), -1);
        ASSERT_EQ(r.status, keel::cas::CasStatus::Proved) << r.reason.c_str();
        EXPECT_EQ(r.value, c.zero());
    }
    {
        const LimitResult r =
            limit_one_sided(c, parseExpr(c, "x*log(x)"), x, c.zero(), +1);
        ASSERT_EQ(r.status, keel::cas::CasStatus::Proved) << r.reason.c_str();
        EXPECT_EQ(r.value, c.zero());
    }
    // Divergent polynomial at +inf
    {
        const LimitResult r = limit_at_infinity(c, parseExpr(c, "x^2 + 1"), x, +1);
        EXPECT_EQ(r.status, keel::cas::CasStatus::Divergent);
    }
}

// ============================================================================
// Layer 2: Property Tests
// ============================================================================

TEST(SeriesTest, PropertyPolynomialExactRecovery)
{
    Ctx c;
    const Expr x = c.symbol("x");
    std::mt19937 rng(0x5E21E501u);
    std::uniform_int_distribution<int> coeffDist(-20, 20);
    std::uniform_int_distribution<int> ptDist(-5, 5);

    for (int iter = 0; iter < 200; ++iter) {
        std::vector<Expr> terms;
        for (int d = 0; d <= 5; ++d) {
            const int k = coeffDist(rng);
            if (k != 0) {
                terms.push_back(c.mul({c.number(static_cast<keel::i64>(k)),
                                       c.pow(x, c.number(static_cast<keel::i64>(d)))}));
            }
        }
        const Expr poly = terms.empty() ? c.zero() : c.add(terms);
        const Expr x0 = c.number(static_cast<keel::i64>(ptDist(rng)));
        const Expr t = keel::cas::detail::expr_or_null(taylor(c, poly, x, x0, 5));
        ASSERT_FALSE(t.is_null());
        EXPECT_TRUE(exprEq(c, t, poly))
            << "iter " << iter << ": poly=" << c.to_string(poly).c_str()
            << ", x0=" << c.to_string(x0).c_str() << ", taylor=" << c.to_string(t).c_str();
    }
}

TEST(SeriesTest, PropertyDerivativeCommutesWithTaylor)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr x0 = c.zero();

    const char *funcs[] = {
        "sin(x)*exp(x)",
        "cos(x)/(1 + x)",
        "log(1 + x)*sin(x)",
        "sqrt(1 + x)*exp(-x)",
        "atan(x) + sinh(x)",
    };

    for (const char *src : funcs) {
        const Expr f = parseExpr(c, src);
        const Expr df = c.diff(f, x);
        // d/dx(T_5(f)) == T_4(f')
        const Expr t5 = keel::cas::detail::expr_or_null(taylor(c, f, x, x0, 5));
        const Expr t4_df = keel::cas::detail::expr_or_null(taylor(c, df, x, x0, 4));
        ASSERT_FALSE(t5.is_null());
        ASSERT_FALSE(t4_df.is_null());
        const Expr dt5 = c.diff(t5, x);
        EXPECT_TRUE(exprEq(c, dt5, t4_df))
            << "f = " << src << "\n  d(T5)/dx: " << c.to_string(dt5).c_str()
            << "\n  T4(df):   " << c.to_string(t4_df).c_str();
    }
}

TEST(SeriesTest, PropertyNumericalApproximation)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr x0 = c.zero();

    const char *funcs[] = {
        "sin(x) + cos(2*x)",
        "exp(x)/(1 + x^2)",
        "log(1 + x)*sqrt(1 + x)",
        "atan(x)*cosh(x)",
    };

    const double h = 0.05; // |h|^6 ~ 1.5e-8
    for (const char *src : funcs) {
        const Expr f = parseExpr(c, src);
        const Expr t5 = keel::cas::detail::expr_or_null(taylor(c, f, x, x0, 5));
        ASSERT_FALSE(t5.is_null());
        double exactVal = 0.0, approxVal = 0.0;
        ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, f, {{"x", h}}, exactVal));
        ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, t5, {{"x", h}}, approxVal));
        EXPECT_NEAR(exactVal, approxVal, 1e-6) << "f = " << src;
    }
}

// ============================================================================
// Layer 3: Boundary Tests
// ============================================================================

TEST(SeriesTest, BoundaryCases)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // order = 0 returns f(x0); negative order returns null Expr
    EXPECT_EQ(keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "exp(x)"), x, c.zero(), 0)), c.one());
    EXPECT_TRUE(keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "exp(x)"), x, c.zero(), -1)).is_null());

    // Pole at x0: taylor returns null, laurent succeeds
    const Expr invX = parseExpr(c, "1/x");
    EXPECT_TRUE(keel::cas::detail::expr_or_null(taylor(c, invX, x, c.zero(), 4)).is_null());
    EXPECT_FALSE(keel::cas::detail::expr_or_null(laurent(c, invX, x, c.zero(), 4)).is_null());

    // Branch point at x0 = 0: log(x) and sqrt(x) return null cleanly
    EXPECT_TRUE(keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "log(x)"), x, c.zero(), 4)).is_null());
    EXPECT_TRUE(keel::cas::detail::expr_or_null(laurent(c, parseExpr(c, "sqrt(x)"), x, c.zero(), 4)).is_null());

    // Expression independent of x
    const Expr constExpr = parseExpr(c, "a^2 + 3");
    EXPECT_TRUE(exprEq(c, keel::cas::detail::expr_or_null(taylor(c, constExpr, x, c.zero(), 5)), constExpr));
    const LimitResult lr = limit(c, constExpr, x, c.zero());
    EXPECT_EQ(lr.status, keel::cas::CasStatus::Proved);
    EXPECT_TRUE(exprEq(c, lr.value, constExpr));
}

TEST(SeriesTest, SpecialFunctionsTaylorAndLimits)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Taylor series of erf, erfi, Si, FresnelS, FresnelC around x0 = 0
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "erf(x)"), x, c.zero(), 5)),
        parseExpr(c, "(2*x - 2/3*x^3 + 1/5*x^5)*pi^(-1/2)")));
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "erfc(x)"), x, c.zero(), 5)),
        parseExpr(c, "1 - (2*x - 2/3*x^3 + 1/5*x^5)*pi^(-1/2)")));
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "erfi(x)"), x, c.zero(), 5)),
        parseExpr(c, "(2*x + 2/3*x^3 + 1/5*x^5)*pi^(-1/2)")));
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "Si(x)"), x, c.zero(), 5)),
        parseExpr(c, "x - 1/18*x^3 + 1/600*x^5")));
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "FresnelC(x)"), x, c.zero(), 5)),
        parseExpr(c, "x - 1/40*pi^2*x^5")));
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "FresnelS(x)"), x, c.zero(), 7)),
        parseExpr(c, "1/6*pi*x^3 - 1/336*pi^3*x^7")));

    // 2. Taylor series of Ei, Ci around x0 = 1 and li around x0 = 2
    const Expr tEi = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "Ei(x)"), x, c.one(), 2));
    ASSERT_FALSE(tEi.is_null());
    EXPECT_TRUE(exprEq(c, tEi, parseExpr(c, "Ei(1) + exp(1)*(x - 1)")));

    const Expr tCi = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "Ci(x)"), x, c.one(), 2));
    ASSERT_FALSE(tCi.is_null());
    EXPECT_TRUE(exprEq(
        c, tCi,
        parseExpr(c, "Ci(1) + cos(1)*(x - 1) - 1/2*(cos(1) + sin(1))*(x - 1)^2")));

    const Expr tLi = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "li(x)"), x, c.number(keel::i64{2}), 1));
    ASSERT_FALSE(tLi.is_null());
    EXPECT_TRUE(exprEq(c, tLi, parseExpr(c, "li(2) + (x - 2)/log(2)")));

    // 3. Asymptotic limits at +/- infinity
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "erf(x)"), x, +1).value, c.one());
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "erf(x)"), x, -1).value,
              c.number(keel::i64{-1}));
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "erfc(x)"), x, +1).value, c.zero());
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "erfc(x)"), x, -1).value,
              c.number(keel::i64{2}));
    EXPECT_TRUE(exprEq(c, limit_at_infinity(c, parseExpr(c, "Si(x)"), x, +1).value,
                       parseExpr(c, "1/2*pi")));
    EXPECT_TRUE(exprEq(c, limit_at_infinity(c, parseExpr(c, "Si(x)"), x, -1).value,
                       parseExpr(c, "-1/2*pi")));
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "Ci(x)"), x, +1).value, c.zero());
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "Ei(x)"), x, -1).value, c.zero());
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "Ei(x)"), x, +1).status,
              keel::cas::CasStatus::Divergent);
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "erfi(x)"), x, +1).status,
              keel::cas::CasStatus::Divergent);
    EXPECT_TRUE(exprEq(
        c, limit_at_infinity(c, parseExpr(c, "FresnelS(x)"), x, +1).value,
        parseExpr(c, "1/2")));
    EXPECT_TRUE(exprEq(
        c, limit_at_infinity(c, parseExpr(c, "FresnelC(x)"), x, -1).value,
        parseExpr(c, "-1/2")));

    // 3. Dilogarithm Taylor series and asymptotic limits
    const Expr tDilog = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "dilog(x)"), x, c.zero(), 4));
    EXPECT_TRUE(
        exprEq(c, tDilog, parseExpr(c, "x + 1/4*x^2 + 1/9*x^3 + 1/16*x^4")));
    EXPECT_EQ(limit_at_infinity(c, parseExpr(c, "dilog(-x)"), x, +1).status,
              keel::cas::CasStatus::Divergent);
    EXPECT_TRUE(exprEq(
        c,
        limit_at_infinity(c, parseExpr(c, "dilog(-x) + 1/2*log(x)^2"), x, +1)
            .value,
        parseExpr(c, "-1/6*pi^2")));
}

TEST(SeriesTest, SymbolicResiduesAndResidueSumTheorem)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Simple and higher-order rational and transcendental poles
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "1/x"), x, c.zero())), c.one());
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "1/x^2"), x, c.zero())), c.zero());
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "exp(x)/x^3"), x, c.zero())),
              parseExpr(c, "1/2"));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "sin(x)/x^4"), x, c.zero())),
              parseExpr(c, "-1/6"));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "1/sin(x)"), x, c.zero())), c.one());
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "cot(x)"), x, c.zero())), c.one());
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "cot(x)/x^2"), x, c.zero())),
              parseExpr(c, "-1/3"));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "1/(x*(x - 1)^2)"), x, c.one())),
              c.number(keel::i64{-1}));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "(2*x + 3)/((x - 1)*(x + 2))"), x,
                      c.one())),
              parseExpr(c, "5/3"));
    // Analytic point -> residue 0
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "sin(x)/x"), x, c.zero())), c.zero());

    // Symbolic pole parameter z0 = a
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "exp(x)/(x - a)^2"), x, c.symbol("a"))),
        parseExpr(c, "exp(a)")));

    // 2. Residue at infinity and Cauchy global residue theorem:
    //    For f(x) = (3*x^2 + 2*x + 1)/((x - 1)*(x + 2)*(x - 3)),
    //    Res(f, 1) + Res(f, -2) + Res(f, 3) + Res(f, inf) == 0.
    const Expr fRat = parseExpr(c, "(3*x^2 + 2*x + 1)/((x - 1)*(x + 2)*(x - 3))");
    const Expr r1 = keel::cas::detail::expr_or_null(residue(c, fRat, x, c.one()));
    const Expr r2 = keel::cas::detail::expr_or_null(residue(c, fRat, x, c.number(keel::i64{-2})));
    const Expr r3 = keel::cas::detail::expr_or_null(residue(c, fRat, x, c.number(keel::i64{3})));
    const Expr rInf = keel::cas::detail::expr_or_null(residue(c, fRat, x, c.symbol("inf")));
    ASSERT_FALSE(r1.is_null());
    ASSERT_FALSE(r2.is_null());
    ASSERT_FALSE(r3.is_null());
    ASSERT_FALSE(rInf.is_null());
    EXPECT_EQ(rInf, c.number(keel::i64{-3}));
    EXPECT_EQ(c.simplify(c.add({r1, r2, r3, rInf})), c.zero());
}

TEST(SeriesTest, SymbolicSummationFiniteAndInfinite)
{
    Ctx c;
    const Expr k = c.symbol("k");
    const Expr n = c.symbol("n");

    struct SumCase
    {
        const char *f;
        const char *a;
        const char *b;
        const char *expected;
    };
    const SumCase cases[] = {
        // 1. Faulhaber-Bernoulli polynomial sums
        {"1", "1", "n", "n"},
        {"k", "1", "n", "1/2*n*(n + 1)"},
        {"k^2", "1", "n", "1/6*n*(n + 1)*(2*n + 1)"},
        {"k^3", "1", "n", "1/4*n^2*(n + 1)^2"},
        {"k^4", "1", "n", "1/30*n*(n + 1)*(2*n + 1)*(3*n^2 + 3*n - 1)"},
        {"3*k^2 + 3*k + 1", "0", "n", "(n + 1)^3"},

        // 2. Geometric and arithmetico-geometric finite and infinite sums
        {"r^k", "0", "n", "(r^(n + 1) - 1)/(r - 1)"},
        {"k*2^k", "1", "n", "(n - 1)*2^(n + 1) + 2"},
        {"(1/2)^k", "0", "inf", "2"},
        {"(-1/2)^k", "0", "inf", "2/3"},
        {"k*(1/2)^k", "0", "inf", "2"},
        {"k^2*(1/2)^k", "0", "inf", "6"},
        {"k*(1/3)^k", "1", "inf", "3/4"},
        {"exp(-2*k)", "0", "inf", "1/(1 - exp(-2))"},

        // 3. Rational and logarithmic telescoping sums (finite & infinite)
        {"1/(k*(k + 1))", "1", "n", "n/(n + 1)"},
        {"1/(k*(k + 1))", "1", "inf", "1"},
        {"1/(k*(k + 2))", "1", "inf", "3/4"},
        {"1/(k*(k + 1)*(k + 2))", "1", "inf", "1/4"},
        {"(2*k + 1)/(k^2*(k + 1)^2)", "1", "n", "1 - 1/(n + 1)^2"},
        {"(2*k + 1)/(k^2*(k + 1)^2)", "1", "inf", "1"},
        {"log((k + 1)/k)", "1", "n", "log(n + 1)"},

        // 4. Classical Euler-Riemann zeta, Dirichlet eta, Gregory-Leibniz, and factorial series
        {"1/k^2", "1", "inf", "1/6*pi^2"},
        {"1/k^2", "2", "inf", "1/6*pi^2 - 1"},
        {"1/k^4", "1", "inf", "1/90*pi^4"},
        {"1/k^6", "1", "inf", "1/945*pi^6"},
        {"1/(2*k + 1)^2", "0", "inf", "1/8*pi^2"},
        {"1/(2*k + 1)^4", "0", "inf", "1/96*pi^4"},
        {"1/(k^2*(k + 1)^2)", "1", "inf", "1/3*pi^2 - 3"},
        {"(-1)^(k - 1)/k", "1", "inf", "log(2)"},
        {"(-1)^k/k", "1", "inf", "-log(2)"},
        {"(-1)^k/(2*k + 1)", "0", "inf", "1/4*pi"},
        {"(-1)^(k - 1)/k^2", "1", "inf", "1/12*pi^2"},
        {"(-1)^(k - 1)/k^4", "1", "inf", "7/720*pi^4"},
        {"1/factorial(k)", "0", "inf", "exp(1)"},
        {"x^k/factorial(k)", "0", "inf", "exp(x)"},
        {"x^k/factorial(k)", "1", "inf", "exp(x) - 1"},
        {"k*x^k/factorial(k)", "0", "inf", "x*exp(x)"},
        {"k^2*x^k/factorial(k)", "0", "inf", "(x^2 + x)*exp(x)"},
    };

    for (const auto &tc : cases) {
        const Expr f = parseExpr(c, tc.f);
        const Expr a = parseExpr(c, tc.a);
        const Expr b = parseExpr(c, tc.b);
        const Expr expVal = parseExpr(c, tc.expected);
        const SymSumResult r = symsum(c, f, k, a, b);
        ASSERT_TRUE(r.is_proved())
            << "symsum failed for " << tc.f << " on [" << tc.a << ", " << tc.b
            << "]: " << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(expVal)})), c.zero())
            << "for " << tc.f << " on [" << tc.a << ", " << tc.b
            << "]: got " << c.to_string(r.value).c_str() << ", expected "
            << c.to_string(expVal).c_str();

        // When upper bound is symbolic `n`, verify S(5) - S(4) == f(5).
        if (b == n) {
            const Expr s5 = c.subs(r.value, n, c.number(keel::i64{5}));
            const Expr s4 = c.subs(r.value, n, c.number(keel::i64{4}));
            const Expr f5 = c.subs(f, k, c.number(keel::i64{5}));
            EXPECT_EQ(c.simplify(c.add({s5, c.neg(s4), c.neg(f5)})), c.zero())
                << "backward difference S(5) - S(4) != f(5) for " << tc.f;
        }
    }

    // 5. Divergence checks
    EXPECT_EQ(symsum(c, parseExpr(c, "1/k"), k, c.one(), parseExpr(c, "inf")).status,
              keel::cas::CasStatus::Divergent);
    EXPECT_EQ(symsum(c, parseExpr(c, "1/(2*k + 1)"), k, c.zero(), parseExpr(c, "inf")).status,
              keel::cas::CasStatus::Divergent);
    EXPECT_EQ(symsum(c, parseExpr(c, "2^k"), k, c.zero(), parseExpr(c, "inf")).status,
              keel::cas::CasStatus::Divergent);
    EXPECT_EQ(symsum(c, parseExpr(c, "k/(k + 1)"), k, c.one(), parseExpr(c, "inf")).status,
              keel::cas::CasStatus::Divergent);
}

TEST(SeriesTest, PadeApproximantsAndCertificates)
{
    Ctx c;
    const Expr x = c.symbol("x");

    struct PadeCase
    {
        const char *f;
        const char *x0;
        int m;
        int n;
        const char *expected;
    };
    const PadeCase cases[] = {
        // 1. Classical Pade table of exp(x) at x0 = 0
        {"exp(x)", "0", 1, 1, "(1 + 1/2*x)/(1 - 1/2*x)"},
        {"exp(x)", "0", 2, 1, "(1 + 2/3*x + 1/6*x^2)/(1 - 1/3*x)"},
        {"exp(x)", "0", 1, 2, "(1 + 1/3*x)/(1 - 2/3*x + 1/6*x^2)"},
        {"exp(x)", "0", 2, 2,
         "(1 + 1/2*x + 1/12*x^2)/(1 - 1/2*x + 1/12*x^2)"},
        {"exp(x)", "0", 3, 3,
         "(1 + 1/2*x + 1/10*x^2 + 1/120*x^3)/(1 - 1/2*x + 1/10*x^2 - 1/120*x^3)"},

        // 2. Trigonometric, logarithmic, radical, and special functions
        {"sin(x)", "0", 1, 2, "x/(1 + 1/6*x^2)"},
        {"sin(x)", "0", 3, 2, "(x - 7/60*x^3)/(1 + 1/20*x^2)"},
        {"cos(x)", "0", 2, 2, "(1 - 5/12*x^2)/(1 + 1/12*x^2)"},
        {"cos(x)", "0", 2, 4, "(1 - 61/150*x^2)/(1 + 7/75*x^2 + 1/200*x^4)"},
        {"tan(x)", "0", 3, 2, "(x - 1/15*x^3)/(1 - 2/5*x^2)"},
        {"log(1 + x)", "0", 1, 1, "x/(1 + 1/2*x)"},
        {"log(1 + x)", "0", 2, 2, "(x + 1/2*x^2)/(1 + x + 1/6*x^2)"},
        {"(1 + x)^(1/2)", "0", 1, 1, "(1 + 3/4*x)/(1 + 1/4*x)"},
        {"(1 + x)^(1/2)", "0", 2, 2,
         "(1 + 5/4*x + 5/16*x^2)/(1 + 3/4*x + 1/16*x^2)"},
        {"erf(x)", "0", 3, 2,
         "2*pi^(-1/2)*(x - 1/30*x^3)/(1 + 3/10*x^2)"},
        {"dilog(x)", "0", 2, 1, "(x - 7/36*x^2)/(1 - 4/9*x)"},

        // 3. Non-zero expansion point x0 != 0 and symbolic parameters
        {"log(x)", "1", 1, 1, "(x - 1)/(1 + 1/2*(x - 1))"},
        {"exp(x)", "1", 1, 1, "exp(1)*(1 + 1/2*(x - 1))/(1 - 1/2*(x - 1))"},
        {"exp(a*x)", "0", 1, 1, "(1 + 1/2*a*x)/(1 - 1/2*a*x)"},
        {"1/(1 - a*x)", "0", 2, 2, "1/(1 - a*x)"},
    };

    for (const auto &tc : cases) {
        const Expr f = parseExpr(c, tc.f);
        const Expr x0 = parseExpr(c, tc.x0);
        const Expr expVal = parseExpr(c, tc.expected);
        const PadeResult r = pade(c, f, x, x0, tc.m, tc.n);
        ASSERT_TRUE(r.is_proved())
            << "pade[" << tc.m << "/" << tc.n << "] failed for " << tc.f
            << " at " << tc.x0 << ": " << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(expVal)})), c.zero())
            << "for " << tc.f << " [" << tc.m << "/" << tc.n << "]: got "
            << c.to_string(r.value).c_str() << ", expected " << c.to_string(expVal).c_str();
        EXPECT_EQ(
            c.simplify(keel::cas::detail::expr_or_null(taylor(c, c.add({r.value, c.neg(f)}), x, x0,
                              tc.m + tc.n))),
            c.zero());
    }

    // 4. [m/0] reduces to Taylor polynomial, and degenerate/pole cases return Unevaluated
    const PadeResult padeTaylor =
        pade(c, parseExpr(c, "sin(x)"), x, c.zero(), 5, 0);
    ASSERT_TRUE(padeTaylor.is_proved());
    EXPECT_TRUE(exprEq(c, padeTaylor.value,
                       keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "sin(x)"), x, c.zero(), 5))));

    EXPECT_FALSE(pade(c, parseExpr(c, "cos(x)"), x, c.zero(), 1, 1).is_proved());
    EXPECT_FALSE(pade(c, parseExpr(c, "1/x"), x, c.zero(), 1, 1).is_proved());
}

TEST(SeriesTest, MultivariateTaylorExpansion)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    const Expr z = c.symbol("z");

    // 1. 2D and 3D analytic expansions around the origin
    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "exp(x + y)"), {x, y}, {c.zero(), c.zero()}, 2)),
        parseExpr(c, "1 + x + y + 1/2*x^2 + x*y + 1/2*y^2")));

    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "sin(x)*cos(y)"), {x, y}, {c.zero(), c.zero()}, 3)),
        parseExpr(c, "x - 1/6*x^3 - 1/2*x*y^2")));

    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "1/(1 - x - y)"), {x, y}, {c.zero(), c.zero()}, 2)),
        parseExpr(c, "1 + x + y + x^2 + 2*x*y + y^2")));

    EXPECT_TRUE(exprEq(
        c, keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "log(1 + x + y)"), {x, y}, {c.zero(), c.zero()}, 2)),
        parseExpr(c, "x + y - 1/2*x^2 - x*y - 1/2*y^2")));

    EXPECT_TRUE(exprEq(
        c,
        keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "(1 + x + y^2)^(1/2)"), {x, y},
                {c.zero(), c.zero()}, 2)),
        parseExpr(c, "1 + 1/2*x - 1/8*x^2 + 1/2*y^2")));

    EXPECT_TRUE(exprEq(
        c,
        keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "exp(x)*sin(y + z)"), {x, y, z},
                {c.zero(), c.zero(), c.zero()}, 2)),
        parseExpr(c, "y + z + x*y + x*z")));

    // 2. Non-zero expansion point (x0, y0) = (1, 2)
    const Expr mtShift = keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "x^2*y + y^2"), {x, y},
                                 {c.one(), c.number(keel::i64{2})}, 2));
    ASSERT_FALSE(mtShift.is_null());
    EXPECT_TRUE(exprEq(
        c, mtShift,
        parseExpr(
            c,
            "6 + 4*(x - 1) + 5*(y - 2) + 2*(x - 1)^2 + 2*(x - 1)*(y - 2) + (y - 2)^2")));

    // 3. Removable homogeneous singularity cancellation
    const Expr mtRem = keel::cas::detail::expr_or_null(mtaylor(
        c, parseExpr(c, "(sin(x + y) - (x + y))/(x + y)^3"), {x, y},
        {c.zero(), c.zero()}, 2));
    ASSERT_FALSE(mtRem.is_null());
    EXPECT_TRUE(exprEq(
        c, mtRem, parseExpr(c, "-1/6 + 1/120*x^2 + 1/60*x*y + 1/120*y^2")));

    // 4. Non-analytic / pole rejection at (0, 0)
    EXPECT_TRUE(
        keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "1/(x + y)"), {x, y}, {c.zero(), c.zero()}, 2))
            .is_null());
    EXPECT_TRUE(
        keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "x*y/(x^2 + y^2)"), {x, y},
                {c.zero(), c.zero()}, 2))
            .is_null());
    EXPECT_TRUE(
        keel::cas::detail::expr_or_null(mtaylor(c, parseExpr(c, "x^2/(x + y)"), {x, y}, {c.zero(), c.zero()}, 0))
            .is_null());
}

TEST(SeriesTest, PropertyPadeAndMultivariateTaylor)
{
    std::mt19937_64 rng(0x5A17E55EEDULL);
    std::uniform_int_distribution<keel::i64> coefDist(-4, 4);

    // 1. Pade [2/2] exactly recovers any rational function P(x)/Q(x) with
    //    deg(P) <= 2, deg(Q) <= 2, Q(0) = 1.
    for (int iter = 0; iter < 50; ++iter) {
        Ctx c;
        const Expr x = c.symbol("x");
        const Expr p0 = c.number(coefDist(rng));
        const Expr p1 = c.number(coefDist(rng));
        const Expr p2 = c.number(coefDist(rng));
        const Expr q1 = c.number(coefDist(rng));
        const Expr q2 = c.number(coefDist(rng));
        const Expr P = c.add(
            {p0, c.mul({p1, x}), c.mul({p2, c.pow(x, c.number(keel::i64{2}))})});
        const Expr Q = c.add(
            {c.one(), c.mul({q1, x}),
             c.mul({q2, c.pow(x, c.number(keel::i64{2}))})});
        const Expr rat = c.div(P, Q);
        const PadeResult r = pade(c, rat, x, c.zero(), 2, 2);
        ASSERT_TRUE(r.is_proved()) << "iter " << iter << ": " << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(rat)})), c.zero());
    }

    // 2. Multivariate Taylor commutes with partial differentiation:
    //    d/dx keel::cas::detail::expr_or_null(mtaylor(f, 3)) == keel::cas::detail::expr_or_null(mtaylor(df/dx, 2)) and
    //    d/dy keel::cas::detail::expr_or_null(mtaylor(f, 3)) == keel::cas::detail::expr_or_null(mtaylor(df/dy, 2)).
    {
        Ctx c;
        const Expr x = c.symbol("x");
        const Expr y = c.symbol("y");
        const Expr f = parseExpr(c, "exp(x + 2*y)*cos(x - y)");
        const Expr mt3 = keel::cas::detail::expr_or_null(mtaylor(c, f, {x, y}, {c.zero(), c.zero()}, 3));
        ASSERT_FALSE(mt3.is_null());
        const Expr dMtDx = c.expand(c.diff(mt3, x));
        const Expr dMtDy = c.expand(c.diff(mt3, y));
        const Expr mtDfDx =
            c.expand(keel::cas::detail::expr_or_null(mtaylor(c, c.diff(f, x), {x, y}, {c.zero(), c.zero()}, 2)));
        const Expr mtDfDy =
            c.expand(keel::cas::detail::expr_or_null(mtaylor(c, c.diff(f, y), {x, y}, {c.zero(), c.zero()}, 2)));
        EXPECT_EQ(dMtDx, mtDfDx);
        EXPECT_EQ(dMtDy, mtDfDy);
    }
}

TEST(SeriesTest, GammaDigammaLaurentResidueAndPolygammaSymsum)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr k = c.symbol("k");
    const Expr n = c.symbol("n");

    // 1. Taylor/Laurent expansions and residues of gamma, lgamma, digamma
    const Expr tLg = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "lgamma(1 + x)"), x, c.zero(), 2));
    ASSERT_FALSE(tLg.is_null());
    EXPECT_TRUE(exprEq(c, tLg, parseExpr(c, "-euler_gamma*x + pi^2/12*x^2")));

    const Expr tGam = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "gamma(1 + x)"), x, c.zero(), 2));
    ASSERT_FALSE(tGam.is_null());
    EXPECT_TRUE(exprEq(
        c, tGam,
        parseExpr(c, "1 - euler_gamma*x + (1/2*euler_gamma^2 + pi^2/12)*x^2")));

    const Expr lGam0 = keel::cas::detail::expr_or_null(laurent(c, parseExpr(c, "gamma(x)"), x, c.zero(), 1));
    ASSERT_FALSE(lGam0.is_null());
    EXPECT_TRUE(exprEq(
        c, lGam0,
        parseExpr(c, "1/x - euler_gamma + (1/2*euler_gamma^2 + pi^2/12)*x")));

    const Expr lPsi0 = keel::cas::detail::expr_or_null(laurent(c, parseExpr(c, "digamma(x)"), x, c.zero(), 1));
    ASSERT_FALSE(lPsi0.is_null());
    EXPECT_TRUE(
        exprEq(c, lPsi0, parseExpr(c, "-1/x - euler_gamma + pi^2/6*x")));

    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "gamma(x)"), x, c.zero())), c.one());
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "gamma(x)"), x, c.number(-1))),
              c.number(-1));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "gamma(x)"), x, c.number(-2))),
              c.number(Rational(1, BigInt(2))));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "gamma(x)"), x, c.number(-3))),
              c.number(Rational(-1, BigInt(6))));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "digamma(x)"), x, c.number(-2))),
              c.number(-1));

    const LimitResult limGam =
        limit(c, parseExpr(c, "(gamma(1 + x) - 1)/x"), x, c.zero());
    ASSERT_TRUE(limGam.is_proved());
    EXPECT_EQ(limGam.value, parseExpr(c, "-euler_gamma"));

    // 2. Closed-form finite rational sums via digamma and trigamma
    const SymSumResult sHarm =
        symsum(c, parseExpr(c, "1/k"), k, c.one(), n);
    ASSERT_TRUE(sHarm.is_proved()) << sHarm.reason.c_str();
    EXPECT_TRUE(
        exprEq(c, sHarm.value, parseExpr(c, "digamma(n + 1) + euler_gamma")));

    const SymSumResult sSq =
        symsum(c, parseExpr(c, "1/k^2"), k, c.one(), n);
    ASSERT_TRUE(sSq.is_proved()) << sSq.reason.c_str();
    EXPECT_TRUE(
        exprEq(c, sSq.value, parseExpr(c, "pi^2/6 - trigamma(n + 1)")));

    const SymSumResult sOdd =
        symsum(c, parseExpr(c, "1/(2*k - 1)"), k, c.one(), n);
    ASSERT_TRUE(sOdd.is_proved()) << sOdd.reason.c_str();
    EXPECT_TRUE(exprEq(
        c, sOdd.value,
        parseExpr(c, "1/2*digamma(n + 1/2) + 1/2*euler_gamma + log(2)")));

    // 3. Maclaurin series of Bessel J_0, J_1, I_0 and Airy Ai
    const Expr tJ0 = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "besselj(0, x)"), x, c.zero(), 4));
    ASSERT_FALSE(tJ0.is_null());
    EXPECT_TRUE(exprEq(c, tJ0, parseExpr(c, "1 - 1/4*x^2 + 1/64*x^4")));

    const Expr tJ1 = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "besselj(1, x)"), x, c.zero(), 5));
    ASSERT_FALSE(tJ1.is_null());
    EXPECT_TRUE(
        exprEq(c, tJ1, parseExpr(c, "1/2*x - 1/16*x^3 + 1/384*x^5")));

    const Expr tI0 = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "besseli(0, x)"), x, c.zero(), 4));
    ASSERT_FALSE(tI0.is_null());
    EXPECT_TRUE(exprEq(c, tI0, parseExpr(c, "1 + 1/4*x^2 + 1/64*x^4")));
}

TEST(SeriesTest, EllipticIntegralMaclaurinSeries)
{
    Ctx c;
    const Expr x = c.symbol("x");

    const Expr tK = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "ellipticK(x)"), x, c.zero(), 3));
    ASSERT_FALSE(tK.is_null());
    EXPECT_TRUE(exprEq(
        c, tK,
        parseExpr(c, "1/2*pi + 1/8*pi*x + 9/128*pi*x^2 + 25/512*pi*x^3")));

    const Expr tE = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "ellipticE(x)"), x, c.zero(), 3));
    ASSERT_FALSE(tE.is_null());
    EXPECT_TRUE(exprEq(
        c, tE,
        parseExpr(c, "1/2*pi - 1/8*pi*x - 3/128*pi*x^2 - 5/512*pi*x^3")));

    const Expr tF =
        keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "ellipticF(x, m)"), x, c.zero(), 5));
    ASSERT_FALSE(tF.is_null());
    EXPECT_TRUE(exprEq(
        c, tF,
        parseExpr(c, "x + 1/6*m*x^3 + (3/40*m^2 - 1/30*m)*x^5")));

    const Expr tEInc =
        keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "ellipticEInc(x, m)"), x, c.zero(), 5));
    ASSERT_FALSE(tEInc.is_null());
    EXPECT_TRUE(exprEq(
        c, tEInc,
        parseExpr(c, "x - 1/6*m*x^3 - (1/40*m^2 - 1/30*m)*x^5")));

    const Expr tPi =
        keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "ellipticPi(a*x, b*x)"), x, c.zero(), 2));
    ASSERT_FALSE(tPi.is_null());
    EXPECT_TRUE(exprEq(
        c, tPi,
        parseExpr(
            c, "1/2*pi + (1/4*a + 1/8*b)*pi*x + (3/16*a^2 + 3/32*a*b + 9/128*b^2)*pi*x^2")));
}

TEST(SeriesTest, ZetaPolylogSeriesAndInfiniteSums)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr k = c.symbol("k");
    const Expr z = c.symbol("z");

    // 1. Laurent expansion of zeta(s) at s = 1:
    //    zeta(1 + x) = 1/x + euler_gamma + O(x)
    const Expr lZeta = keel::cas::detail::expr_or_null(laurent(c, parseExpr(c, "zeta(1 + x)"), x, c.zero(), 0));
    ASSERT_FALSE(lZeta.is_null());
    EXPECT_TRUE(exprEq(c, lZeta, parseExpr(c, "x^(-1) + euler_gamma")));
    EXPECT_EQ(keel::cas::detail::expr_or_null(residue(c, parseExpr(c, "zeta(x)"), x, c.one())), c.one());

    // 2. Maclaurin expansion of polylog(3, x)
    const Expr tLi3 = keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "polylog(3, x)"), x, c.zero(), 4));
    ASSERT_FALSE(tLi3.is_null());
    EXPECT_TRUE(exprEq(
        c, tLi3, parseExpr(c, "x + 1/8*x^2 + 1/27*x^3 + 1/64*x^4")));

    // 3. Infinite p-series and polylogarithm series in symsum
    EXPECT_EQ(
        symsum(c, parseExpr(c, "k^(-3)"), k, c.one(), c.symbol("inf")).value,
        parseExpr(c, "zeta(3)"));
    EXPECT_EQ(symsum(c, parseExpr(c, "(-1)^(k - 1)*k^(-3)"), k, c.one(),
                     c.symbol("inf"))
                  .value,
              c.simplify(parseExpr(c, "3/4*zeta(3)")));
    EXPECT_EQ(symsum(c, parseExpr(c, "z^k*k^(-3)"), k, c.one(),
                     c.symbol("inf"))
                  .value,
              parseExpr(c, "polylog(3, z)"));
    EXPECT_EQ(symsum(c, parseExpr(c, "2^(-k)*k^(-2)"), k, c.one(),
                     c.symbol("inf"))
                  .value,
              c.simplify(parseExpr(c, "1/12*pi^2 - 1/2*log(2)^2")));

    // 4. Maclaurin series of hypergeom0F1, hypergeom1F1, hypergeom2F1
    const Expr t0F1 =
        keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "hypergeom0F1(2, x)"), x, c.zero(), 3));
    ASSERT_FALSE(t0F1.is_null());
    EXPECT_TRUE(exprEq(c, t0F1, parseExpr(c, "1 + 1/2*x + 1/12*x^2 + 1/144*x^3")));

    const Expr t1F1 =
        keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "hypergeom1F1(2, 3, x)"), x, c.zero(), 3));
    ASSERT_FALSE(t1F1.is_null());
    EXPECT_TRUE(exprEq(c, t1F1, parseExpr(c, "1 + 2/3*x + 1/4*x^2 + 1/15*x^3")));

    const Expr t2F1 =
        keel::cas::detail::expr_or_null(taylor(c, parseExpr(c, "hypergeom2F1(1, 2, 3, x)"), x, c.zero(), 3));
    ASSERT_FALSE(t2F1.is_null());
    EXPECT_TRUE(exprEq(c, t2F1, parseExpr(c, "1 + 2/3*x + 1/2*x^2 + 2/5*x^3")));
}

TEST(SeriesTest, FiniteDiffStirlingAndEulerMaclaurin)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr k = c.symbol("k");
    const Expr n = c.symbol("n");
    const Expr h = c.symbol("h");

    // 1. Forward finite differences Delta^m_h f(x) and Newton-Stirling identity:
    //    Delta^m x^n |_{x=0} = m! * S(n, m)
    EXPECT_EQ(c.expand(keel::cas::detail::expr_or_null(finite_diff(c, parseExpr(c, "x^3"), x, 1))),
              c.expand(parseExpr(c, "3*x^2 + 3*x + 1")));
    EXPECT_EQ(c.expand(keel::cas::detail::expr_or_null(finite_diff(c, parseExpr(c, "x^3"), x, 2))),
              c.expand(parseExpr(c, "6*x + 6")));
    EXPECT_EQ(c.expand(keel::cas::detail::expr_or_null(finite_diff(c, parseExpr(c, "x^3"), x, 3))),
              c.number(6));
    EXPECT_EQ(c.expand(keel::cas::detail::expr_or_null(finite_diff(c, parseExpr(c, "x^3"), x, 4))),
              c.zero());
    EXPECT_EQ(c.expand(keel::cas::detail::expr_or_null(finite_diff(c, parseExpr(c, "x^2"), x, 1, h))),
              c.expand(parseExpr(c, "2*h*x + h^2")));

    for (int m = 0; m <= 5; ++m) {
        const Expr dmAt0 = c.subs(
            keel::cas::detail::expr_or_null(finite_diff(c, parseExpr(c, "x^5"), x, static_cast<keel::usize>(m))),
            x, c.zero());
        keel::i64 factM = 1;
        for (int j = 2; j <= m; ++j)
            factM *= j;
        const Expr s2 =
            c.simplify(c.func("stirlingS2", {c.number(5), c.number(m)}));
        EXPECT_EQ(c.simplify(dmAt0), c.simplify(c.mul({c.number(factM), s2})));
    }

    // 2. Euler-Maclaurin summation:
    //    (a) Exact recovery of Faulhaber polynomial sums when order > deg(f)
    const EulerMaclaurinResult emK2 =
        keel::cas::detail::euler_maclaurin_or_default(euler_maclaurin(c, parseExpr(c, "k^2"), k, c.one(), n, 4));
    EXPECT_TRUE(emK2.exact_for_poly);
    EXPECT_EQ(c.simplify(c.add({emK2.approximation,
                                c.neg(parseExpr(c, "1/6*n*(n + 1)*(2*n + 1)"))})),
              c.zero());

    const EulerMaclaurinResult emK3 =
        keel::cas::detail::euler_maclaurin_or_default(euler_maclaurin(c, parseExpr(c, "k^3"), k, c.one(), n, 4));
    EXPECT_TRUE(emK3.exact_for_poly);
    EXPECT_EQ(c.simplify(c.add({emK3.approximation,
                                c.neg(parseExpr(c, "1/4*n^2*(n + 1)^2"))})),
              c.zero());

    //    (b) Harmonic numbers H_n = sum_{k=1}^n 1/k asymptotic correction terms
    const EulerMaclaurinResult emHarm =
        keel::cas::detail::euler_maclaurin_or_default(euler_maclaurin(c, parseExpr(c, "k^(-1)"), k, c.one(), n, 4));
    EXPECT_FALSE(emHarm.exact_for_poly);
    EXPECT_EQ(c.simplify(emHarm.integral_term), parseExpr(c, "log(n)"));
    EXPECT_EQ(c.simplify(emHarm.endpoint_term),
              c.simplify(parseExpr(c, "1/2 + 1/(2*n)")));
    EXPECT_EQ(c.simplify(emHarm.bernoulli_terms),
              c.simplify(parseExpr(c, "1/12*(1 - n^(-2)) - 1/120*(1 - n^(-4))")));

    //    (c) Stirling's log-factorial expansion sum_{k=1}^n log(k)
    const EulerMaclaurinResult emStirling =
        keel::cas::detail::euler_maclaurin_or_default(euler_maclaurin(c, parseExpr(c, "log(k)"), k, c.one(), n, 2));
    EXPECT_FALSE(emStirling.exact_for_poly);
    EXPECT_EQ(c.simplify(c.add({emStirling.integral_term,
                                c.neg(parseExpr(c, "n*log(n) - n + 1"))})),
              c.zero());
    EXPECT_EQ(c.simplify(emStirling.endpoint_term),
              c.simplify(parseExpr(c, "1/2*log(n)")));
    EXPECT_EQ(c.simplify(emStirling.bernoulli_terms),
              c.simplify(parseExpr(c, "1/12*(n^(-1) - 1)")));
}

} // namespace
} // namespace keel::cas
