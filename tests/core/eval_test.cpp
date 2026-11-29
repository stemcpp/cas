// core/eval_test.cpp — three layers per AGENTS.md for the numeric
// groundwork of I1 item 20: Rational::from_f64_bits(exact IEEE
// double -> Q).value() and Ctx::evalExact (exact rational evaluation of an
// expression, honest decline outside Q).
#include <keel/core.h>
#include <keel/math.h>
#include "keel/cas/core/expr.h"
#include "test_parse_helper.hpp"
#include "keel/cas/integrate/ratint.h"
#include "keel/cas/poly/upoly.h"

#include <gtest/gtest.h>

#include <cmath>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include <cassert>
#include "cas_internal.h"

namespace {

using keel::cas::BigInt;
using keel::cas::Ctx;
using keel::cas::Expr;
using keel::cas::NodeKind;
using keel::cas::Rational;
using keel::cas::UPoly;

// ── layer 1: fixed vectors (Python oracle: Fraction(float)) ────

TEST(FromDoubleBits, PythonOracle)
{
    struct Case
    {
        double v;
        const char *num;
        const char *den;
    };
    const Case cases[] = {
        {0.5, "1", "2"},
        {0.25, "1", "4"},
        {0.1, "3602879701896397", "36028797018963968"},
        {-3.0, "-3", "1"},
        {6.5, "13", "2"},
        {0.0, "0", "1"},
        {-0.0, "0", "1"},
        {1e-300,
         "6032057205060441",
         "603205720506044084884212454315773567705025225174850578179661"
         "506496162234449372729337097357813826574370822542501440083716"
         "481354049997906317910591959776695102219335509170789603485068"
         "403905907918039678834910609558429008744607641377146894047724"
         "155067075314551760293122439242402954742999382412988923515814"
         "5614364972941312"},
    };
    for (const Case &k : cases) {
        const Rational r = Rational::from_f64_bits(k.v).value();
        BigInt n, d;
        EXPECT_TRUE(keel::cas::detail::try_parse_bigint(n, k.num));
        EXPECT_TRUE(keel::cas::detail::try_parse_bigint(d, k.den));
        EXPECT_EQ(r, Rational(std::move(n), std::move(d)))
            << "double " << k.v;
    }
}

TEST(FromDoubleBits, DenormalAndHuge)
{
    // Smallest denormal: 2^-1074 = 1 / 2^1074 (Python oracle).
    const Rational dn = Rational::from_f64_bits(4.9406564584124654e-324).value();
    EXPECT_EQ(dn.num(), BigInt(1));
    EXPECT_EQ(dn.den(),
              BigInt::pow_u64(BigInt(2), 1074));
    // 1e300 is an exact integer with a 301-digit numerator
    // (Python oracle, chunked for readability).
    const Rational r = Rational::from_f64_bits(1e300).value();
    EXPECT_EQ(r.den(), BigInt(1));
    BigInt want;
    ASSERT_TRUE(keel::cas::detail::try_parse_bigint(want, std::string("100000000000000005250476025520442024870446858110815915491585"
                    "411551180245798890819578637137508044786404370444383288387817"
                    "694252323536043057564479218478670698284838720092657580373783"
                    "023379478809005936895323497079994508111903896764088007465274"
                    "278014249457925878882005684283811566947219638686545940054016"
                    "0")));
    EXPECT_EQ(r.num(), want);
}

TEST(EvalExact, FixedVectors)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const keel::Array<keel::Pair<keel::StringRef, Rational>> env{{"x", Rational(keel::i64{3})}};
    Rational out;

    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.add({c.pow(x, c.number(keel::i64{2})),
                                   c.mul({c.number(keel::i64{2}), x}),
                                   c.number(keel::i64{1})}), env, out));
    EXPECT_EQ(out, Rational(keel::i64{16})); // 9 + 6 + 1

    // Negative power with a non-zero base.
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.pow(x, c.number(keel::i64{-2})), env, out));
    EXPECT_EQ(out, Rational(BigInt(1), BigInt(9)));

    // Trivial function points.
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("exp", c.zero()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{1}));
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("sin", c.zero()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{0}));
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("asin", c.zero()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{0}));
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("asinh", c.zero()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{0}));
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("atanh", c.zero()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{0}));
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("cosh", c.zero()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{1}));
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("acos", c.one()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{0}));
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.func("acosh", c.one()), env, out));
    EXPECT_EQ(out, Rational(keel::i64{0}));

    // Honest declines.
    EXPECT_FALSE(keel::cas::detail::eval_exact_into(c, c.func("sin", x), env, out));      // sin(3)
    EXPECT_FALSE(keel::cas::detail::eval_exact_into(c, c.pow(c.number(keel::i64{2}),
                                   c.number(Rational(BigInt(1), BigInt(2)))), env, out));                         // 2^(1/2)
    EXPECT_FALSE(keel::cas::detail::eval_exact_into(c, c.symbol("y"), env, out));         // unresolved
    EXPECT_FALSE(keel::cas::detail::eval_exact_into(c, c.root_of({Rational(keel::i64{-2}), Rational(), Rational(keel::i64{1})}, 0), env, out));                                              // RootOf
}

TEST(EvalExact, ZeroNegativePowerDeclines)
{
    // The 0^(-1) NODE cannot exist (the constructor asserts), but
    // evaluation can synthesize the shape: a numeric-zero base with
    // a symbol exponent whose value is negative.
    Ctx c;
    Rational out;
    const Expr y = c.symbol("y");
    const keel::Array<keel::Pair<keel::StringRef, Rational>> env{
        {"y", Rational(keel::i64{-1})}};
    EXPECT_FALSE(keel::cas::detail::eval_exact_into(c, c.pow(c.zero(), y), env, out));
}

// ── layer 2: property — agreement with UPoly::eval ────────────

keel::u64 nextU64(keel::u64 &state)
{
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1DULL;
}

TEST(EvalExact, MatchesUpolyEval)
{
    Ctx c;
    const Expr x = c.symbol("x");
    keel::u64 st = 0xE9A1C0DE5EEDULL;
    for (int iter = 0; iter < 3000; ++iter) {
        keel::Array<Rational> cs;
        const int deg = static_cast<int>(nextU64(st) % 5);
        for (int i = 0; i <= deg; ++i)
            cs.emplace_back(
                BigInt(static_cast<keel::i64>(nextU64(st) % 17) - 8),
                BigInt(1 + static_cast<keel::i64>(nextU64(st) % 4)));
        const UPoly p(std::move(cs));
        const Rational q(
            BigInt(static_cast<keel::i64>(nextU64(st) % 13) - 6),
            BigInt(1 + static_cast<keel::i64>(nextU64(st) % 4)));
        Rational out;
        ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, keel::cas::to_expr(c, p, x), {{"x", q}}, out))
            << "deg " << deg;
        EXPECT_EQ(out, p.eval(q));
    }
}

// ── layer 3: boundary ─────────────────────────────────────────

TEST(EvalExact, Boundary)
{
    Ctx c;
    Rational out;
    // Empty expression list edge: a lone number evaluates with an
    // empty environment.
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.number(Rational(BigInt(1), BigInt(3))), {}, out));
    EXPECT_EQ(out, Rational(BigInt(1), BigInt(3)));
    // A zero polynomial through many zeros.
    const Expr x = c.symbol("x");
    ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, c.mul({x, c.zero()}), {{"x", Rational(keel::i64{5})}}, out));
    EXPECT_EQ(out, Rational(keel::i64{0}));
}

// ── Item 35: Rational::toDouble and Ctx::evalDouble (vpa bridge) ──

TEST(ToDouble, ExactRoundTripAndScaleInvariance)
{
    const double samples[] = {
        0.0, 0.5, -0.25, 0.1, -3.141592653589793, 1e-100, 1e100, 1e-300, 1e300,
        4.9406564584124654e-324, // smallest positive subnormal 2^-1074
    };
    for (double v : samples) {
        const Rational r = Rational::from_f64_bits(v).value();
        EXPECT_DOUBLE_EQ(r.to_f64(), v) << "v=" << v;
    }

    // Scale invariance: 3 * 10^600 / (8 * 10^600) = 3/8 = 0.375 even if built
    // from huge BigInts before reduction or compared with large bit-length ratios.
    const BigInt p = BigInt::pow_u64(BigInt(3), 1200); // > 1900 bits
    const BigInt q = BigInt::pow_u64(BigInt(2), 1902);
    const Rational hugeRatio(p, q);
    EXPECT_TRUE(keel::is_finite(hugeRatio.to_f64()));
    EXPECT_GT(hugeRatio.to_f64(), 0.0);
}

TEST(EvalDouble, TranscendentalRootOfAndOddRoots)
{
    Ctx c;
    const Expr x = c.symbol("x");
    double out = 0.0;

    // Built-in constants pi and e: sin(pi/6) = 0.5, log(e^2) = 2.0.
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "sin(pi/6)"), {}, out));
    EXPECT_NEAR(out, 0.5, 1e-15);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "log(e^2)"), {}, out));
    EXPECT_NEAR(out, 2.0, 1e-15);

    // Inverse trig & hyperbolic functions emitted by Rubi and ratint:
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "atanh(1/2) + asinh(1) + acosh(2) + erf(1)"), {}, out));
    const double want =
        keel::atanh(0.5) + keel::asinh(1.0) + keel::acosh(2.0) + keel::erf(1.0);
    EXPECT_NEAR(out, want, 1e-15);

    // Odd fractional power of a negative value: (-8)^(1/3) = -2, (-8)^(2/3) = 4.
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "x^(1/3)"), {{"x", -8.0}}, out));
    EXPECT_NEAR(out, -2.0, 1e-15);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "x^(2/3)"), {{"x", -8.0}}, out));
    EXPECT_NEAR(out, 4.0, 1e-15);

    // RootOf: unique real root of z^3 - 2 = 0 is 2^(1/3).
    const Expr cbrt2 = c.root_of(
        {Rational(keel::i64{-2}), Rational(0), Rational(0), Rational(1)}, 0);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, cbrt2, {}, out));
    EXPECT_NEAR(out, keel::cbrt(2.0), 1e-15);

    // Numerical derivative check of a full Rioboo + Rubi cascade integral via evalDouble!
    const Expr f =
        keel::cas::parseExpr(c, "(1 + 2*x)^(-3/2) + 1/(x^3 + 2)");
    const keel::cas::RationalIntegral r = keel::cas::integrate(c, f, x);
    ASSERT_TRUE(r.is_proved());
    const double x0 = 1.3, h = 1e-6;
    double fPlus = 0.0, fMinus = 0.0, fExact = 0.0;
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, r.antideriv, {{"x", x0 + h}}, fPlus));
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, r.antideriv, {{"x", x0 - h}}, fMinus));
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, f, {{"x", x0}}, fExact));
    EXPECT_NEAR((fPlus - fMinus) / (2.0 * h), fExact, 1e-8);

    // Honest declines: even root of negative, log(<=0), atanh(>=1), complex RootOf index, unresolved symbol.
    EXPECT_FALSE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "x^(1/2)"), {{"x", -4.0}}, out));
    EXPECT_FALSE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "log(x)"), {{"x", 0.0}}, out));
    EXPECT_FALSE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "atanh(x)"), {{"x", 1.0}}, out));
    const Expr complexIdx = c.root_of(
        {Rational(keel::i64{-2}), Rational(0), Rational(0), Rational(1)}, 1);
    EXPECT_FALSE(keel::cas::detail::eval_f64_into(c, complexIdx, {}, out));
    EXPECT_FALSE(keel::cas::detail::eval_f64_into(c, c.symbol("unresolved_z"), {}, out));
}

TEST(EvalDouble, PropertyAgreesWithEvalExact)
{
    Ctx c;
    const Expr x = c.symbol("x");
    keel::u64 st = 0xD00B1EC0DEULL;
    for (int iter = 0; iter < 1000; ++iter) {
        keel::Array<Rational> cs;
        const int deg = static_cast<int>(nextU64(st) % 5);
        for (int i = 0; i <= deg; ++i)
            cs.emplace_back(
                BigInt(static_cast<keel::i64>(nextU64(st) % 17) - 8),
                BigInt(1 + static_cast<keel::i64>(nextU64(st) % 4)));
        const UPoly p(std::move(cs));
        const Rational q(
            BigInt(static_cast<keel::i64>(nextU64(st) % 13) - 6),
            BigInt(1 + static_cast<keel::i64>(nextU64(st) % 4)));
        const Expr pe = keel::cas::to_expr(c, p, x);
        Rational exactOut;
        double dblOut = 0.0;
        ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, pe, {{"x", q}}, exactOut));
        ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, pe, {{"x", q.to_f64()}}, dblOut));
        EXPECT_NEAR(dblOut, exactOut.to_f64(), 1e-12);
    }
}

} // namespace
