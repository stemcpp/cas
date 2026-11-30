#include <keel/core.h>
#include "keel/cas/core/budget.h"

#include <limits>

#include <gtest/gtest.h>
#include "test_util.hpp"

namespace {

using cas_test::nextU64;
using cas_test::parse;
using cas_test::randomBig;
using keel::cas::BigInt;

// Python-generated oracle vectors: a, b, a+b, a-b, a*b, a/b (trunc), a%b.
struct BinCase
{
    const char *a;
    const char *b;
    const char *sum;
    const char *diff;
    const char *prod;
    const char *quot;
    const char *rem;
};

const BinCase kCases[] = {
    {"0", "1", "1", "-1", "0", "0", "0"},
    {"0", "-1", "-1", "1", "0", "0", "0"},
    {"0", "2", "2", "-2", "0", "0", "0"},
    {"0", "18446744073709551615", "18446744073709551615", "-18446744073709551615", "0", "0", "0"},
    {"0", "-1000000000000000000", "-1000000000000000000", "1000000000000000000", "0", "0", "0"},
    {"1", "1", "2", "0", "1", "1", "0"},
    {"1", "-1", "0", "2", "-1", "-1", "0"},
    {"1", "2", "3", "-1", "2", "0", "1"},
    {"1", "18446744073709551615", "18446744073709551616", "-18446744073709551614", "18446744073709551615", "0", "1"},
    {"1", "-1000000000000000000", "-999999999999999999", "1000000000000000001", "-1000000000000000000", "0", "1"},
    {"-1", "1", "0", "-2", "-1", "-1", "0"},
    {"-1", "-1", "-2", "0", "1", "1", "0"},
    {"-1", "2", "1", "-3", "-2", "0", "-1"},
    {"-1", "18446744073709551615", "18446744073709551614", "-18446744073709551616", "-18446744073709551615", "0", "-1"},
    {"-1", "-1000000000000000000", "-1000000000000000001", "999999999999999999", "1000000000000000000", "0", "-1"},
    {"2", "1", "3", "1", "2", "2", "0"},
    {"2", "-1", "1", "3", "-2", "-2", "0"},
    {"2", "2", "4", "0", "4", "1", "0"},
    {"2", "18446744073709551615", "18446744073709551617", "-18446744073709551613", "36893488147419103230", "0", "2"},
    {"2", "-1000000000000000000", "-999999999999999998", "1000000000000000002", "-2000000000000000000", "0", "2"},
    {"-2", "1", "-1", "-3", "-2", "-2", "0"},
    {"-2", "-1", "-3", "-1", "2", "2", "0"},
    {"-2", "2", "0", "-4", "-4", "-1", "0"},
    {"-2", "18446744073709551615", "18446744073709551613", "-18446744073709551617", "-36893488147419103230", "0", "-2"},
    {"-2", "-1000000000000000000", "-1000000000000000002", "999999999999999998", "2000000000000000000", "0", "-2"},
    {"3", "1", "4", "2", "3", "3", "0"},
    {"3", "-1", "2", "4", "-3", "-3", "0"},
    {"3", "2", "5", "1", "6", "1", "1"},
    {"3", "18446744073709551615", "18446744073709551618", "-18446744073709551612", "55340232221128654845", "0", "3"},
    {"3", "-1000000000000000000", "-999999999999999997", "1000000000000000003", "-3000000000000000000", "0", "3"},
    {"10", "1", "11", "9", "10", "10", "0"},
    {"10", "-1", "9", "11", "-10", "-10", "0"},
    {"10", "2", "12", "8", "20", "5", "0"},
    {"10", "18446744073709551615", "18446744073709551625", "-18446744073709551605", "184467440737095516150", "0", "10"},
    {"10", "-1000000000000000000", "-999999999999999990", "1000000000000000010", "-10000000000000000000", "0", "10"},
    {"18446744073709551615", "1", "18446744073709551616", "18446744073709551614", "18446744073709551615", "18446744073709551615", "0"},
    {"18446744073709551615", "-1", "18446744073709551614", "18446744073709551616", "-18446744073709551615", "-18446744073709551615", "0"},
    {"18446744073709551615", "2", "18446744073709551617", "18446744073709551613", "36893488147419103230", "9223372036854775807", "1"},
    {"18446744073709551615", "18446744073709551615", "36893488147419103230", "0", "340282366920938463426481119284349108225", "1", "0"},
    {"18446744073709551615", "-1000000000000000000", "17446744073709551615", "19446744073709551615", "-18446744073709551615000000000000000000", "-18", "446744073709551615"},
    {"-33277630584557368168641179782175934609", "-18446744073709551616", "-33277630584557368187087923855885486225", "-33277630584557368150194435708466382993", "613863934772779353151284252839347662430395784855126278144", "1803983968747358271", "-8401620442256918673"},
    {"3", "1000000000000000000", "1000000000000000003", "-999999999999999997", "3000000000000000000", "0", "3"},
    {"18446744073709551615", "10", "18446744073709551625", "18446744073709551605", "184467440737095516150", "1844674407370955161", "5"},
    {"19307456724411717564186006731576660436", "-243584933552624990812409226541457368589", "-224277476828213273248223219809880708153", "262892390277036708376595233273034029025", "-4703005563286010782226185808001749628641216445850908017090921550804945444804", "0", "19307456724411717564186006731576660436"},
    {"-17931349239164317148", "-243584933552624990812409226541457368589", "-243584933552624990830340575780621685737", "243584933552624990794477877302293051441", "4367806512930752877033613022504561475313485832341129264172", "0", "-17931349239164317148"},
    {"1000000000000000000", "330396923463687876920955548412152318180", "330396923463687876921955548412152318180", "-330396923463687876919955548412152318180", "330396923463687876920955548412152318180000000000000000000", "0", "1000000000000000000"},
    {"330396923463687876920955548412152318180", "-1", "330396923463687876920955548412152318179", "330396923463687876920955548412152318181", "-330396923463687876920955548412152318180", "-330396923463687876920955548412152318180", "0"},
    {"9223372036854775807", "10", "9223372036854775817", "9223372036854775797", "92233720368547758070", "922337203685477580", "7"},
    {"123456789012345678901234567890", "-9876543210", "123456789012345678891358024680", "123456789012345678911111111100", "-1219326311248285321124828532111263526900", "-12499999887343749990", "1562499990"},
    {"-340282366920938463463374607431768211456", "18446744073709551616", "-340282366920938463444927863358058659840", "-340282366920938463481821351505477763072", "-6277101735386680763835789423207666416102355444464034512896", "-18446744073709551616", "0"},
};

} // namespace

TEST(BigIntConstruction, Basics)
{
    EXPECT_EQ(BigInt().to_string(), "0");
    EXPECT_EQ(BigInt(keel::i64{0}).to_string(), "0");
    EXPECT_EQ(BigInt(keel::i64{1}).to_string(), "1");
    EXPECT_EQ(BigInt(keel::i64{-1}).to_string(), "-1");
    EXPECT_EQ(BigInt(keel::i64{9223372036854775807LL}).to_string(), "9223372036854775807");
    EXPECT_EQ(BigInt(keel::i64{-9223372036854775807LL - 1}).to_string(), "-9223372036854775808");
    EXPECT_EQ(BigInt(keel::u64{18446744073709551615ULL}).to_string(), "18446744073709551615");
    EXPECT_TRUE(BigInt().is_zero());
    EXPECT_EQ(BigInt().signum(), 0);
    EXPECT_EQ(BigInt(-5).signum(), -1);
    EXPECT_EQ(BigInt(5).signum(), 1);
}

TEST(BigIntConstruction, BitLength)
{
    EXPECT_EQ(BigInt().bit_length(), 0u);
    EXPECT_EQ(BigInt(1).bit_length(), 1u);
    EXPECT_EQ(BigInt(255).bit_length(), 8u);
    EXPECT_EQ(BigInt(256).bit_length(), 9u);
    EXPECT_EQ(parse("18446744073709551616").bit_length(), 65u); // 2^64
}

TEST(BigIntParse, ValidAndInvalid)
{
    auto v0 = BigInt::parse("0");
    ASSERT_TRUE(v0.is_ok());
    EXPECT_EQ(v0.value().to_string(), "0");
    auto v007 = BigInt::parse("007");
    ASSERT_TRUE(v007.is_ok());
    EXPECT_EQ(v007.value().to_string(), "7");
    auto vp7 = BigInt::parse("+7");
    ASSERT_TRUE(vp7.is_ok());
    EXPECT_EQ(vp7.value().to_string(), "7");
    auto vmin = BigInt::parse("-9223372036854775808");
    ASSERT_TRUE(vmin.is_ok());
    EXPECT_EQ(vmin.value(), BigInt(keel::Limits<keel::i64>::kMin));
    EXPECT_TRUE(BigInt::parse("").is_err());
    EXPECT_TRUE(BigInt::parse("-").is_err());
    EXPECT_TRUE(BigInt::parse("12a").is_err());
    EXPECT_TRUE(BigInt::parse(" 12").is_err());
    EXPECT_TRUE(BigInt::parse("1 2").is_err());
}

TEST(BigIntFixed, PythonOracleVectors)
{
    for (const BinCase &c : kCases) {
        const BigInt a = parse(c.a);
        const BigInt b = parse(c.b);
        ASSERT_EQ((a + b).to_string(), c.sum) << "a=" << c.a << " b=" << c.b;
        ASSERT_EQ((a - b).to_string(), c.diff) << "a=" << c.a << " b=" << c.b;
        ASSERT_EQ((a * b).to_string(), c.prod) << "a=" << c.a << " b=" << c.b;
        ASSERT_EQ((a / b).to_string(), c.quot) << "a=" << c.a << " b=" << c.b;
        ASSERT_EQ((a % b).to_string(), c.rem) << "a=" << c.a << " b=" << c.b;
    }
}

TEST(BigIntProperty, AlgebraInvariants)
{
    keel::u64 state = 0x9E3779B97F4A7C15ULL;
    for (int iter = 0; iter < 50000; ++iter) {
        const BigInt a = randomBig(state, 4);
        const BigInt b = randomBig(state, 4);

        EXPECT_EQ(a + b, b + a);
        EXPECT_EQ(a * b, b * a);
        EXPECT_EQ((a + b) - b, a);
        EXPECT_EQ(a - a, BigInt(0));
        if (!b.is_zero())
            EXPECT_EQ(b * (a / b) + a % b, a);
        EXPECT_EQ(a + BigInt(0), a);
        EXPECT_EQ(a * BigInt(1), a);
        EXPECT_EQ(a * BigInt(0), BigInt(0));
        EXPECT_EQ(-(-a), a);
        EXPECT_EQ(a.abs(), (a < BigInt(0) ? -a : a));
    }
}

TEST(BigIntProperty, TruncDivisionInvariants)
{
    keel::u64 state = 0xC0FFEE123456789ULL;
    for (int iter = 0; iter < 50000; ++iter) {
        const BigInt a = randomBig(state, 4);
        BigInt b = randomBig(state, 3);
        if (b.is_zero())
            b = BigInt(1);

        const auto dm = BigInt::div_mod(a, b);
        ASSERT_TRUE(dm.is_ok());
        const BigInt &q = dm.value().q;
        const BigInt &r = dm.value().r;
        ASSERT_EQ(q * b + r, a);
        ASSERT_TRUE(r.abs() < b.abs()) << "a=" << a.to_string().c_str() << " b=" << b.to_string().c_str();
        ASSERT_TRUE(r.is_zero() || r.signum() == a.signum())
            << "a=" << a.to_string().c_str() << " b=" << b.to_string().c_str();
        ASSERT_TRUE(q.is_zero() ||
                    q.signum() == ((a.signum() < 0) != (b.signum() < 0) ? -1 : 1))
            << "a=" << a.to_string().c_str() << " b=" << b.to_string().c_str();
    }
}

TEST(BigIntProperty, SmallRangeAgainstInt64)
{
    keel::u64 state = 0xDEADBEEFCAFEBABEULL;
    for (int iter = 0; iter < 50000; ++iter) {
        const keel::i64 av = static_cast<keel::i64>(nextU64(state) % (1 << 24)) - (1 << 23);
        const keel::i64 bv = static_cast<keel::i64>(nextU64(state) % (1 << 24)) - (1 << 23);
        const BigInt a(av);
        const BigInt b(bv);

        EXPECT_EQ(a + b, BigInt(av + bv));
        EXPECT_EQ(a - b, BigInt(av - bv));
        EXPECT_EQ(a * b, BigInt(av * bv));
        if (bv != 0) {
            EXPECT_EQ(a / b, BigInt(av / bv));
            EXPECT_EQ(a % b, BigInt(av % bv));
        }
        EXPECT_EQ(a < b, av < bv);
        EXPECT_EQ(a == b, av == bv);
    }
}

TEST(BigIntProperty, StringRoundTrip)
{
    keel::u64 state = 0x1234567890ABCDEFULL;
    for (int iter = 0; iter < 50000; ++iter) {
        const BigInt a = randomBig(state, 5);
        auto back = BigInt::parse(a.to_string());
        ASSERT_TRUE(back.is_ok());
        ASSERT_EQ(back.value(), a);
    }
}

TEST(BigIntShift, BasicsAndFloorSemantics)
{
    EXPECT_EQ((BigInt(1) << 64).to_string(), "18446744073709551616");
    EXPECT_EQ((BigInt(1) << 128).to_string(), "340282366920938463463374607431768211456");
    EXPECT_EQ((BigInt(-1) << 64).to_string(), "-18446744073709551616");

    EXPECT_EQ(BigInt(-3) >> 1, BigInt(-2)); // floor(-1.5) = -2
    EXPECT_EQ(BigInt(-4) >> 1, BigInt(-2));
    EXPECT_EQ(BigInt(-2) >> 64, BigInt(-1));
    EXPECT_EQ(BigInt(-1) >> 100, BigInt(-1));
    EXPECT_EQ(BigInt(3) >> 1, BigInt(1));
    EXPECT_EQ(BigInt(0) >> 7, BigInt(0));

    keel::u64 state = 0xFEEDFACEULL;
    for (int iter = 0; iter < 50000; ++iter) {
        const BigInt a = randomBig(state, 3).abs();
        const keel::usize sh = static_cast<keel::usize>(nextU64(state) % 200);
        EXPECT_EQ((a << sh) >> sh, a);
    }
}

TEST(BigIntGcd, FixedAndProperties)
{
    EXPECT_EQ(BigInt::gcd(BigInt(48), BigInt(18)), BigInt(6));
    EXPECT_EQ(BigInt::gcd(BigInt(-48), BigInt(18)), BigInt(6));
    EXPECT_EQ(BigInt::gcd(BigInt(0), BigInt(5)), BigInt(5));
    EXPECT_EQ(BigInt::gcd(BigInt(0), BigInt(0)), BigInt(0));
    EXPECT_EQ(BigInt::gcd(BigInt(0), BigInt(-5)), BigInt(5));
    EXPECT_EQ(BigInt::gcd(parse("18446744073709551616"), parse("9223372036854775808")), BigInt(9223372036854775808ULL));
    EXPECT_EQ(BigInt::gcd(parse("123456789012345678901234567890"), parse("987654321098765432109876543210")),
              parse("9000000000900000000090"));

    keel::u64 state = 0xABCDEF01ULL;
    for (int iter = 0; iter < 5000; ++iter) {
        const BigInt a = randomBig(state, 3);
        const BigInt b = randomBig(state, 3);
        const BigInt g = BigInt::gcd(a, b);
        if (!a.is_zero())
            EXPECT_EQ(a % g, BigInt(0));
        if (!b.is_zero())
            EXPECT_EQ(b % g, BigInt(0));
        EXPECT_FALSE(g.is_negative());
    }
}

TEST(BigIntFits, Int64Uint64Boundaries)
{
    EXPECT_EQ(BigInt(0).to_i64().value(), 0);
    EXPECT_EQ(BigInt(keel::Limits<keel::i64>::kMin).to_i64().value(), keel::Limits<keel::i64>::kMin);
    EXPECT_EQ(BigInt(keel::Limits<keel::i64>::kMax).to_i64().value(), keel::Limits<keel::i64>::kMax);
    EXPECT_TRUE(parse("9223372036854775808").to_i64().is_err());  // 2^63 positive
    EXPECT_TRUE(parse("-9223372036854775809").to_i64().is_err());

    EXPECT_EQ(BigInt(keel::Limits<keel::u64>::kMax).to_u64().value(), keel::Limits<keel::u64>::kMax);
    EXPECT_TRUE(parse("18446744073709551616").to_u64().is_err()); // 2^64
    EXPECT_TRUE(BigInt(-1).to_u64().is_err());
}

TEST(BigIntSBO, InlineForUpTo128BitsAndSpillsCleanly)
{
    const BigInt zero(0);
    EXPECT_TRUE(zero.is_inline());

    const BigInt oneLimb(keel::Limits<keel::u64>::kMax);
    EXPECT_TRUE(oneLimb.is_inline());

    // Product of two 64-bit max values is 128 bits (2 limbs) -> still inline!
    const BigInt twoLimbs = oneLimb * oneLimb;
    EXPECT_EQ(twoLimbs.bit_length(), 128u);
    EXPECT_TRUE(twoLimbs.is_inline());

    // 3 limbs (129+ bits) spills to heap, and copy-constructing a <=2-limb
    // value stays inline.
    const BigInt threeLimbs = twoLimbs * BigInt(2);
    EXPECT_EQ(threeLimbs.bit_length(), 129u);
    EXPECT_FALSE(threeLimbs.is_inline());

    const BigInt backToTwo = threeLimbs >> 1;
    EXPECT_EQ(backToTwo, twoLimbs);
    const BigInt copyOfBack(backToTwo);
    EXPECT_TRUE(copyOfBack.is_inline());
    EXPECT_EQ(copyOfBack, twoLimbs);
}

