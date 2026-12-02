#include <keel/core.h>
#include "stem/cas/core/budget.h"

#include <limits>
#include <numeric>

#include <gtest/gtest.h>
#include "test_util.hpp"

namespace {

using cas_test::nextU64;
using cas_test::parse;
using cas_test::parseR;
using cas_test::randomBig;
using cas_test::randomRational;
using stem::cas::BigInt;
using stem::cas::Rational;

// Python-generated oracle vectors (fractions.Fraction): a, b, a+b, a-b, a*b, a/b.
struct BinCase
{
    const char *a;
    const char *b;
    const char *sum;
    const char *diff;
    const char *prod;
    const char *quot;
};

const BinCase kCases[] = {
    {"1", "1000000000000000000", "1000000000000000001", "-999999999999999999", "1000000000000000000", "1/1000000000000000000"},
    {"9223372036854775807", "1", "9223372036854775808", "9223372036854775806", "9223372036854775807", "9223372036854775807"},
    {"36893488147419103232", "1/2", "73786976294838206465/2", "73786976294838206463/2", "18446744073709551616", "73786976294838206464"},
    {"-1/2", "-1/2", "-1", "0", "1/4", "1"},
    {"2/3", "2", "8/3", "-4/3", "4/3", "1/3"},
    {"1/2", "2", "5/2", "-3/2", "1", "1/4"},
    {"-1", "-1/2", "-3/2", "-1/2", "1/2", "2"},
    {"-56713727820156410577229101238628035243/4052555153018976267", "1", "-56713727820156410573176546085609058976/4052555153018976267", "-56713727820156410581281656391647011510/4052555153018976267", "-56713727820156410577229101238628035243/4052555153018976267", "-56713727820156410577229101238628035243/4052555153018976267"},
    {"0", "999999999999999989/123456789", "999999999999999989/123456789", "-999999999999999989/123456789", "0", "0"},
    {"-1000000000000000000", "1000000000000000000", "0", "-2000000000000000000", "-1000000000000000000000000000000000000", "-1"},
    {"-2", "36893488147419103232", "36893488147419103230", "-36893488147419103234", "-73786976294838206464", "-1/18446744073709551616"},
    {"2", "2", "4", "0", "4", "1"},
    {"320458677408378195770848539959458827076145926046104917932703/156781718793778468590593403654366265590565325", "-1/2", "640917354816756234759978286140449063558888197725944245300081/313563437587556937181186807308732531181130650", "640917354816756548323415873697386244745695506458475426430731/313563437587556937181186807308732531181130650", "-320458677408378195770848539959458827076145926046104917932703/313563437587556937181186807308732531181130650", "-640917354816756391541697079918917654152291852092209835865406/156781718793778468590593403654366265590565325"},
    {"10/7", "-1", "3/7", "17/7", "-10/7", "-10/7"},
    {"18446744073709551615", "-1000000000000000000", "17446744073709551615", "19446744073709551615", "-18446744073709551615000000000000000000", "-3689348814741910323/200000000000000000"},
    {"-9223372036854775808", "1/2", "-18446744073709551615/2", "-18446744073709551617/2", "-4611686018427387904", "-18446744073709551616"},
    {"2", "-56713727820156410577229101238628035243/4052555153018976267", "-56713727820156410569123990932590082709/4052555153018976267", "56713727820156410585334211544665987777/4052555153018976267", "-113427455640312821154458202477256070486/4052555153018976267", "-8105110306037952534/56713727820156410577229101238628035243"},
    {"999999999999999989/123456789", "-1000000000000000000", "-123456788000000000000000011/123456789", "123456789999999999999999989/123456789", "-999999999999999989000000000000000000/123456789", "-999999999999999989/123456789000000000000000000"},
    {"1000000000000000000", "9223372036854775807", "10223372036854775807", "-8223372036854775807", "9223372036854775807000000000000000000", "1000000000000000000/9223372036854775807"},
    {"1", "2", "3", "-1", "2", "1/2"},
    {"9223372036854775807", "18446744073709551615", "27670116110564327422", "-9223372036854775808", "170141183460469231704017187605319778305", "9223372036854775807/18446744073709551615"},
    {"2/3", "-7/5", "-11/15", "31/15", "-14/15", "-10/21"},
    {"1/2", "10/7", "27/14", "-13/14", "5/7", "7/20"},
    {"-1", "2", "1", "-3", "-2", "-1/2"},
    {"-56713727820156410577229101238628035243/4052555153018976267", "1/2", "-113427455640312821150405647324237094219/8105110306037952534", "-113427455640312821158510757630275046753/8105110306037952534", "-56713727820156410577229101238628035243/8105110306037952534", "-113427455640312821154458202477256070486/4052555153018976267"},
    {"0", "-56713727820156410577229101238628035243/4052555153018976267", "-56713727820156410577229101238628035243/4052555153018976267", "56713727820156410577229101238628035243/4052555153018976267", "0", "0"},
};

void expectCanonical(const Rational &v)
{
    EXPECT_FALSE(v.den().is_negative());
    EXPECT_EQ(BigInt::gcd(v.num().abs(), v.den()), BigInt(1));
    if (v.is_zero())
        EXPECT_EQ(v.den(), BigInt(1));
}

} // namespace

TEST(RationalConstruction, Canonicalizes)
{
    EXPECT_EQ(Rational(), Rational(0));
    EXPECT_EQ(Rational(BigInt(2), BigInt(4)), parseR("1/2"));
    EXPECT_EQ(Rational(BigInt(-2), BigInt(-4)), parseR("1/2"));
    EXPECT_EQ(Rational(BigInt(-2), BigInt(4)), parseR("-1/2"));
    EXPECT_EQ(Rational(BigInt(0), BigInt(-5)), Rational(0));
    EXPECT_EQ(Rational(BigInt(0), BigInt(7)).den(), BigInt(1));
    EXPECT_EQ(Rational(BigInt(6), BigInt(3)).to_string(), "2");
    EXPECT_EQ(Rational(BigInt(9223372036854775807LL), BigInt(1)).to_string(),
              "9223372036854775807");
    EXPECT_EQ((Rational(parse("340282366920938463463374607431768211456"),
                        parse("9223372036854775808"))).to_string(),
              "36893488147419103232"); // 2^128 / 2^63 = 2^65

    expectCanonical(Rational(BigInt(-2), BigInt(4)));
    expectCanonical(Rational(parse("123456789012345678901234567890"),
                             parse("98765432109876543210")));
}

TEST(RationalConstruction, ZeroHandling)
{
    Rational z;
    EXPECT_TRUE(z.is_zero());
    EXPECT_EQ(z.signum(), 0);
    EXPECT_EQ(z.to_string(), "0");
    EXPECT_EQ(z.num(), BigInt(0));
    EXPECT_EQ(z.den(), BigInt(1));
}

TEST(RationalParse, ValidAndInvalid)
{
    auto v1 = Rational::parse("-3/4");
    ASSERT_TRUE(v1.is_ok());
    EXPECT_EQ(v1.value(), Rational(BigInt(-3), BigInt(4)));
    auto v2 = Rational::parse("007");
    ASSERT_TRUE(v2.is_ok());
    EXPECT_EQ(v2.value(), Rational(7));
    auto v3 = Rational::parse("-2/4");
    ASSERT_TRUE(v3.is_ok());
    EXPECT_EQ(v3.value(), parseR("-1/2"));
    EXPECT_TRUE(Rational::parse("").is_err());
    EXPECT_TRUE(Rational::parse("3/0").is_err());
    EXPECT_TRUE(Rational::parse("1/").is_err());
    EXPECT_TRUE(Rational::parse("/2").is_err());
    EXPECT_TRUE(Rational::parse("1/2/3").is_err());
    EXPECT_TRUE(Rational::parse("a/b").is_err());
    EXPECT_TRUE(Rational::parse("3/-4").is_err()); // denominator must be unsigned
}

TEST(RationalFixed, PythonOracleVectors)
{
    for (const BinCase &c : kCases) {
        const Rational a = parseR(c.a);
        const Rational b = parseR(c.b);
        ASSERT_EQ((a + b).to_string(), c.sum) << "a=" << c.a << " b=" << c.b;
        ASSERT_EQ((a - b).to_string(), c.diff) << "a=" << c.a << " b=" << c.b;
        ASSERT_EQ((a * b).to_string(), c.prod) << "a=" << c.a << " b=" << c.b;
        ASSERT_EQ((a / b).to_string(), c.quot) << "a=" << c.a << " b=" << c.b;
    }
}

TEST(RationalProperty, FieldAxioms)
{
    keel::u64 state = 0x51ED270B4C9E1DBFULL;
    for (int iter = 0; iter < 20000; ++iter) {
        const Rational a = randomRational(state, 3);
        const Rational b = randomRational(state, 3);
        const Rational c = randomRational(state, 3);

        expectCanonical(a);
        expectCanonical(b);

        EXPECT_EQ(a + b, b + a);
        EXPECT_EQ(a * b, b * a);
        EXPECT_EQ((a + b) + c, a + (b + c));
        EXPECT_EQ((a + b) - b, a);
        EXPECT_EQ(a - a, Rational(0));
        EXPECT_EQ(a * (b + c), a * b + a * c);
        EXPECT_EQ(a * Rational(1), a);
        EXPECT_EQ(a * Rational(0), Rational(0));
        EXPECT_EQ(-(-a), a);
        if (!b.is_zero()) {
            EXPECT_EQ((a / b) * b, a);
        }
        EXPECT_EQ(a == b, !(a < b) && !(a > b));
        EXPECT_EQ(a < b, b > a);
        EXPECT_EQ(a <= b, (a < b) || (a == b));
        expectCanonical(a + b);
        expectCanonical(a * b);
        if (!b.is_zero())
            expectCanonical(a / b);
    }
}

TEST(RationalProperty, SmallRangeAgainstInt64)
{
    keel::u64 state = 0x0F1E2D3C4B5A6978ULL;
    for (int iter = 0; iter < 20000; ++iter) {
        const keel::i64 an = static_cast<keel::i64>(nextU64(state) % 2000) - 1000;
        const keel::i64 ad = static_cast<keel::i64>(nextU64(state) % 2000) + 1;
        const keel::i64 bn = static_cast<keel::i64>(nextU64(state) % 2000) - 1000;
        const keel::i64 bd = static_cast<keel::i64>(nextU64(state) % 2000) + 1;

        const Rational a{BigInt(an), BigInt(ad)};
        const Rational b{BigInt(bn), BigInt(bd)};

        // Exact int64 oracle: cross-multiplied sums/products stay in range.
        const keel::i64 sumN = an * bd + bn * ad;
        const keel::i64 sumD = ad * bd;
        const keel::i64 g = std::gcd(sumN, sumD); // gcd of absolutes
        EXPECT_EQ(a + b, Rational(BigInt(sumN / g), BigInt(sumD / g)));

        EXPECT_EQ((a < b), (an * static_cast<keel::i64>(bd) <
                            bn * static_cast<keel::i64>(ad)));
    }
}

TEST(RationalProperty, StringRoundTrip)
{
    keel::u64 state = 0x13579BDF2468ACE0ULL;
    for (int iter = 0; iter < 10000; ++iter) {
        const Rational a = randomRational(state, 4);
        auto back = Rational::parse(a.to_string());
        ASSERT_TRUE(back.is_ok());
        ASSERT_EQ(back.value(), a);
    }
}

TEST(RationalFits, Int64Boundary)
{
    EXPECT_EQ(Rational(42).to_i64().value(), 42);
    EXPECT_EQ(parseR("-9223372036854775808").to_i64().value(), keel::Limits<keel::i64>::kMin);
    EXPECT_TRUE(parseR("1/2").to_i64().is_err());
    EXPECT_TRUE(parseR("9223372036854775808").to_i64().is_err());
    EXPECT_EQ(Rational(keel::Limits<keel::i64>::kMin).to_string(),
              "-9223372036854775808");
}
