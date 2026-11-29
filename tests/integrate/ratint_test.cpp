#include <keel/core.h>
#include <keel/math.h>
#include "keel/cas/integrate/ratint.h"
#include "keel/cas/integrate/verify.h"
#include "test_parse_helper.hpp"

#include <gtest/gtest.h>

#include <functional>

#include <cassert>
#include <cmath>
#include "cas_internal.h"

namespace {

using keel::cas::BigInt;
using keel::cas::Ctx;
using keel::cas::Expr;
using keel::cas::NodeKind;
using keel::cas::Rational;
using keel::cas::UPoly;

keel::u64 nextU64(keel::u64 &state)
{
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1DULL;
}

Rational rr(keel::u64 &state, int range)
{
    const keel::i64 n = static_cast<keel::i64>(nextU64(state) % (2 * range + 1)) - range;
    const keel::i64 d =
        nextU64(state) % 3 == 0 ? static_cast<keel::i64>(nextU64(state) % 4 + 1) : 1;
    return Rational(BigInt(n), BigInt(d));
}

struct RatIntTest : public ::testing::Test
{
    Ctx c;
    Expr x;

    void SetUp() override { x = c.symbol("x"); }

    UPoly P(const std::string &csv)
    {
        keel::Array<Rational> cs;
        keel::usize pos = 0;
        while (pos <= csv.size()) {
            const keel::usize comma = csv.find(',', pos);
            const std::string tok =
                csv.substr(pos, comma == std::string::npos ? std::string::npos
                                                           : comma - pos);
            Rational r;
            if (!keel::cas::detail::try_parse_rational(r, tok))
                ADD_FAILURE() << "bad coeff: " << tok;
            cs.push_back(r);
            if (comma == std::string::npos)
                break;
            pos = comma + 1;
        }
        return UPoly(std::move(cs));
    }

    Expr build(const UPoly &num, const UPoly &den)
    {
        if (den.is_const() && den.coeff(0) == Rational(keel::i64{1}))
            return keel::cas::to_expr(c, num, x);
        return c.mul({keel::cas::to_expr(c, num, x),
                      c.pow(keel::cas::to_expr(c, den, x),
                            c.number(keel::i64{-1}))});
    }

    // d(Rn/Rd) + g/S == N/D in Q(x):
    // (dn*S + gn*dd) * D == N * dd * S.
    bool hermiteIdentity(const keel::cas::HermiteResult &h,
                         const UPoly &N, const UPoly &D)
    {
        const UPoly dn = h.rn.derivative() * h.rd - h.rn * h.rd.derivative();
        const UPoly dd = h.rd * h.rd;
        return (dn * h.s + h.gn * dd) * D == dd * h.s * N;
    }
};

} // namespace

TEST_F(RatIntTest, ToRationalExtraction)
{
    UPoly n, d;
    EXPECT_TRUE(keel::cas::detail::to_rational_into(c, x, x, n, d));
    EXPECT_EQ(n, P("0,1"));
    EXPECT_EQ(d, P("1"));

    const Expr e = c.mul({c.number(keel::i64{3}),
                          c.pow(c.add({x, c.number(keel::i64{1})}),
                                c.number(keel::i64{-2}))});
    EXPECT_TRUE(keel::cas::detail::to_rational_into(c, e, x, n, d));
    // 3/(x+1)^2: num = 3, den = (x+1)^2 = 1,2,1
    EXPECT_EQ(n * d, P("3") * P("1,2,1"));

    EXPECT_FALSE(keel::cas::detail::to_rational_into(c, c.func("sin", x), x, n, d));
    EXPECT_FALSE(keel::cas::detail::to_rational_into(c, c.symbol("y"), x, n, d));
    EXPECT_FALSE(keel::cas::detail::to_rational_into(c, c.pow(x, c.number(Rational(keel::i64{1}, BigInt(2)))), x, n, d));
}

TEST_F(RatIntTest, ToRationalRoundTrip)
{
    keel::u64 state = 0x51ED270B4C9E1DBFULL;
    for (int iter = 0; iter < 3000; ++iter) {
        const int dn = static_cast<int>(nextU64(state) % 4);
        const int dd = static_cast<int>(nextU64(state) % 3);
        keel::Array<Rational> nc, dc{Rational(keel::i64{1})};
        for (int i = 0; i <= dn; ++i)
            nc.push_back(rr(state, 6));
        for (int i = 1; i <= dd; ++i)
            dc.push_back(rr(state, 6));
        UPoly den(std::move(dc));
        if (den.is_zero())
            continue;
        const UPoly num(std::move(nc));

        const Expr e = build(num, den);
        UPoly n2, d2;
        ASSERT_TRUE(keel::cas::detail::to_rational_into(c, e, x, n2, d2))
            << c.to_string(keel::cas::to_expr(c, num, x)).c_str() << " / "
            << c.to_string(keel::cas::to_expr(c, den, x)).c_str();
        ASSERT_EQ(n2 * den, num * d2) << "fraction equality after round trip";
    }
}

TEST_F(RatIntTest, HermiteProperty)
{
    keel::u64 state = 0x0BADC0DE5AFE1234ULL;
    for (int iter = 0; iter < 3000; ++iter) {
        const int dn = static_cast<int>(nextU64(state) % 4);
        const int dd = 1 + static_cast<int>(nextU64(state) % 5);
        keel::Array<Rational> nc, dc;
        for (int i = 0; i <= dn; ++i)
            nc.push_back(rr(state, 6));
        for (int i = 0; i < dd; ++i)
            dc.push_back(rr(state, 5));
        UPoly num(std::move(nc)), den(std::move(dc));
        if (den.is_zero())
            continue;

        const keel::cas::HermiteResult h = keel::cas::hermite_reduce(num, den);
        ASSERT_TRUE(hermiteIdentity(h, num, den))
            << "N=" << num.to_string().c_str() << " D=" << den.to_string().c_str();
        ASSERT_TRUE(h.s.is_zero() ||
                    keel::cas::UPoly::gcd(h.s, h.s.derivative()).is_const())
            << "S not squarefree: " << h.s.to_string().c_str();
        ASSERT_TRUE(h.gn.is_zero() || h.gn.deg() < h.s.deg())
            << "residual not proper";
    }
}

namespace {

// Random denominator factored into linear factors (rational roots) and
// irreducible quadratics with square 4c-b^2, with multiplicities —
// the M0 full-integration scope.
UPoly randomDenominator(keel::u64 &state)
{
    UPoly d(Rational(keel::i64{1}));
    const int lin = static_cast<int>(nextU64(state) % 3);
    const int quad = static_cast<int>(nextU64(state) % 2);
    for (int i = 0; i < lin; ++i) {
        const Rational r = rr(state, 6);
        const int m = 1 + static_cast<int>(nextU64(state) % 3);
        d = d * UPoly(keel::Array<Rational>{Rational(-r), Rational(keel::i64{1})}).pow_u64(m);
    }
    for (int i = 0; i < quad; ++i) {
        const Rational b = rr(state, 4);
        const Rational s = rr(state, 4).abs();
        if (s.is_zero())
            continue;
        // x^2 + b x + (b^2 + s^2)/4 has 4c - b^2 = s^2.
        const Rational c0 = (b * b + s * s) / Rational(keel::i64{4});
        const int m = 1 + static_cast<int>(nextU64(state) % 3);
        d = d * UPoly(keel::Array<Rational>{c0, b, Rational(keel::i64{1})}).pow_u64(m);
    }
    return d;
}

} // namespace

TEST_F(RatIntTest, FullIntegrationDoD)
{
    keel::u64 state = 0xFEEDFACE0DDBEAULL;
    for (int iter = 0; iter < 2000; ++iter) {
        UPoly den = randomDenominator(state);
        if (den.is_const() || den.is_zero())
            continue;
        const int nn = static_cast<int>(nextU64(state) % den.deg());
        keel::Array<Rational> nc;
        for (int i = 0; i <= nn; ++i)
            nc.push_back(rr(state, 6));
        UPoly num(std::move(nc));
        if (num.is_zero())
            continue;

        const Expr f = build(num, den);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        if (!r.is_proved()) {
            std::string yun;
            for (const UPoly &F : den.squarefree_decomposition())
                yun += std::string(" | ") + F.to_string().c_str();
            ADD_FAILURE() << "iter " << iter << " reason=" << r.reason.c_str()
                          << " f=" << c.to_string(f).c_str() << " yun:" << yun;
            return;
        }
        ASSERT_FALSE(r.antideriv.is_null());
    }
}

TEST_F(RatIntTest, FixedDemos)
{
    auto integrate = [&](const std::string &numCsv, const std::string &denCsv) {
        const Expr f = build(P(numCsv), P(denCsv));
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_TRUE(r.is_proved()) << r.reason.c_str();
        return r.is_proved() ? std::string(c.to_string(r.antideriv).as_ref()) : std::string("<failed>");
    };

    // ∫ dx/(x^2+1) = atan(x)
    EXPECT_EQ(integrate("1", "1,0,1"), "atan(x)");
    // ∫ x dx/(x^2+1) = (1/2) log(1 + x^2)
    EXPECT_EQ(integrate("0,1", "1,0,1"), "1/2*log(1 + x^2)");
    // ∫ dx/(x^3+x) = log(x) - (1/2) log(1 + x^2)
    EXPECT_EQ(integrate("1", "0,1,0,1"), "log(x) + -1/2*log(1 + x^2)");
    // ∫ dx/(x^2+1)^2 = x/(2(x^2+1)) + atan(x)/2
    EXPECT_EQ(integrate("1", "1,0,2,0,1"), "1/2*x*(1 + x^2)^-1 + 1/2*atan(x)");
    // ∫ x^3 dx = x^4/4
    EXPECT_EQ(integrate("0,0,0,1", "1"), "1/4*x^4");
    // ∫ dx/(4x^2+1) = atan(2x)/2
    EXPECT_EQ(integrate("1", "1,0,4"), "1/2*atan(2*x)");
}

TEST_F(RatIntTest, GroupedLogsByResidue)
{
    auto integrate = [&](const std::string &numCsv, const std::string &denCsv) {
        const Expr f = build(P(numCsv), P(denCsv));
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_TRUE(r.is_proved()) << r.reason.c_str();
        return r.is_proved() ? std::string(c.to_string(r.antideriv).as_ref()) : std::string("<failed>");
    };

    // Equal residues at both poles group into one logarithm.
    EXPECT_EQ(integrate("3,2", "2,3,1"), "log(2 + x^2 + 3*x)");
    EXPECT_EQ(integrate("0,2", "-1,0,1"), "log(-1 + x^2)");
    // Rational residues over cubic denominators with a quadratic part.
    EXPECT_EQ(integrate("1", "0,1,0,1"), "log(x) + -1/2*log(1 + x^2)");
}

TEST_F(RatIntTest, ResultantTEvaluationAndResidues)
{
    keel::u64 state = 0x7EA15EEDBEEFCAULL;
    for (int iter = 0; iter < 2000; ++iter) {
        // Build S with distinct rational roots and chosen residues c_i:
        // A = sum c_i * S/(x - r_i) has residue c_i at r_i, so
        // squarefreePart(res(A - t*S', S)) is prod (t - c_i) over the
        // DISTINCT residues, up to a scalar.
        const int k = 1 + static_cast<int>(nextU64(state) % 3);
        std::vector<Rational> roots, res;
        UPoly S(Rational(keel::i64{1}));
        for (int i = 0; i < k; ++i) {
            Rational r = rr(state, 6);
            Rational m = rr(state, 4);
            if (r.is_zero())
                r = Rational(keel::i64{1});
            bool dup = false;
            for (const Rational &w : roots)
                if (w == r)
                    dup = true;
            if (dup)
                continue;
            roots.push_back(r);
            res.push_back(m);
            S = S * UPoly(keel::Array<Rational>{Rational(-r), Rational(keel::i64{1})});
        }
        if (roots.empty())
            continue;

        UPoly A;
        for (keel::usize i = 0; i < roots.size(); ++i) {
            UPoly q, r2;
            UPoly::div_mod(S, UPoly(keel::Array<Rational>{Rational(-roots[i]),
                                                Rational(keel::i64{1})}),
                          q, r2);
            A = A + res[i] * q;
        }
        // Proper fraction (deg A < deg S by construction).

        const UPoly R = keel::cas::resultant_t(A, S.derivative(), S);

        // Evaluation identity at fresh points.
        for (int probe = 0; probe < 3; ++probe) {
            const Rational t = rr(state, 20);
            EXPECT_EQ(R.eval(t), UPoly::resultant(A - t * S.derivative(), S));
        }

        // Residue oracle: expected = prod over distinct residues (t - c).
        UPoly expected(Rational(keel::i64{1}));
        for (keel::usize i = 0; i < roots.size(); ++i) {
            bool seen = false;
            for (keel::usize j = 0; j < i; ++j)
                if (res[j] == res[i])
                    seen = true;
            if (seen)
                continue;
            expected = expected * UPoly(keel::Array<Rational>{
                Rational(-res[i]), Rational(keel::i64{1})});
        }
        const UPoly Rsq = R.squarefree_part();
        if (expected.is_const()) {
            EXPECT_TRUE(Rsq.is_const());
        } else {
            ASSERT_EQ(Rsq * expected.lc(), expected * Rsq.lc())
                << "R=" << R.to_string().c_str() << " expected=" << expected.to_string().c_str();
        }
    }
}

TEST_F(RatIntTest, QuadraticResidueForms)
{
    auto integrate = [&](const std::string &numCsv, const std::string &denCsv) {
        const Expr f = build(P(numCsv), P(denCsv));
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_TRUE(r.is_proved()) << r.reason.c_str();
        return r.is_proved() ? std::string(c.to_string(r.antideriv).as_ref()) : std::string("<failed>");
    };

    // Complex residue pair, non-square discriminant complement:
    // int dx/(x^2+2) = atan(x/sqrt(2))/sqrt(2).
    const std::string s1 = integrate("1", "2,0,1");
    EXPECT_NE(s1.find("atan"), std::string::npos);
    // Real residue pair: int dx/(x^2-2) = sqrt2/4 log(x-sqrt2) - sqrt2/4 log(x+sqrt2).
    const std::string s2 = integrate("1", "-2,0,1");
    EXPECT_NE(s2.find("log"), std::string::npos);
    EXPECT_NE(s2.find("2^(1/2)"), std::string::npos);
    // Mixed linear x quadratic: still fully proved.
    EXPECT_NE(integrate("1", "-2,-1,1").find("log"), std::string::npos);
    // Square complement stays rational and clean.
    EXPECT_EQ(integrate("1", "1,0,1"), "atan(x)");
    EXPECT_EQ(integrate("1", "1,0,4"), "1/2*atan(2*x)");
}

TEST_F(RatIntTest, QuadraticResidueDoD)
{
    // Any quadratic denominator factor — any discriminant — must now
    // integrate with a certificate.
    keel::u64 state = 0x5AFED00DCAFEULL;
    for (int iter = 0; iter < 2000; ++iter) {
        const Rational b = rr(state, 5);
        Rational cc = rr(state, 5);
        if (b * b - Rational(keel::i64{4}) * cc == Rational(keel::i64{0}))
            cc = cc + Rational(keel::i64{1}); // keep squarefree
        keel::Array<Rational> dcs{cc, b, Rational(keel::i64{1})};
        if (nextU64(state) % 2 == 0) {
            const Rational r = rr(state, 5);
            // (x - r) coprime to the quadratic with high probability;
            // skip the rare collision by moving r off the roots.
            dcs = keel::Array<Rational>{
                -r * cc, cc - r * b, b - r, Rational(keel::i64{1})};
        }
        const UPoly den(std::move(dcs));
        if (den.is_zero() || den.is_const())
            continue;
        const int nn = static_cast<int>(nextU64(state) % den.deg());
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(state, 6));
        const UPoly num(std::move(ncs));
        if (num.is_zero())
            continue;

        const Expr f = build(num, den);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << "iter " << iter << " reason=" << r.reason.c_str()
                                << " f=" << c.to_string(f).c_str();
    }
}

TEST_F(RatIntTest, MultipleQuadraticResidueFactors) // guard for the closed bug
{
    // Two IRREDUCIBLE quadratics with NON-square discriminants in the
    // denominator: previously beyond reach (budget/single-quadratic
    // limits), now handled by the factorized residue pipeline.
    auto integrate = [&](const std::string &numCsv, const std::string &denCsv) {
        const Expr f = build(P(numCsv), P(denCsv));
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_TRUE(r.is_proved()) << r.reason.c_str();
        return r.is_proved() ? std::string(c.to_string(r.antideriv).as_ref()) : std::string("<failed>");
    };
    // 1/((x^2+2)(x^2+3)): residues involve sqrt(2), sqrt(3) — real
    // quadratic residue pairs on BOTH factors.
    EXPECT_NE(integrate("1", "6,0,5,0,1").find("atan"), std::string::npos);
    // DoD-style: linear x two different quadratics with multiplicities.
    keel::u64 state = 0x51CE0FFEE42ULL;
    for (int iter = 0; iter < 500; ++iter) {
        const Rational b1 = rr(state, 4), c1v = rr(state, 4);
        const Rational b2 = rr(state, 4), c2v = rr(state, 4);
        // require irreducible quadratics with negative discriminants
        if (b1 * b1 - 4 * c1v >= 0 || b2 * b2 - 4 * c2v >= 0)
            continue;
        const UPoly q1(keel::Array<Rational>{c1v, b1, Rational(keel::i64{1})});
        const UPoly q2(keel::Array<Rational>{c2v, b2, Rational(keel::i64{1})});
        const Rational r = rr(state, 4);
        const UPoly lin(keel::Array<Rational>{Rational(-r), Rational(keel::i64{1})});
        UPoly den = q1 * q2;
        if (nextU64(state) % 2 == 0)
            den = den * lin;
        const int nn = static_cast<int>(nextU64(state) % den.deg());
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(state, 5));
        const UPoly num(std::move(ncs));
        if (num.is_zero())
            continue;
        const Expr f = build(num, den);
        const keel::cas::RationalIntegral ri =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(ri.is_proved()) << "iter " << iter << " reason=" << ri.reason.c_str()
                                 << " f=" << c.to_string(f).c_str();
    }
}

TEST_F(RatIntTest, CubicResidueRootOfForms)
{
    // Degree >= 3 irreducible denominators now integrate with RootOf
    // atoms; property over random irreducible cubics times linear powers.
    keel::u64 state = 0xC0FFEEBADFACEULL;
    int provedCount = 0, total = 0;
    std::string lastReason;
    while (total < 40) {
        const Rational b = rr(state, 4);
        Rational cc = rr(state, 4);
        // keep the cubic irreducible (no rational root)
        bool red = false;
        for (keel::i64 r0 = -12; r0 <= 12; ++r0)
            if (((cc + b * r0 + r0 * r0 * r0) == 0)) { red = true; break; }
        if (red)
            continue;
        const UPoly den(keel::Array<Rational>{cc, b, Rational(keel::i64{0}),
                                              Rational(keel::i64{1})}); // x^3 + b x + cc
        if (den.is_zero())
            continue;
        const int nn = static_cast<int>(nextU64(state) % 3);
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(state, 5));
        const UPoly num(std::move(ncs));
        if (num.is_zero())
            continue;
        const Expr f = build(num, den);
        const keel::cas::RationalIntegral r = keel::cas::integrate_rational(c, f, x);
        ++total;
        if (r.is_proved()) {
            ++provedCount;
        } else {
            lastReason = std::string(r.reason.as_ref());
        }
    }
    if (provedCount <= total / 2)
        ADD_FAILURE() << "only " << provedCount << "/" << total << " proved; last reason: "
                      << lastReason;
    (void)0;
}

TEST_F(RatIntTest, TwoCubicResidueFactors)
{
    // TWO different irreducible cubics in the denominator — the
    // Norm-subtraction loop must process both factors and leave nothing.
    auto integrate = [&](const std::string &numCsv, const std::string &denCsv) {
        const Expr f = build(P(numCsv), P(denCsv));
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_TRUE(r.is_proved()) << r.reason.c_str();
        return r.is_proved() ? std::string(c.to_string(r.antideriv).as_ref()) : std::string("<failed>");
    };
    // (x^3+2)(x^3+3): both irreducible, residues in two different
    // degree-3 extensions.
    EXPECT_NE(integrate("1", "6,0,0,5,0,0,1").find("RootOf"), std::string::npos);
    // Property: random pairs of irreducible cubics with random numerators.
    keel::u64 state = 0xB16C0FFEE5A11ULL;
    int proved = 0, total = 0;
    while (total < 15) {
        auto irred = [&]() {
            while (true) {
                const Rational b = rr(state, 3);
                const Rational cc = rr(state, 3);
                bool red = false;
                for (keel::i64 r0 = -8; r0 <= 8; ++r0)
                    if (cc + b * r0 + r0 * r0 * r0 == 0)
                        red = true;
                if (!red)
                    return UPoly(keel::Array<Rational>{cc, b,
                        Rational(keel::i64{0}), Rational(keel::i64{1})});
            }
        };
        const UPoly q1 = irred(), q2 = irred();
        if (q1 == q2)
            continue;
        const UPoly den = q1 * q2;
        const int nn = static_cast<int>(nextU64(state) % 3);
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(state, 4));
        const UPoly num(std::move(ncs));
        if (num.is_zero())
            continue;
        const Expr f = build(num, den);
        const keel::cas::RationalIntegral r = keel::cas::integrate_rational(c, f, x);
        ++total;
        if (r.is_proved())
            ++proved;
    }
    EXPECT_GT(proved, total / 2) << "only " << proved << "/" << total << " proved";
}

TEST_F(RatIntTest, C1CompletenessDoD)
{
    // THE C1 capstone property: random products of linear, irreducible
    // quadratic (any discriminant) and irreducible cubic factors with
    // multiplicities — every integration must return PROVED_SYMBOLIC.
    // Covers all three residue classes in one denominator.
    keel::u64 state = 0xC1C0FFEE5EE0DULL;
    for (int iter = 0; iter < 200; ++iter) {
        UPoly den(Rational(keel::i64{1}));
        const int nLin = static_cast<int>(nextU64(state) % 3);
        const int nQuad = static_cast<int>(nextU64(state) % 2);
        const int nCub = static_cast<int>(nextU64(state) % 2);
        for (int i = 0; i < nLin; ++i) {
            Rational r = rr(state, 5);
            if (r.is_zero())
                r = Rational(keel::i64{1});
            const int m = 1 + static_cast<int>(nextU64(state) % 3);
            den = den * UPoly(keel::Array<Rational>{Rational(-r),
                Rational(keel::i64{1})}).pow_u64(m);
        }
        for (int i = 0; i < nQuad; ++i) {
            // random monic quadratic, no rational root
            while (true) {
                const Rational b = rr(state, 4);
                const Rational cc = rr(state, 4);
                bool red = false;
                for (keel::i64 r0 = -8; r0 <= 8; ++r0)
                    if (cc + b * r0 + r0 * r0 == 0)
                        red = true;
                if (!red) {
                    const int m = 1 + static_cast<int>(nextU64(state) % 2);
                    den = den * UPoly(keel::Array<Rational>{cc, b,
                        Rational(keel::i64{1})}).pow_u64(m);
                    break;
                }
            }
        }
        for (int i = 0; i < nCub; ++i) {
            while (true) {
                const Rational b = rr(state, 3);
                const Rational cc = rr(state, 3);
                bool red = false;
                for (keel::i64 r0 = -8; r0 <= 8; ++r0)
                    if (cc + b * r0 + r0 * r0 * r0 == 0)
                        red = true;
                if (!red) {
                    den = den * UPoly(keel::Array<Rational>{cc, b,
                        Rational(keel::i64{0}), Rational(keel::i64{1})});
                    break;
                }
            }
        }
        if (den.is_const() || den.deg() < 3)
            continue; // want genuinely mixed denominators
        const int nn = static_cast<int>(nextU64(state) % den.deg());
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(state, 5));
        const UPoly num(std::move(ncs));
        if (num.is_zero())
            continue;

        const Expr f = build(num, den);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << "iter " << iter << " reason=" << r.reason.c_str()
                                << " f=" << c.to_string(f).c_str();
    }
}

TEST_F(RatIntTest, HonestFailures)
{
    keel::cas::RationalIntegral r;

    // Not rational in x, exp(x), log(x)/x or sin/cos: sin(x)/x mixes
    // a bare x with trig (the sine integral, non-elementary).
    r = keel::cas::integrate_rational(c, c.div(c.func("sin", x), x), x);
    EXPECT_FALSE(r.is_proved());
    EXPECT_FALSE(r.reason.empty());

    // FLAGSHIP: int dx/(x^3+2) — residues in a degree-3 extension,
    // proved via the trace certificate with RootOf atoms.
    r = keel::cas::integrate_rational(
        c, build(P("1"), P("2,0,0,1")), x);
    if (r.is_proved()) {
        const std::string fs(c.to_string(r.antideriv).as_ref());
        EXPECT_NE(fs.find("RootOf"), std::string::npos) << fs;
        EXPECT_NE(fs.find("log"), std::string::npos) << fs;
    } else {
        ADD_FAILURE() << "x^3+2 regressed to Unevaluated: " << r.reason.c_str();
    }

    // FLAGSHIP: degree-4 irreducible residues — RootOf branch proves it.
    r = keel::cas::integrate_rational(
        c, build(P("1"), P("1,0,0,0,1")), x);
    if (r.is_proved()) {
        const std::string fs(c.to_string(r.antideriv).as_ref());
        EXPECT_NE(fs.find("RootOf"), std::string::npos) << fs;
        EXPECT_NE(fs.find("log"), std::string::npos) << fs;
    } else {
        ADD_FAILURE() << "x^4+1 regressed to Unevaluated: " << r.reason.c_str();
    }
}

TEST_F(RatIntTest, CertificateCatchesNothingOnZero)
{
    const keel::cas::RationalIntegral r =
        keel::cas::integrate_rational(c, c.zero(), x);
    EXPECT_TRUE(r.is_proved());
    EXPECT_EQ(c.to_string(r.antideriv), "0");
}

// ── C3 spike: rational functions of exp (t = e^x substitution) ──

TEST_F(RatIntTest, ExpRationalFixedVectors)
{
    struct Case
    {
        const char *f;
        const char *F;
    };
    const Case cases[] = {
        {"1/(exp(x)+1)", "log(exp(x)) + -log(1 + exp(x))"},
        {"1/(exp(x)^2+1)", "log(exp(x)) + -1/2*log(1 + exp(x)^2)"},
        {"exp(x)/(exp(x)^2+1)", "atan(exp(x))"},
        {"1/(exp(x)+exp(-x))", "atan(exp(x))"},
        {"exp(x)", "exp(x)"},
        {"exp(-2*x)", "-1/2*exp(x)^-2"},
    };
    for (const Case &k : cases) {
        const Expr f = keel::cas::parseExpr(c, k.f);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << k.f << ": " << r.reason.c_str();
        EXPECT_EQ(c.to_string(r.antideriv), k.F) << k.f;
    }
}

TEST_F(RatIntTest, ExpRationalHonestFailures)
{
    const char *bad[] = {
        "x*exp(x)",       // var outside exp
        "exp(x^2)",       // non-linear exponent
        "1/(exp(x/2)+1)", // fractional k: t^(1/2) not rational
        "exp(x)+x",
        "sin(x)/x",       // sine integral: bare x outside trig
        "log(exp(x)+1)+exp(x)",
    };
    for (const char *s : bad) {
        const Expr f = keel::cas::parseExpr(c, s);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_FALSE(r.is_proved()) << s;
        EXPECT_FALSE(r.reason.empty()) << s;
    }
}

TEST_F(RatIntTest, ExpRationalProperty)
{
    // Random rational R(t) -> R(e^x) integrates PROVED: the whole
    // rational kernel (Hermite/Trager/certificates) is exercised in
    // the t-world and the gate is the polynomial identity.
    keel::u64 st = 0xE9AC5EEDC0DEULL;
    for (int iter = 0; iter < 120; ++iter) {
        auto rr = [&](int lim) {
            const keel::i64 q = 1 + static_cast<keel::i64>(nextU64(st) % 3);
            const keel::i64 p =
                static_cast<keel::i64>(nextU64(st) % (2 * lim + 1)) - lim;
            return Rational(BigInt(p), BigInt(q));
        };
        const int dn = 1 + static_cast<int>(nextU64(st) % 3);
        keel::Array<Rational> dcs;
        for (int i = 0; i <= dn; ++i)
            dcs.push_back(rr(4));
        if (dcs.back().is_zero())
            dcs.back() = Rational(keel::i64{1});
        const int nn = static_cast<int>(nextU64(st) % (dn + 1));
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(4));
        const UPoly num(std::move(ncs)), den(std::move(dcs));
        const Expr R = build(num, den); // rational in x = a stand-in for t
        // rebuild R with x -> exp(x)
        const Expr expVar = c.func("exp", x);
        std::function<Expr(Expr)> sub = [&](Expr e) -> Expr {
            if (e == x)
                return expVar;
            switch (c.kind(e)) {
            case NodeKind::Number:
            case NodeKind::Symbol:
            case NodeKind::RootOf:
                return e;
            case NodeKind::Func:
                return c.func(c.func_name(e), sub(c.child(e, 0)));
            case NodeKind::Pow:
                return c.pow(sub(c.child(e, 0)), sub(c.child(e, 1)));
            default: {
                std::vector<Expr> kids;
                for (keel::usize i = 0; i < c.child_count(e); ++i)
                    kids.push_back(sub(c.child(e, i)));
                return c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids);
            }
            }
        };
        const Expr f = sub(R);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << c.to_string(f).c_str() << ": " << r.reason.c_str();
    }
}

// ── Second Liouvillian storey: rational functions of log ──

TEST_F(RatIntTest, LogRationalFixedVectors)
{
    struct Case
    {
        const char *f;
        const char *F;
    };
    const Case cases[] = {
        {"log(x)/x", "1/2*log(x)^2"},
        {"1/(x*log(x))", "log(log(x))"},
        {"1/(x*(1+log(x)))", "log(1 + log(x))"},
        {"(log(x))^3/x", "1/4*log(x)^4"},
        {"1/(x*(log(x)^2+1))", "atan(log(x))"},
    };
    for (const Case &k : cases) {
        const Expr f = keel::cas::parseExpr(c, k.f);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << k.f << ": " << r.reason.c_str();
        EXPECT_EQ(c.to_string(r.antideriv), k.F) << k.f;
    }
}

TEST_F(RatIntTest, LogRationalHonestFailures)
{
    const char *bad[] = {
        "log(x)",          // no 1/x Jacobian: not this storey
        "1/(x^2*log(x))",  // x beyond the Jacobian
        "log(x^2)",        // log of non-var: x survives
        "log(x)/x^2",
        "exp(x)+log(x)",   // genuinely mixed storeys
        "sin(x)+log(x)/x",
    };
    for (const char *s : bad) {
        const Expr f = keel::cas::parseExpr(c, s);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_FALSE(r.is_proved()) << s;
        EXPECT_FALSE(r.reason.empty()) << s;
    }
    // A nested-storey case that DOES integrate legitimately:
    // exp(log(x))/x == 1, and the composed substitution returns
    // exp(log(x)) whose derivative is exactly the integrand.
    const Expr nested = keel::cas::parseExpr(c, "exp(log(x))/x");
    const keel::cas::RationalIntegral nr =
        keel::cas::integrate_rational(c, nested, x);
    EXPECT_TRUE(nr.is_proved()) << nr.reason.c_str();
    EXPECT_EQ(c.to_string(nr.antideriv), "exp(log(x))");
}

TEST_F(RatIntTest, LogRationalProperty)
{
    // Random rational R(t); f = R(log x)/x must integrate PROVED via
    // the t = log x storey (kernel certificate + round-trip gate).
    keel::u64 st = 0x10CC0DE5EEDULL;
    for (int iter = 0; iter < 120; ++iter) {
        auto rr = [&](int lim) {
            const keel::i64 q = 1 + static_cast<keel::i64>(nextU64(st) % 3);
            const keel::i64 p =
                static_cast<keel::i64>(nextU64(st) % (2 * lim + 1)) - lim;
            return Rational(BigInt(p), BigInt(q));
        };
        const int dn = 1 + static_cast<int>(nextU64(st) % 3);
        keel::Array<Rational> dcs;
        for (int i = 0; i <= dn; ++i)
            dcs.push_back(rr(4));
        if (dcs.back().is_zero())
            dcs.back() = Rational(keel::i64{1});
        const int nn = static_cast<int>(nextU64(st) % (dn + 1));
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(4));
        const Expr R = build(UPoly(std::move(ncs)), UPoly(std::move(dcs))); // rational in x = t stand-in
        const Expr logVar = c.func("log", x);
        std::function<Expr(Expr)> sub = [&](Expr e) -> Expr {
            if (e == x)
                return logVar;
            switch (c.kind(e)) {
            case NodeKind::Number:
            case NodeKind::Symbol:
            case NodeKind::RootOf:
                return e;
            case NodeKind::Func:
                return c.func(c.func_name(e), sub(c.child(e, 0)));
            case NodeKind::Pow:
                return c.pow(sub(c.child(e, 0)), sub(c.child(e, 1)));
            default: {
                std::vector<Expr> kids;
                for (keel::usize i = 0; i < c.child_count(e); ++i)
                    kids.push_back(sub(c.child(e, i)));
                return c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids);
            }
            }
        };
        const Expr f = c.div(sub(R), x);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << c.to_string(f).c_str() << ": " << r.reason.c_str();
    }
}

// ── Trigonometric storey: rational functions of sin/cos (t = tan(x/2)) ──

TEST_F(RatIntTest, TanRationalFixedVectors)
{
    struct Case
    {
        const char *f;
        const char *F;
    };
    // The answers come back in tan(x/2) terms: the certificate is
    // exact (d/dx of the answer IS the integrand), while prettier
    // sin/cos/x forms are simplify's business, not the integrator's.
    const Case cases[] = {
        {"sin(x)", "-2*(1 + tan(1/2*x)^2)^-1"},
        {"tan(x)", "log(1 + tan(1/2*x)^2) + -log(-1 + tan(1/2*x)^2)"},
        {"1/(3+5*cos(x))",
         "-1/4*log(-2 + tan(1/2*x)) + 1/4*log(2 + tan(1/2*x))"},
        {"1/(1+sin(x))", "-2*(1 + tan(1/2*x))^-1"},
    };
    for (const Case &k : cases) {
        const Expr f = keel::cas::parseExpr(c, k.f);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << k.f << ": " << r.reason.c_str();
        EXPECT_EQ(c.to_string(r.antideriv), k.F) << k.f;
    }
}

TEST_F(RatIntTest, TanRationalHonestFailures)
{
    const char *bad[] = {
        "sin(2*x)",   // multiple angle: no rationalizing rewrite here
        "sin(x^2)",   // non-linear argument
        "x*sin(x)",   // bare x outside trig
        "exp(x)*sin(x)", // mixed storeys
        "asin(x)",    // inverse trig is a different storey
    };
    for (const char *s : bad) {
        const Expr f = keel::cas::parseExpr(c, s);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_FALSE(r.is_proved()) << s;
        EXPECT_FALSE(r.reason.empty()) << s;
    }
}

TEST_F(RatIntTest, TanRationalProperty)
{
    // Random rational R(sin x, cos x): build as polynomials in two
    // atoms, substitute into the integrand, expect PROVED.
    keel::u64 st = 0x7A0C5EEDULL;
    const Expr s = c.func("sin", x);
    const Expr co = c.func("cos", x);
    for (int iter = 0; iter < 100; ++iter) {
        auto rr = [&](int lim) {
            const keel::i64 q = 1 + static_cast<keel::i64>(nextU64(st) % 3);
            const keel::i64 p =
                static_cast<keel::i64>(nextU64(st) % (2 * lim + 1)) - lim;
            return Rational(BigInt(p), BigInt(q));
        };
        // num and den as polys in sin (outer) of poly in cos (inner),
        // small degrees to keep the t-degrees bounded.
        auto smallPoly = [&](const Expr &atom) {
            const int d = static_cast<int>(nextU64(st) % 3);
            std::vector<Expr> terms;
            for (int i = 0; i <= d; ++i)
                terms.push_back(c.mul({c.number(rr(3)),
                                       c.pow(atom, c.number(
                                           static_cast<keel::i64>(i)))}));
            return c.add(terms);
        };
        const Expr num = c.mul({smallPoly(s), smallPoly(co)});
        const Expr den = c.add({smallPoly(s), smallPoly(co),
                                c.number(keel::i64{2})});
        const Expr f = c.div(num, den);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << c.to_string(f).c_str() << ": " << r.reason.c_str();
    }
}

// ── factorExpr: factored canonical form of a rational function ──

TEST_F(RatIntTest, FactorExprVectors)
{
    struct Case
    {
        const char *f;
        const char *want;
    };
    const Case cases[] = {
        {"x^2-1", "(-1 + x)*(1 + x)"},
        {"2*x^2-8", "2*(-2 + x)*(2 + x)"}, // integer content in front
        {"(x^2+1)^2*(x-1/2)", "(1 + x^2)^2*(-1/2 + x)"}, // Pow < Add order
        {"x^2-2", "-2 + x^2"}, // irreducible: content 1, single factor
        {"(x-1)^3", "(-1 + x)^3"},
    };
    for (const Case &k : cases) {
        const Expr f = keel::cas::parseExpr(c, k.f);
        Expr out;
        ASSERT_TRUE(keel::cas::detail::factor_expr_into(c, f, x, out)) << k.f;
        EXPECT_EQ(c.to_string(out), k.want) << k.f;
    }
    // Non-rational input declines.
    Expr out;
    EXPECT_FALSE(keel::cas::detail::factor_expr_into(c, keel::cas::parseExpr(c, "sin(x)"), x, out));
    EXPECT_FALSE(keel::cas::detail::factor_expr_into(c, keel::cas::parseExpr(c, "1/(x+x^2) + sin(x)"), x, out));
}

TEST_F(RatIntTest, FactorExprRoundTripProperty)
{
    // Factoring a product of random irreducible-ish factors and
    // multiplying the result back must equal the input EXACTLY
    // (node identity through the canonical constructors).
    keel::u64 st = 0xFADEC0DE42ULL;
    for (int iter = 0; iter < 300; ++iter) {
        const int nf = 1 + static_cast<int>(nextU64(st) % 3);
        Expr e = c.number(Rational(
            BigInt(static_cast<keel::i64>(nextU64(st) % 5) + 1),
            BigInt(1)));
        for (int i = 0; i < nf; ++i) {
            const keel::i64 a =
                static_cast<keel::i64>(nextU64(st) % 11) - 5;
            const keel::i64 b =
                static_cast<keel::i64>(nextU64(st) % 11) - 5;
            e = c.mul({e, c.add({c.pow(x, c.number(keel::i64{2})),
                                 c.mul({c.number(a), x}),
                                 c.number(b)})});
        }
        Expr out;
        ASSERT_TRUE(keel::cas::detail::factor_expr_into(c, e, x, out)) << c.to_string(e).c_str();
        // Value identity: factor(e) evaluates to the same number.
        const Rational q(
            BigInt(static_cast<keel::i64>(nextU64(st) % 9) - 4),
            BigInt(1 + static_cast<keel::i64>(nextU64(st) % 4)));
        Rational v1, v2;
        ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, e, {{"x", q}}, v1));
        ASSERT_TRUE(keel::cas::detail::eval_exact_into(c, out, {{"x", q}}, v2));
        EXPECT_EQ(v1, v2) << c.to_string(e).c_str();
    }
}

// ── Radical storey: rational functions of x^(p/q), t = x^(1/L) ──

TEST_F(RatIntTest, RadicalFixedVectors)
{
    struct Case
    {
        const char *f;
        const char *F;
    };
    const Case cases[] = {
        {"x^(1/2)", "2/3*x^(3/2)"},
        {"1/(1+x^(1/3))",
         "-3*x^(1/3) + 3/2*x^(2/3) + 3*log(1 + x^(1/3))"},
        {"1/(x+x^(1/2))", "2*log(1 + x^(1/2))"},
    };
    for (const Case &k : cases) {
        const Expr f = keel::cas::parseExpr(c, k.f);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << k.f << ": " << r.reason.c_str();
        EXPECT_EQ(c.to_string(r.antideriv), k.F) << k.f;
    }
}

TEST_F(RatIntTest, RadicalHonestFailures)
{
    const char *bad[] = {
        "x^x",            // variable exponent
        "sin(x)^(1/2)",   // function base is not the variable
        "sin(x^(1/2))",   // var inside a function
        "x^(1/2)+log(x)", // mixed storeys
    };
    for (const char *s : bad) {
        const Expr f = keel::cas::parseExpr(c, s);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        EXPECT_FALSE(r.is_proved()) << s;
        EXPECT_FALSE(r.reason.empty()) << s;
    }
}

TEST_F(RatIntTest, RadicalProperty)
{
    // Random rational R(t) with small degrees; f = R(x^(1/q)) for a
    // random q in {2,3,4,6} must integrate PROVED via t = x^(1/q).
    keel::u64 st = 0xAD1CA1BEEF5ULL;
    for (int iter = 0; iter < 60; ++iter) {
        const int q = 2 + static_cast<int>(nextU64(st) % 4); // 2..5
        const Expr t = c.pow(x, c.number(
                                    Rational(BigInt(1),
                                             BigInt(static_cast<keel::i64>(q)))));
        auto rr = [&](int lim) {
            keel::i64 p = static_cast<keel::i64>(nextU64(st) % (2 * lim + 1)) - lim;
            if (p == 0)
                p = 1; // non-zero numerators: a zero leading term would
                       // degenerate the test fraction
            return Rational(
                BigInt(p),
                BigInt(1 + static_cast<keel::i64>(nextU64(st) % 3)));
        };
        const int dd = 1 + static_cast<int>(nextU64(st) % 2);
        std::vector<Expr> den;
        for (int i = 0; i <= dd; ++i)
            den.push_back(c.mul({c.number(rr(3)),
                                 c.pow(t, c.number(
                                              static_cast<keel::i64>(i)))}));
        den.push_back(c.number(keel::i64{1}));
        const int nn = static_cast<int>(nextU64(st) % (dd + 1));
        std::vector<Expr> num;
        for (int i = 0; i <= nn; ++i)
            num.push_back(c.mul({c.number(rr(3)),
                                 c.pow(t, c.number(
                                              static_cast<keel::i64>(i)))}));
        const Expr f = c.div(c.add(num), c.add(den));
        const keel::cas::RationalIntegral r =
            keel::cas::integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << "q=" << q << " " << c.to_string(f).c_str()
                                << ": " << r.reason.c_str();
    }
}

// ── Rioboo real forms (item 7, phase A): cubic fields ─────────

namespace {

// Test-only double evaluator: RootOf bisected on its isolating
// bracket (these tests use cubics with exactly one real root, so a
// sign-change scan on the Cauchy bound finds it uniquely).
double evalDouble(const Ctx &c, Expr e, double x)
{
    switch (c.kind(e)) {
    case NodeKind::Number: {
        return std::stod(std::string(c.number_value(e).num().to_string().as_ref())) /
               std::stod(std::string(c.number_value(e).den().to_string().as_ref()));
    }
    case NodeKind::Symbol:
        assert(c.symbol_name(e) == "x");
        return x;
    case NodeKind::RootOf: {
        const auto &poly = c.root_of_poly(e);
        auto pv = [&](double z) {
            double acc = 0, pw = 1;
            for (keel::usize i = 0; i < poly.size(); ++i) {
                acc += std::stod(std::string(poly[i].num().to_string().as_ref())) /
                       std::stod(std::string(poly[i].den().to_string().as_ref())) * pw;
                pw *= z;
            }
            return acc;
        };
        double lo = -1e6, hi = 1e6;
        while (pv(lo) > 0)
            lo *= 2;
        while (pv(hi) < 0)
            hi *= 2;
        while (hi - lo > 1e-14 * std::max(1.0, keel::abs(lo))) {
            const double mid = (lo + hi) / 2;
            (pv(mid) < 0 ? lo : hi) = mid;
        }
        return (lo + hi) / 2;
    }
    case NodeKind::Pow: {
        const double b = evalDouble(c, c.child(e, 0), x);
        const double p = evalDouble(c, c.child(e, 1), x);
        return keel::pow(b, p);
    }
    case NodeKind::Func: {
        const double a = evalDouble(c, c.child(e, 0), x);
        const keel::StringRef n = c.func_name(e);
        if (n == "log")
            return keel::log(a);
        if (n == "atan")
            return keel::atan(a);
        if (n == "exp")
            return keel::exp(a);
        if (n == "sin")
            return keel::sin(a);
        if (n == "cos")
            return keel::cos(a);
        if (n == "tan")
            return keel::tan(a);
        ADD_FAILURE() << "no double eval for " << n;
        return 0.0;
    }
    case NodeKind::Add:
    case NodeKind::Mul: {
        double acc = c.kind(e) == NodeKind::Add ? 0.0 : 1.0;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const double v = evalDouble(c, c.child(e, i), x);
            acc = c.kind(e) == NodeKind::Add ? acc + v : acc * v;
        }
        return acc;
    }
    }
    ADD_FAILURE() << "unevaluable node";
    return 0.0;
}

// NUMERIC DERIVATIVE CHECK of the emitted FORM (the Tier-1 gate
// certifies the rational Norm part; the FORM itself is checked
// here): central difference vs the integrand, relative tolerance.
void expectFormDerivativeMatches(const Ctx &c, Expr F, Expr f, double x0)
{
    const double h = 1e-6;
    const double dF = (evalDouble(c, F, x0 + h) - evalDouble(c, F, x0 - h)) /
                      (2 * h);
    const double fv = evalDouble(c, f, x0);
    EXPECT_NEAR(dF, fv, 1e-4 * std::max(1.0, keel::abs(fv)))
        << "x0=" << x0;
}

} // namespace

TEST_F(RatIntTest, RiobooCubicOneRealRoot)
{
    // int dx/(x^3+2): the flagship - real form with atan, PROVED,
    // and the form differentiates back to the integrand numerically.
    const Expr f = build(P("1"), P("2,0,0,1"));
    const keel::cas::RationalIntegral r = integrate_rational(c, f, x);
    ASSERT_TRUE(r.is_proved()) << r.reason.c_str();
    const std::string form(c.to_string(r.antideriv).as_ref());
    EXPECT_NE(form.find("atan"), std::string::npos)
        << "Rioboo form must carry an atan term";
    // No complex-pair RootOf atoms remain: exactly ONE RootOf index
    // (the real root) may appear.
    EXPECT_EQ(form.find("RootOf(1*z^3 + 0*z^2 + 0*z + -1/108, 1)"),
              std::string::npos);
    EXPECT_EQ(form.find("RootOf(1*z^3 + 0*z^2 + 0*z + -1/108, 2)"),
              std::string::npos);
    expectFormDerivativeMatches(c, r.antideriv, f, 0.7);
    expectFormDerivativeMatches(c, r.antideriv, f, 1.9);
    expectFormDerivativeMatches(c, r.antideriv, f, 4.2);
}

TEST_F(RatIntTest, RiobooCubicVariant)
{
    // int dx/(x^3+3x+5): irreducible (no rational root), one real
    // root (discriminant -783 < 0) - the Rioboo path.
    const Expr f = build(P("1"), P("5,3,0,1"));
    const keel::cas::RationalIntegral r = integrate_rational(c, f, x);
    ASSERT_TRUE(r.is_proved()) << r.reason.c_str();
    EXPECT_NE(c.to_string(r.antideriv).find("atan"), keel::kInvalidIndex);
    expectFormDerivativeMatches(c, r.antideriv, f, 0.5);
    expectFormDerivativeMatches(c, r.antideriv, f, 2.1);
}

TEST_F(RatIntTest, RiobooCubicThreeRealRootsUnchanged)
{
    // x^3-3x+1: irreducible with THREE real roots (disc 81 > 0) -
    // no pair to rewrite; the general emission stays (already real).
    const Expr f = build(P("1"), P("1,-3,0,1"));
    const keel::cas::RationalIntegral r = integrate_rational(c, f, x);
    ASSERT_TRUE(r.is_proved()) << r.reason.c_str();
    // all three RootOf indices of the RESIDUE polynomial appear
    // (all roots real; the residue poly here is z^3 - z/9 + 1/81)
    const std::string form(c.to_string(r.antideriv).as_ref());
    for (int i = 0; i < 3; ++i) {
        EXPECT_NE(form.find("RootOf(1*z^3 + 0*z^2 + -1/9*z + 1/81, " +
                            std::to_string(i) + ")"),
                  std::string::npos);
    }
    EXPECT_EQ(form.find("atan"), std::string::npos);
}

// ── Tier-2a: certified interval audit of the form ──────────────

TEST_F(RatIntTest, Tier2aTinyBaseFractionalPower)
{
    // Guard for bugs (closed with v0.1.0):
    // tier2a-zero-divisor-fractional-pow. Two defects interacted
    // here: (1) qRoot bisected toward the root of r/r.den^(q-1) for
    // non-integer rationals (wrong root), and (2) a negative
    // fractional power divided by a zero-lower-end root enclosure
    // (Debug assert / Release UB). Shapes: f = x^(k-1) * (x^k)^(-1/2),
    // F = (2/k) * (x^k)^(1/2) - exact derivative pair.
    const auto build = [](Ctx &cx, int k) {
        const Expr v = cx.symbol("x");
        const Expr f =
            cx.mul({cx.pow(v, cx.number(keel::i64{k - 1})),
                    cx.pow(cx.pow(v, cx.number(keel::i64{k})),
                           cx.number(Rational(keel::i64{-1}, BigInt(2))))});
        const Expr F =
            cx.mul({cx.number(Rational(keel::i64{2}, BigInt(k))),
                    cx.pow(cx.pow(v, cx.number(keel::i64{k})),
                           cx.number(Rational(keel::i64{1}, BigInt(2))))});
        return std::make_pair(f, F);
    };
    // k = 30: every sample point's base has its root reachable
    // within the 24 bisection steps -> the corrected qRoot yields
    // proper enclosures and the exact pair must be Match (with the
    // old wrong-root comparison this collapsed to Unknown).
    {
        Ctx c3;
        const auto [f3, F3] = build(c3, 30);
        EXPECT_EQ(keel::cas::tier2a_form_check(c3, F3, f3, c3.symbol("x")),
                  keel::cas::Tier2aStatus::Match);
    }
    // k = 60: bases at x0 = 1/2 (2^-60), 3, 17/6 and 9/2 have roots
    // beyond the 24-step reach -> those points are SKIPPED (only 5/4
    // and 3/2 stay usable -> Unknown). Before the guard this was the
    // division-by-zero-enclosure crash in Debug.
    {
        Ctx c3;
        const auto [f3, F3] = build(c3, 60);
        EXPECT_EQ(keel::cas::tier2a_form_check(c3, F3, f3, c3.symbol("x")),
                  keel::cas::Tier2aStatus::Unknown);
    }
}

TEST_F(RatIntTest, Tier2aStatuses)
{
    Ctx c2;
    const Expr v2 = c2.symbol("x");
    // Match: F = atan(x), F' = 1/(1+x^2) == f.
    {
        const Expr f = c2.div(c2.number(keel::i64{1}),
                              c2.add({c2.pow(v2, c2.number(keel::i64{2})),
                                      c2.number(keel::i64{1})}));
        const Expr F = c2.func("atan", v2);
        EXPECT_EQ(keel::cas::tier2a_form_check(c2, F, f, v2),
                  keel::cas::Tier2aStatus::Match);
    }
    // Mismatch: F' = 1/(2(1+x^2)) against 2/(1+x^2) - factor 4.
    {
        const Expr f = c2.div(c2.number(keel::i64{2}),
                              c2.add({c2.pow(v2, c2.number(keel::i64{2})),
                                      c2.number(keel::i64{1})}));
        const Expr F = c2.mul({c2.number(Rational(keel::i64{1}, BigInt(2))),
                               c2.func("atan", v2)});
        EXPECT_EQ(keel::cas::tier2a_form_check(c2, F, f, v2),
                  keel::cas::Tier2aStatus::Mismatch);
    }
    // Unknown: transcendental integrand (Func outside the fragment).
    {
        const Expr f = c2.func("exp", v2);
        const Expr F = c2.func("exp", v2);
        EXPECT_EQ(keel::cas::tier2a_form_check(c2, F, f, v2), keel::cas::Tier2aStatus::Unknown);
    }
    // Algebraic fragment with sqrt: F = sqrt(x) vs f = 1/(2 sqrt(x)).
    {
        const Expr F = c2.pow(v2, c2.number(Rational(keel::i64{1}, BigInt(2))));
        const Expr f = c2.mul({c2.number(Rational(keel::i64{1}, BigInt(2))),
                               c2.pow(v2, c2.number(Rational(keel::i64{-1},
                                                             BigInt(2))))});
        EXPECT_EQ(keel::cas::tier2a_form_check(c2, F, f, v2), keel::cas::Tier2aStatus::Match);
    }
}

TEST_F(RatIntTest, Tier2aRealFormsProperty)
{
    // Every PROVED Rioboo form must be interval-audited Match: the
    // runtime gate already refuses Mismatch (an honest Unevaluated),
    // so proved() here implies the audit passed; this property makes
    // the implication explicit over random cubics.
    keel::u64 st = 0x7192A5EEDULL;
    for (int iter = 0; iter < 100; ++iter) {
        const Rational b = rr(st, 4);
        const Rational cc = rr(st, 4);
        // irreducible (no rational root among small candidates)
        bool red = false;
        for (keel::i64 r0 = -8; r0 <= 8; ++r0)
            if (cc + b * Rational(r0) + Rational(r0 * r0 * r0) == 0)
                red = true;
        if (red)
            continue;
        const UPoly den({cc, b, Rational(keel::i64{0}),
                         Rational(keel::i64{1})});
        const Expr f = build(P("1"), den);
        const keel::cas::RationalIntegral r = integrate_rational(c, f, x);
        ASSERT_TRUE(r.is_proved()) << r.reason.c_str();
        // Tier-2a re-run explicitly (Match for the algebraic form).
        EXPECT_EQ(keel::cas::tier2a_form_check(c, r.antideriv, f, x), keel::cas::Tier2aStatus::Match)
            << c.to_string(f).c_str();
    }
}

// ── Unified integrate cascade & Budget threading (item 34) ──────

TEST_F(RatIntTest, UnifiedIntegrateCascade)
{
    struct Case
    {
        const char *expr;
    };
    const Case cases[] = {
        // Pure Rubi 1.1 binomials (algebraic radicals, half-integer powers, symbolic params)
        {"(2 + 3*x)^(-3/2)"},
        {"x*(2 + 3*x^2)^(1/2)"},
        {"(1 + x)^(-1/2)*(4 + x)^(-1/2)"},
        {"1/(a + b*x)"},
        // Pure algebraic / Liouvillian storeys (outside Rubi 1.1)
        {"1/(x^3 + 2)"},
        {"exp(x)/(1 + exp(2*x))"},
        {"1/(x*(1 + log(x)^2))"},
        {"1/(2 + cos(x))"},
        {"1/(1 + x^(1/3))"},
        // Symbolic constant factor times Liouvillian storey
        {"a*exp(x)/(1 + exp(x))"},
        // Mixed sum of Rubi binomial radical + Liouvillian exponential + Rioboo cubic
        {"(1 + 2*x)^(-3/2) + exp(x)/(1 + exp(x)) + 1/(x^3 + 2)"},
        // Rubi R3-R5 trinomials, IBP exponentials/logs, trig, inverse trig, hyperbolics
        {"(1 + x + x^2)^(-1/2)"},
        {"x^2*exp(2*x)"},
        {"x^2*log(x)"},
        {"sin(x)^3"},
        {"sec(x)^3"},
        {"x*asin(x)"},
        {"x^2*atan(x)"},
        {"x*sinh(x)"},
        {"x*asinh(x)"},
    };
    for (const Case &tc : cases) {
        const Expr f = keel::cas::parseExpr(c, tc.expr);
        keel::cas::Budget budget(10000, 64 * 1024 * 1024);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate(c, f, x, &budget);
        ASSERT_TRUE(r.is_proved()) << tc.expr << ": " << r.reason.c_str();
        EXPECT_FALSE(r.antideriv.is_null()) << tc.expr;
        EXPECT_TRUE(budget.is_ok()) << tc.expr;
        EXPECT_GT(budget.steps_used(), 0u) << tc.expr;
    }
}

TEST_F(RatIntTest, BudgetExhaustionStopsCleanly)
{
    const Expr fRubi =
        keel::cas::parseExpr(c, "(1 + 2*x)^2*(3 + x)*(4 + x)");
    {
        // Step budget of 1 is enough to enter, but not enough to complete
        // multi-step expansion + integration.
        keel::cas::Budget stepBudget(1, 64 * 1024 * 1024);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate(c, fRubi, x, &stepBudget);
        EXPECT_FALSE(r.is_proved());
        EXPECT_EQ(stepBudget.status(),
                  keel::cas::BudgetStatus::StepExhausted);
        EXPECT_EQ(r.reason, "step budget exhausted");
    }
    {
        // Tiny arena byte budget triggers ArenaExhausted cleanly.
        keel::cas::Budget arenaBudget(10000, 16);
        const keel::cas::RationalIntegral r =
            keel::cas::integrate(c, fRubi, x, &arenaBudget);
        EXPECT_FALSE(r.is_proved());
        EXPECT_EQ(arenaBudget.status(),
                  keel::cas::BudgetStatus::ArenaExhausted);
        EXPECT_EQ(r.reason, "arena byte budget exhausted");
    }
}

// ── Definite integration & improper integrals (item 44) ─────────

TEST_F(RatIntTest, DefiniteIntegrateFixedVectors)
{
    struct Case {
        const char *f;
        const char *a;
        const char *b;
        const char *expected;
    };
    const Case cases[] = {
        // Proper polynomial & rational
        {"x^2", "0", "1", "1/3"},
        {"1/(1 + x^2)", "0", "1", "1/4*pi"},
        {"1/(1 + x^2)", "-1", "1", "1/2*pi"},
        {"x/(1 + x^2)", "0", "1", "1/2*log(2)"},
        {"1/x", "1", "2", "log(2)"},
        {"1/x", "-2", "-1", "-log(2)"},
        // Trig & exponential
        {"sin(x)", "0", "pi", "2"},
        {"cos(x)", "0", "pi/2", "1"},
        {"sec(x)^2", "0", "pi/4", "1"},
        {"exp(x)", "0", "1", "-1 + exp(1)"},
        {"x*log(x)", "0", "1", "-1/4"},
        // Improper at +inf / -inf
        {"exp(-x)", "0", "inf", "1"},
        {"x*exp(-x)", "0", "inf", "1"},
        {"x^2*exp(-x)", "0", "inf", "2"},
        {"exp(-2*x)*cos(x)", "0", "inf", "2/5"},
        {"exp(-2*x)*sin(x)", "0", "inf", "1/5"},
        {"1/(1 + x^2)", "0", "inf", "1/2*pi"},
        {"1/(1 + x^2)", "-inf", "inf", "pi"},
        {"1/((x + 1)*(x + 2))", "0", "inf", "log(2)"},
        {"1/x^2", "1", "inf", "1"},
        {"exp(x)", "-inf", "0", "1"},
        // Weakly singular endpoints
        {"x^(-1/2)", "0", "1", "2"},
        {"(1 - x)^(-1/2)", "0", "1", "2"},
        {"(1 - x^2)^(-1/2)", "0", "1", "1/2*pi"},
        // Removable interior singularity
        {"(x^2 - 1)/(x - 1)", "0", "2", "4"},
        // Reversed and equal bounds
        {"x^2", "1", "0", "-1/3"},
        {"sin(x^2)", "5", "5", "0"},
    };

    for (const auto &tc : cases) {
        const Expr f = keel::cas::parseExpr(c, tc.f);
        const Expr a = keel::cas::parseExpr(c, tc.a);
        const Expr b = keel::cas::parseExpr(c, tc.b);
        const Expr want = c.simplify(keel::cas::parseExpr(c, tc.expected));
        const keel::cas::DefiniteIntegral r =
            keel::cas::definite_integrate(c, f, x, a, b);
        ASSERT_TRUE(r.is_proved())
            << "f = " << tc.f << " on [" << tc.a << ", " << tc.b
            << "]: " << r.reason.c_str();
        const Expr diff = c.simplify(c.add({r.value, c.neg(want)}));
        EXPECT_EQ(diff, c.zero())
            << "f = " << tc.f << " on [" << tc.a << ", " << tc.b << "]"
            << "\n  got:  " << c.to_string(r.value).c_str()
            << "\n  want: " << c.to_string(want).c_str();
    }
}

TEST_F(RatIntTest, DefiniteIntegrateDivergentAndHonestFailures)
{
    struct DivCase {
        const char *f;
        const char *a;
        const char *b;
    };
    const DivCase divCases[] = {
        {"1/x^2", "-1", "1"},          // interior pole at x = 0
        {"1/x", "-1", "1"},            // interior pole at x = 0
        {"1/(x - 1)^2", "0", "2"},     // interior pole at x = 1
        {"1/x", "0", "1"},             // endpoint logarithmic divergence at x = 0
        {"1/x^2", "0", "1"},           // endpoint pole at x = 0
        {"1/x", "1", "inf"},           // divergent at +inf
    };

    for (const auto &tc : divCases) {
        const Expr f = keel::cas::parseExpr(c, tc.f);
        const Expr a = keel::cas::parseExpr(c, tc.a);
        const Expr b = keel::cas::parseExpr(c, tc.b);
        const keel::cas::DefiniteIntegral r =
            keel::cas::definite_integrate(c, f, x, a, b);
        EXPECT_EQ(r.status, keel::cas::DefiniteIntegral::Status::Divergent)
            << "expected Divergent for " << tc.f << " on [" << tc.a << ", "
            << tc.b << "], got status=" << static_cast<int>(r.status)
            << " reason=" << r.reason.c_str();
    }
}

TEST_F(RatIntTest, DefiniteIntegrateAdditivityAndOrientationProperty)
{
    keel::u64 st = 0xDEF147E01ULL;
    for (int iter = 0; iter < 60; ++iter) {
        std::vector<Expr> terms;
        for (int d = 0; d <= 3; ++d) {
            terms.push_back(c.mul({c.number(rr(st, 5)),
                                   c.pow(x, c.number(static_cast<keel::i64>(d)))}));
        }
        const Expr f = c.add(terms);
        const Expr a = c.number(rr(st, 4));
        const Expr b = c.number(rr(st, 4));
        const Expr m = c.number(rr(st, 4));

        const auto rab = keel::cas::definite_integrate(c, f, x, a, b);
        const auto rba = keel::cas::definite_integrate(c, f, x, b, a);
        const auto ram = keel::cas::definite_integrate(c, f, x, a, m);
        const auto rmb = keel::cas::definite_integrate(c, f, x, m, b);
        ASSERT_TRUE(rab.is_proved());
        ASSERT_TRUE(rba.is_proved());
        ASSERT_TRUE(ram.is_proved());
        ASSERT_TRUE(rmb.is_proved());

        EXPECT_EQ(c.expand(c.add({rab.value, rba.value})), c.zero());
        EXPECT_EQ(c.expand(c.add({ram.value, rmb.value, c.neg(rab.value)})),
                  c.zero());
    }
}

TEST_F(RatIntTest, SpecialFunctionsIndefiniteAndDefinite)
{
    // 1. Parity & complement simplifications and numerical evaluations
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "erf(-x) + erf(x)")),
              c.zero());
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "erfi(-x) + erfi(x)")),
              c.zero());
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "Si(-x) + Si(x)")),
              c.zero());
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "FresnelS(-x) + FresnelS(x)")),
              c.zero());
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "FresnelC(-x) + FresnelC(x)")),
              c.zero());
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "erf(x) + erfc(x)")),
              c.one());
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "1 - erf(x)")),
              keel::cas::parseExpr(c, "erfc(x)"));
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "1 - erfc(x)")),
              keel::cas::parseExpr(c, "erf(x)"));

    double dVal = 0.0;
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "erfi(1)"), {}, dVal));
    EXPECT_NEAR(dVal, 1.6504257587975429, 1e-12);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "Ei(1)"), {}, dVal));
    EXPECT_NEAR(dVal, 1.8951178163559368, 1e-12);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "Ei(-1)"), {}, dVal));
    EXPECT_NEAR(dVal, -0.21938393439552027, 1e-12);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "li(2)"), {}, dVal));
    EXPECT_NEAR(dVal, 1.0451637801174928, 1e-12);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "Si(1)"), {}, dVal));
    EXPECT_NEAR(dVal, 0.9460830703671830, 1e-12);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "Ci(1)"), {}, dVal));
    EXPECT_NEAR(dVal, 0.33740392290096813, 1e-12);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "FresnelS(1)"), {}, dVal));
    EXPECT_NEAR(dVal, 0.43825914739035476, 1e-12);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "FresnelC(1)"), {}, dVal));
    EXPECT_NEAR(dVal, 0.7798934003768228, 1e-12);

    // 2. Indefinite special-function integrals with symbolic certificate D(F) == f
    const char *indefCases[] = {
        "exp(-x^2)",
        "exp(-3*x^2 + 2*x - 1)",
        "(x^2 + 2*x + 3)*exp(-x^2)",
        "exp(x^2)",
        "(x^2 - 1)*exp(2*x^2)",
        "exp(x)/x",
        "exp(2*x + 1)/(x + 3)",
        "exp(x)/x^2",
        "(x^2 + x + 1)*exp(x)/x",
        "1/log(x)",
        "1/log(3*x + 2)",
        "x/log(x)",
        "sin(x)/x",
        "sin(3*x)/x",
        "cos(x)/x",
        "cos(2*x)/x",
        "sin(x)/x^2",
        "cos(x)/x^2",
        "sin(x^2)",
        "cos(x^2)",
        "sin(1/2*pi*x^2)",
        "cos(1/2*pi*x^2)",
        "(x^2 + 1)*sin(x^2)",
        "(x^2 + 1)*cos(x^2)",
    };

    for (const char *src : indefCases) {
        const Expr f = keel::cas::parseExpr(c, src);
        const keel::cas::RationalIntegral r = keel::cas::integrate(c, f, x);
        ASSERT_TRUE(r.is_proved()) << "failed to integrate: " << src
                                << " (" << r.reason.c_str() << ")";
        const Expr diffErr = c.simplify(c.add({c.diff(r.antideriv, x), c.neg(f)}));
        EXPECT_TRUE(!diffErr.is_null() && c.is_zero(diffErr))
            << "certificate failed for " << src
            << ": F = " << c.to_string(r.antideriv).c_str()
            << ", diffErr = " << c.to_string(diffErr).c_str();
    }

    // 3. Definite Gaussian, Dirichlet, and Fresnel integrals
    struct DefCase
    {
        const char *f;
        const char *a;
        const char *b;
        const char *expected;
    };
    const DefCase defCases[] = {
        {"exp(-x^2)", "-inf", "inf", "pi^(1/2)"},
        {"exp(-x^2)", "0", "inf", "1/2*pi^(1/2)"},
        {"x^2*exp(-x^2)", "-inf", "inf", "1/2*pi^(1/2)"},
        {"x^2*exp(-x^2)", "0", "inf", "1/4*pi^(1/2)"},
        {"exp(-4*x^2)", "-inf", "inf", "1/2*pi^(1/2)"},
        {"sin(x)/x", "0", "inf", "1/2*pi"},
        {"sin(x)/x", "-inf", "inf", "pi"},
        {"sin(3*x)/x", "0", "inf", "1/2*pi"},
        {"sin(-3*x)/x", "0", "inf", "-1/2*pi"},
        {"sin(1/2*pi*x^2)", "0", "inf", "1/2"},
        {"cos(1/2*pi*x^2)", "0", "inf", "1/2"},
        {"sin(x^2)", "0", "inf", "1/2*2^(-1/2)*pi^(1/2)"},
        {"cos(x^2)", "0", "inf", "1/2*2^(-1/2)*pi^(1/2)"},
    };
    for (const auto &tc : defCases) {
        const Expr f = keel::cas::parseExpr(c, tc.f);
        const Expr a = keel::cas::parseExpr(c, tc.a);
        const Expr b = keel::cas::parseExpr(c, tc.b);
        const Expr expVal = keel::cas::parseExpr(c, tc.expected);
        const keel::cas::DefiniteIntegral r =
            keel::cas::definite_integrate(c, f, x, a, b);
        ASSERT_TRUE(r.is_proved())
            << "definiteIntegrate failed for " << tc.f << " on [" << tc.a
            << ", " << tc.b << "]: " << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(expVal)})), c.zero())
            << "for " << tc.f << ": got " << c.to_string(r.value).c_str()
            << ", expected " << c.to_string(expVal).c_str();
    }

    // Symbolic parameter Gaussian and Dirichlet with AssumeDomain::Positive
    c.assume("a", keel::cas::AssumeDomain::Positive);
    const auto gaussSym = keel::cas::definite_integrate(
        c, keel::cas::parseExpr(c, "exp(-a*x^2)"), x,
        keel::cas::parseExpr(c, "-inf"), keel::cas::parseExpr(c, "inf"));
    ASSERT_TRUE(gaussSym.is_proved()) << gaussSym.reason.c_str();
    EXPECT_EQ(
        c.simplify(c.add({gaussSym.value,
                          c.neg(keel::cas::parseExpr(c, "a^(-1/2)*pi^(1/2)"))})),
        c.zero());

    const auto dirichSym = keel::cas::definite_integrate(
        c, keel::cas::parseExpr(c, "sin(a*x)/x"), x, c.zero(),
        keel::cas::parseExpr(c, "inf"));
    ASSERT_TRUE(dirichSym.is_proved()) << dirichSym.reason.c_str();
    EXPECT_EQ(
        c.simplify(c.add({dirichSym.value,
                          c.neg(keel::cas::parseExpr(c, "1/2*pi"))})),
        c.zero());
    c.clear_assumptions();
}

TEST_F(RatIntTest, ContourDefiniteIntegralsUnitCircleAndJordan)
{
    struct ContourCase
    {
        const char *f;
        const char *a;
        const char *b;
        const char *expected;
    };
    const ContourCase cases[] = {
        // 1. Unit-circle rational trigonometric integrals on [0, 2*pi], [-pi, pi], [0, pi]
        {"1/(2 + cos(x))", "0", "2*pi", "2*3^(-1/2)*pi"},
        {"1/(2 + cos(x))", "-pi", "pi", "2*3^(-1/2)*pi"},
        {"1/(2 + cos(x))", "0", "pi", "3^(-1/2)*pi"},
        {"1/(2 + sin(x))", "0", "2*pi", "2*3^(-1/2)*pi"},
        {"1/(5 - 3*cos(x))", "0", "2*pi", "1/2*pi"},
        {"cos(2*x)/(5 - 4*cos(x))", "0", "2*pi", "1/6*pi"},
        {"1/(2 + cos(x))^2", "0", "2*pi", "4/3*3^(-1/2)*pi"},
        {"1/(3 + cos(x) + sin(x))", "0", "2*pi", "2*7^(-1/2)*pi"},
        {"1/(1 + 3*cos(x)^2)", "0", "2*pi", "pi"},

        // 2. Upper-half-plane Jordan's lemma Fourier integrals on (-inf, inf) and [0, inf)
        {"cos(x)/(x^2 + 1)", "-inf", "inf", "pi*exp(-1)"},
        {"cos(x)/(x^2 + 1)", "0", "inf", "1/2*pi*exp(-1)"},
        {"cos(3*x)/(x^2 + 4)", "-inf", "inf", "1/2*pi*exp(-6)"},
        {"x*sin(x)/(x^2 + 1)", "-inf", "inf", "pi*exp(-1)"},
        {"x*sin(2*x)/(x^2 + 9)", "0", "inf", "1/2*pi*exp(-6)"},
        {"cos(x)/(x^2 + 1)^2", "-inf", "inf", "pi*exp(-1)"},
        {"x*sin(x)/(x^2 + 1)^2", "-inf", "inf", "1/2*pi*exp(-1)"},
        {"cos(x)/((x^2 + 1)*(x^2 + 4))", "-inf", "inf",
         "1/3*pi*exp(-1) - 1/6*pi*exp(-2)"},
        {"sin(x)/(x*(x^2 + 1))", "-inf", "inf", "pi*(1 - exp(-1))"},
        {"sin(x)/(x*(x^2 + 1))", "0", "inf", "1/2*pi*(1 - exp(-1))"},
        {"cos(x)/(x^2 + 2*x + 2)", "-inf", "inf", "pi*cos(1)*exp(-1)"},
        {"sin(x)/(x^2 + 2*x + 2)", "-inf", "inf", "-pi*sin(1)*exp(-1)"},
    };

    for (const auto &tc : cases) {
        const Expr f = keel::cas::parseExpr(c, tc.f);
        const Expr a = keel::cas::parseExpr(c, tc.a);
        const Expr b = keel::cas::parseExpr(c, tc.b);
        const Expr expVal = keel::cas::parseExpr(c, tc.expected);
        const keel::cas::DefiniteIntegral r =
            keel::cas::definite_integrate(c, f, x, a, b);
        ASSERT_TRUE(r.is_proved())
            << "contour definiteIntegrate failed for " << tc.f << " on ["
            << tc.a << ", " << tc.b << "]: " << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(expVal)})), c.zero())
            << "for " << tc.f << " on [" << tc.a << ", " << tc.b << "]: got "
            << c.to_string(r.value).c_str() << ", expected " << c.to_string(expVal).c_str();
    }

    // Parametric Jordan's lemma integral with AssumeDomain::Positive
    c.assume("a", keel::cas::AssumeDomain::Positive);
    c.assume("w", keel::cas::AssumeDomain::Positive);
    const auto paramCos = keel::cas::definite_integrate(
        c, keel::cas::parseExpr(c, "cos(w*x)/(x^2 + a^2)"), x,
        keel::cas::parseExpr(c, "-inf"), keel::cas::parseExpr(c, "inf"));
    ASSERT_TRUE(paramCos.is_proved()) << paramCos.reason.c_str();
    EXPECT_EQ(c.simplify(c.add(
                  {paramCos.value,
                   c.neg(keel::cas::parseExpr(c, "pi*a^(-1)*exp(-w*a)"))})),
              c.zero());

    const auto paramSin = keel::cas::definite_integrate(
        c, keel::cas::parseExpr(c, "x*sin(w*x)/(x^2 + a^2)"), x, c.zero(),
        keel::cas::parseExpr(c, "inf"));
    ASSERT_TRUE(paramSin.is_proved()) << paramSin.reason.c_str();
    EXPECT_EQ(c.simplify(c.add(
                  {paramSin.value,
                   c.neg(keel::cas::parseExpr(c, "1/2*pi*exp(-w*a)"))})),
              c.zero());
    c.clear_assumptions();

    // Divergent pole on unit circle: 1/(1 + cos(x)) on [0, 2*pi] (pole at x = pi)
    const auto divUc = keel::cas::definite_integrate(
        c, keel::cas::parseExpr(c, "1/(1 + cos(x))"), x, c.zero(),
        keel::cas::parseExpr(c, "2*pi"));
    EXPECT_EQ(divUc.status, keel::cas::DefiniteIntegral::Status::Divergent);
}

TEST_F(RatIntTest, DilogarithmIdentitiesIndefiniteAndDefinite)
{
    // 1. Exact special values, Euler reflection identity, and evalDouble
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "dilog(0)")), c.zero());
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "dilog(1)")),
              keel::cas::parseExpr(c, "1/6*pi^2"));
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "Li2(-1)")),
              keel::cas::parseExpr(c, "-1/12*pi^2"));
    EXPECT_EQ(c.simplify(keel::cas::parseExpr(c, "dilog(1/2)")),
              keel::cas::parseExpr(c, "1/12*pi^2 - 1/2*log(2)^2"));
    EXPECT_EQ(
        c.simplify(keel::cas::parseExpr(
            c, "dilog(x) + dilog(1 - x) + log(x)*log(1 - x) - 1/6*pi^2")),
        c.zero());

    double dVal = 0.0;
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "dilog(1/2)"), {}, dVal));
    EXPECT_NEAR(dVal, 0.5822405264650125, 1e-13);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "dilog(3/4)"), {}, dVal));
    EXPECT_NEAR(dVal, 0.9784693929303061, 1e-13);
    ASSERT_TRUE(keel::cas::detail::eval_f64_into(c, keel::cas::parseExpr(c, "dilog(-2)"), {}, dVal));
    EXPECT_NEAR(dVal, -1.4367463668836809, 1e-13);

    // 2. Indefinite dilogarithm integrals with symbolic certificate D(F) == f
    const char *indefCases[] = {
        "log(1 + x)/x",
        "log(1 - x)/x",
        "log(1 + 3*x)/x",
        "log(x)/(1 - x)",
        "log(x)/(1 + x)",
        "log(2*x + 3)/(x + 1)",
        "(x + 2)*log(1 + x)/x^2",
        "log(x)/(x^2 - 1)",
        "log(x)/((x + 1)*(x + 2))",
        "log(1 + x^2)/x",
        "log(1 - x^3)/x",
        "log(1 + exp(x))",
        "log(1 + 2*exp(-3*x))",
        "x/(exp(x) + 1)",
        "x/(exp(x) - 1)",
        "(2*x + 1)/(exp(3*x) + 2)",
    };
    for (const char *src : indefCases) {
        const Expr f = keel::cas::parseExpr(c, src);
        const keel::cas::RationalIntegral r = keel::cas::integrate(c, f, x);
        ASSERT_TRUE(r.is_proved()) << "failed to integrate: " << src
                                << " (" << r.reason.c_str() << ")";
        const Expr diffErr = c.simplify(c.add({c.diff(r.antideriv, x), c.neg(f)}));
        EXPECT_TRUE(!diffErr.is_null() && c.is_zero(diffErr))
            << "certificate failed for " << src << ": F = " << c.to_string(r.antideriv).c_str()
            << ", diffErr = " << c.to_string(diffErr).c_str();
    }

    // 3. Classical Euler-Basel and Bose-Fermi definite integrals
    struct DefCase
    {
        const char *f;
        const char *a;
        const char *b;
        const char *expected;
    };
    const DefCase defCases[] = {
        {"log(1 + x)/x", "0", "1", "1/12*pi^2"},
        {"log(1 - x)/x", "0", "1", "-1/6*pi^2"},
        {"log(x)/(1 - x)", "0", "1", "-1/6*pi^2"},
        {"log(x)/(1 + x)", "0", "1", "-1/12*pi^2"},
        {"log(1 - x)/x", "0", "1/2", "-1/12*pi^2 + 1/2*log(2)^2"},
        {"log(1 + x^2)/x", "0", "1", "1/24*pi^2"},
        {"log(x)/(x^2 - 1)", "0", "1", "1/8*pi^2"},
        {"log(x)/(x^2 - 1)", "0", "inf", "1/4*pi^2"},
        {"log(x)/((x + 1)*(x + 2))", "0", "inf", "1/2*log(2)^2"},
        {"x/(exp(x) + 1)", "0", "inf", "1/12*pi^2"},
        {"x/(exp(x) - 1)", "0", "inf", "1/6*pi^2"},
    };
    for (const auto &tc : defCases) {
        const Expr f = keel::cas::parseExpr(c, tc.f);
        const Expr a = keel::cas::parseExpr(c, tc.a);
        const Expr b = keel::cas::parseExpr(c, tc.b);
        const Expr expVal = keel::cas::parseExpr(c, tc.expected);
        const keel::cas::DefiniteIntegral r =
            keel::cas::definite_integrate(c, f, x, a, b);
        ASSERT_TRUE(r.is_proved())
            << "definiteIntegrate failed for " << tc.f << " on [" << tc.a
            << ", " << tc.b << "]: " << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(expVal)})), c.zero())
            << "for " << tc.f << " on [" << tc.a << ", " << tc.b
            << "]: got " << c.to_string(r.value).c_str() << ", expected "
            << c.to_string(expVal).c_str();
    }
}

TEST_F(RatIntTest, EulerGammaBetaAndWallisDefiniteIntegrals)
{
    struct EulerCase
    {
        const char *f;
        const char *a;
        const char *b;
        const char *expected;
    };
    const EulerCase cases[] = {
        // 1. Euler Beta integrals of the 1st kind on [0, 1]
        {"x^(1/2)*(1 - x)^(1/2)", "0", "1", "1/8*pi"},
        {"x^(-1/3)*(1 - x)^(-2/3)", "0", "1", "2*3^(-1/2)*pi"},
        {"x^(-1/4)*(1 - x)^(-3/4)", "0", "1", "2^(1/2)*pi"},
        {"x^(1/2)*(1 - x^2)^(1/2)", "0", "1", "1/2*gamma(3/4)*gamma(3/2)/gamma(9/4)"},
        {"x^2*log(x)^3", "0", "1", "-2/27"},

        // 2. Euler Beta integrals of the 2nd kind on [0, inf)
        {"x^(-1/3)/(1 + x)", "0", "inf", "2*3^(-1/2)*pi"},
        {"x^(1/2)/(1 + x)^2", "0", "inf", "1/2*pi"},
        {"x^(1/2)/(1 + x^2)", "0", "inf", "1/2*2^(1/2)*pi"},

        // 3. Euler Gamma and log-Gamma integrals on [0, inf)
        {"x^(1/2)*exp(-x)", "0", "inf", "1/2*pi^(1/2)"},
        {"x^3*exp(-2*x)", "0", "inf", "3/8"},
        {"exp(-x)*log(x)", "0", "inf", "-euler_gamma"},
        {"x*exp(-x)*log(x)", "0", "inf", "1 - euler_gamma"},
        {"exp(-x)*log(x)^2", "0", "inf", "euler_gamma^2 + 1/6*pi^2"},
        {"exp(-x^3)", "0", "inf", "1/3*gamma(1/3)"},

        // 4. Wallis / Trigonometric Beta integrals on [0, pi/2]
        {"sin(x)^(1/2)*cos(x)^(1/2)", "0", "pi/2", "pi^(-1/2)*gamma(3/4)^2"},
        {"tan(x)^(1/2)", "0", "pi/2", "1/2*2^(1/2)*pi"},
    };

    for (const auto &tc : cases) {
        const Expr f = keel::cas::parseExpr(c, tc.f);
        const Expr a = keel::cas::parseExpr(c, tc.a);
        const Expr b = keel::cas::parseExpr(c, tc.b);
        const Expr expVal = keel::cas::parseExpr(c, tc.expected);
        const keel::cas::DefiniteIntegral r =
            keel::cas::definite_integrate(c, f, x, a, b);
        ASSERT_TRUE(r.is_proved())
            << "Euler/Beta definiteIntegrate failed for " << tc.f << " on ["
            << tc.a << ", " << tc.b << "]: " << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(expVal)})), c.zero())
            << "for " << tc.f << " on [" << tc.a << ", " << tc.b << "]: got "
            << c.to_string(r.value).c_str() << ", expected " << c.to_string(expVal).c_str();
    }

    // Symbolic parameter Gamma/Beta integrals under AssumeDomain::Positive
    c.assume("s", keel::cas::AssumeDomain::Positive);
    c.assume("p", keel::cas::AssumeDomain::Positive);
    c.assume("q", keel::cas::AssumeDomain::Positive);
    const auto symGam = keel::cas::definite_integrate(
        c, keel::cas::parseExpr(c, "x^(s - 1)*exp(-x)"), x, c.zero(),
        keel::cas::parseExpr(c, "inf"));
    ASSERT_TRUE(symGam.is_proved()) << symGam.reason.c_str();
    EXPECT_EQ(symGam.value, keel::cas::parseExpr(c, "gamma(s)"));

    const auto symBeta = keel::cas::definite_integrate(
        c, keel::cas::parseExpr(c, "x^(p - 1)*(1 - x)^(q - 1)"), x, c.zero(),
        c.one());
    ASSERT_TRUE(symBeta.is_proved()) << symBeta.reason.c_str();
    EXPECT_EQ(c.simplify(c.add(
                  {symBeta.value,
                   c.neg(keel::cas::parseExpr(
                       c, "gamma(p)*gamma(q)/gamma(p + q)"))})),
              c.zero());
    c.clear_assumptions();

    // 5. Classical orthogonal polynomial orthogonality integrals & Bessel antiderivatives
    const EulerCase orthoCases[] = {
        {"legendreP(2, x)^2", "-1", "1", "2/5"},
        {"legendreP(2, x)*legendreP(3, x)", "-1", "1", "0"},
        {"chebyshevT(2, x)^2*(1 - x^2)^(-1/2)", "-1", "1", "1/2*pi"},
        {"chebyshevT(2, x)*chebyshevT(3, x)*(1 - x^2)^(-1/2)", "-1", "1", "0"},
        {"chebyshevU(2, x)^2*(1 - x^2)^(1/2)", "-1", "1", "1/2*pi"},
        {"hermiteH(2, x)^2*exp(-x^2)", "-inf", "inf", "8*pi^(1/2)"},
        {"hermiteH(1, x)*hermiteH(2, x)*exp(-x^2)", "-inf", "inf", "0"},
        {"laguerreL(2, x)^2*exp(-x)", "0", "inf", "1"},
        {"laguerreL(1, x)*laguerreL(2, x)*exp(-x)", "0", "inf", "0"},
    };
    for (const auto &tc : orthoCases) {
        const Expr f = keel::cas::parseExpr(c, tc.f);
        const Expr a = keel::cas::parseExpr(c, tc.a);
        const Expr b = keel::cas::parseExpr(c, tc.b);
        const Expr expVal = keel::cas::parseExpr(c, tc.expected);
        const keel::cas::DefiniteIntegral r =
            keel::cas::definite_integrate(c, f, x, a, b);
        ASSERT_TRUE(r.is_proved())
            << "Orthogonality definiteIntegrate failed for " << tc.f << ": "
            << r.reason.c_str();
        EXPECT_EQ(c.simplify(c.add({r.value, c.neg(expVal)})), c.zero())
            << "for " << tc.f << ": got " << c.to_string(r.value).c_str();
    }

    const auto intBessel = keel::cas::integrate(
        c, keel::cas::parseExpr(c, "x^2*besselj(1, x)"), x);
    ASSERT_TRUE(intBessel.is_proved()) << intBessel.reason.c_str();
    EXPECT_EQ(c.simplify(c.add(
                  {intBessel.antideriv,
                   c.neg(keel::cas::parseExpr(c, "x^2*besselj(2, x)"))})),
              c.zero());
}

TEST_F(RatIntTest, MultipleAndLineIntegrals)
{
    using keel::cas::Ctx;
    using keel::cas::DefiniteBound;
    using keel::cas::Expr;

    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    const Expr z = c.symbol("z");
    const Expr t = c.symbol("t");

    // 1. Iterated indefinite integral integrateMulti: int int (6*x*y^2 + cos(x)*sin(y)) dx dy
    {
        const Expr f = keel::cas::parseExpr(c, "6*x*y^2 + cos(x)*sin(y)");
        const auto res = keel::cas::integrate_multi(c, f, {x, y});
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        const Expr dxy = c.diff(c.diff(res.antideriv, y), x);
        EXPECT_EQ(c.simplify(c.add({dxy, c.neg(f)})), c.zero());
    }

    // 2. Iterated definite integrals definiteIntegrateMulti
    // 2a. Rectangular box: int_0^2 int_0^1 (x^2 + y^2) dy dx = 10/3
    {
        const Expr f = keel::cas::parseExpr(c, "x^2 + y^2");
        const auto res = keel::cas::definite_integrate_multi(
            c, f, {{y, c.zero(), c.one()}, {x, c.zero(), c.number(2)}});
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        EXPECT_EQ(res.value, keel::cas::parseExpr(c, "10/3"));
    }

    // 2b. Dependent triangular domain: int_0^1 int_0^(1 - x) (x + y) dy dx = 1/3
    {
        const Expr f = keel::cas::parseExpr(c, "x + y");
        const auto res = keel::cas::definite_integrate_multi(
            c, f,
            {{y, c.zero(), keel::cas::parseExpr(c, "1 - x")},
             {x, c.zero(), c.one()}});
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        EXPECT_EQ(res.value, keel::cas::parseExpr(c, "1/3"));
    }

    // 2c. Area of unit disk via dependent radical limits:
    //     int_{-1}^1 int_{-(1 - x^2)^(1/2)}^{(1 - x^2)^(1/2)} 1 dy dx = pi
    {
        const Expr hiY = keel::cas::parseExpr(c, "(1 - x^2)^(1/2)");
        const Expr loY = c.neg(hiY);
        const auto res = keel::cas::definite_integrate_multi(
            c, c.one(),
            {{y, loY, hiY}, {x, c.number(-1), c.one()}});
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        EXPECT_EQ(res.value, c.symbol("pi"));
    }

    // 2d. 3D tetrahedron volume: int_0^1 int_0^(1-x) int_0^(1-x-y) 1 dz dy dx = 1/6
    {
        const auto res = keel::cas::definite_integrate_multi(
            c, c.one(),
            {{z, c.zero(), keel::cas::parseExpr(c, "1 - x - y")},
             {y, c.zero(), keel::cas::parseExpr(c, "1 - x")},
             {x, c.zero(), c.one()}});
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        EXPECT_EQ(res.value, keel::cas::parseExpr(c, "1/6"));
    }

    // 3. Line integrals of the 1st kind (arc-length ds)
    // 3a. Circular helix r(t) = (cos(t), sin(t), t) on [0, 2*pi], f = x^2 + y^2 + z:
    //     ||r'(t)|| = sqrt(2), f(r(t)) = 1 + t => int_0^{2*pi} (1 + t)*sqrt(2) dt
    //     = 2^(1/2)*(2*pi + 2*pi^2)
    {
        const std::vector<Expr> curve = {
            keel::cas::parseExpr(c, "cos(t)"),
            keel::cas::parseExpr(c, "sin(t)"),
            t};
        const Expr f = keel::cas::parseExpr(c, "x^2 + y^2 + z");
        const auto res = keel::cas::line_integral(
            c, f, {x, y, z}, curve, t, c.zero(),
            keel::cas::parseExpr(c, "2*pi"));
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        const Expr expected =
            keel::cas::parseExpr(c, "2^(1/2)*(2*pi + 2*pi^2)");
        EXPECT_EQ(c.simplify(c.add({res.value, c.neg(expected)})), c.zero());
    }

    // 3b. Involute of a circle r(t) = (cos(t) + t*sin(t), sin(t) - t*cos(t)) on [0, pi]:
    //     ||r'(t)|| = t => arc length int_C 1 ds = int_0^pi t dt = pi^2 / 2
    {
        const std::vector<Expr> curve = {
            keel::cas::parseExpr(c, "cos(t) + t*sin(t)"),
            keel::cas::parseExpr(c, "sin(t) - t*cos(t)")};
        const auto res = keel::cas::line_integral_scalar(
            c, c.one(), {x, y}, curve, t, c.zero(), c.symbol("pi"));
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        EXPECT_EQ(res.value, keel::cas::parseExpr(c, "1/2*pi^2"));
    }

    // 4. Line integrals of the 2nd kind (vector field circulation / work)
    // 4a. Non-conservative circulation: F = (-y, x) around unit circle (cos(t), sin(t)), [0, 2*pi] -> 2*pi
    {
        const std::vector<Expr> field = {c.neg(y), x};
        const std::vector<Expr> curve = {
            keel::cas::parseExpr(c, "cos(t)"),
            keel::cas::parseExpr(c, "sin(t)")};
        const auto res = keel::cas::line_integral(
            c, field, {x, y}, curve, t, c.zero(),
            keel::cas::parseExpr(c, "2*pi"));
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        EXPECT_EQ(res.value, keel::cas::parseExpr(c, "2*pi"));
    }

    // 4b. Conservative 3D field F = nabla(x*y*z + x^2) = (y*z + 2*x, x*z, x*y)
    //     along twisted cubic (t, t^2, t^3) from t = 0 to t = 2:
    //     phi(2, 4, 8) - phi(0, 0, 0) = 64 + 4 = 68
    {
        const std::vector<Expr> field = {
            keel::cas::parseExpr(c, "y*z + 2*x"),
            keel::cas::parseExpr(c, "x*z"),
            keel::cas::parseExpr(c, "x*y")};
        const std::vector<Expr> curve = {
            t, keel::cas::parseExpr(c, "t^2"),
            keel::cas::parseExpr(c, "t^3")};
        const auto res = keel::cas::line_integral_vector(
            c, field, {x, y, z}, curve, t, c.zero(), c.number(2));
        ASSERT_TRUE(res.is_proved()) << res.reason.c_str();
        EXPECT_EQ(res.value, c.number(68));
    }
}

TEST_F(RatIntTest, EllipticIntegralsIndefiniteAndDefinite)
{
    // 1. Indefinite elliptic integrals of the 1st and 2nd kind
    {
        const auto r1 = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "(1 - m*sin(x)^2)^(-1/2)"), x);
        ASSERT_TRUE(r1.is_proved()) << r1.reason.c_str();
        EXPECT_EQ(c.simplify(r1.antideriv),
                  keel::cas::parseExpr(c, "ellipticF(x, m)"));

        const auto r2 = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "(1 - m*sin(2*x)^2)^(1/2)"), x);
        ASSERT_TRUE(r2.is_proved()) << r2.reason.c_str();
        EXPECT_EQ(c.simplify(r2.antideriv),
                  c.simplify(keel::cas::parseExpr(c, "1/2*ellipticEInc(2*x, m)")));

        // Ellipse arc-length integrand: sqrt(4*cos(x)^2 + sin(x)^2) = 2*sqrt(1 - 3/4*sin(x)^2)
        const auto r3 = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "(4*cos(x)^2 + sin(x)^2)^(1/2)"), x);
        ASSERT_TRUE(r3.is_proved()) << r3.reason.c_str();
        EXPECT_EQ(c.simplify(r3.antideriv),
                  c.simplify(keel::cas::parseExpr(c, "2*ellipticEInc(x, 3/4)")));
    }

    // 2. Definite trigonometric elliptic integrals on [0, pi/2] and [0, pi]
    {
        const Expr halfPi = keel::cas::parseExpr(c, "1/2*pi");
        const auto dK = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "(1 - 1/3*sin(x)^2)^(-1/2)"), x,
            c.zero(), halfPi);
        ASSERT_TRUE(dK.is_proved()) << dK.reason.c_str();
        EXPECT_EQ(dK.value, keel::cas::parseExpr(c, "ellipticK(1/3)"));

        const auto dE = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "(1 - 1/3*sin(x)^2)^(1/2)"), x,
            c.zero(), c.symbol("pi"));
        ASSERT_TRUE(dE.is_proved()) << dE.reason.c_str();
        EXPECT_EQ(dE.value,
                  c.simplify(keel::cas::parseExpr(c, "2*ellipticE(1/3)")));

        const auto dPi = keel::cas::definite_integrate(
            c,
            keel::cas::parseExpr(
                c, "(1 - n*sin(x)^2)^(-1)*(1 - m*sin(x)^2)^(-1/2)"),
            x, c.zero(), halfPi);
        ASSERT_TRUE(dPi.is_proved()) << dPi.reason.c_str();
        EXPECT_EQ(dPi.value, keel::cas::parseExpr(c, "ellipticPi(n, m)"));
    }

    // 3. Jacobi algebraic complete elliptic integrals on [0, 1]
    {
        const auto jK = keel::cas::definite_integrate(
            c,
            keel::cas::parseExpr(
                c, "(1 - x^2)^(-1/2)*(1 - m*x^2)^(-1/2)"),
            x, c.zero(), c.one());
        ASSERT_TRUE(jK.is_proved()) << jK.reason.c_str();
        EXPECT_EQ(jK.value, keel::cas::parseExpr(c, "ellipticK(m)"));

        const auto jE = keel::cas::definite_integrate(
            c,
            keel::cas::parseExpr(
                c, "(1 - x^2)^(-1/2)*(1 - m*x^2)^(1/2)"),
            x, c.zero(), c.one());
        ASSERT_TRUE(jE.is_proved()) << jE.reason.c_str();
        EXPECT_EQ(jE.value, keel::cas::parseExpr(c, "ellipticE(m)"));

        const auto jPi = keel::cas::definite_integrate(
            c,
            keel::cas::parseExpr(
                c, "(1 - n*x^2)^(-1)*(1 - x^2)^(-1/2)*(1 - m*x^2)^(-1/2)"),
            x, c.zero(), c.one());
        ASSERT_TRUE(jPi.is_proved()) << jPi.reason.c_str();
        EXPECT_EQ(jPi.value, keel::cas::parseExpr(c, "ellipticPi(n, m)"));
    }
}

TEST_F(RatIntTest, PolylogBoseEinsteinAndFermiDiracIntegrals)
{
    using keel::cas::AssumeDomain;
    using keel::cas::Expr;

    const Expr a = c.symbol("a");
    c.assume(a, AssumeDomain::Positive);
    const Expr inf = c.symbol("inf");

    // 1. Indefinite polylogarithm and Bernoulli/Euler polynomial antiderivatives
    {
        const auto r1 = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "x^(-1)*dilog(x)"), x);
        ASSERT_TRUE(r1.is_proved()) << r1.reason.c_str();
        EXPECT_EQ(c.simplify(r1.antideriv),
                  keel::cas::parseExpr(c, "polylog(3, x)"));

        const auto r2 = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "x^(-1)*polylog(3, -a*x^2)"), x);
        ASSERT_TRUE(r2.is_proved()) << r2.reason.c_str();
        EXPECT_EQ(c.simplify(r2.antideriv),
                  c.simplify(keel::cas::parseExpr(
                      c, "1/2*polylog(4, -a*x^2)")));

        const auto rBern = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "bernoulliB(2, x)"), x);
        ASSERT_TRUE(rBern.is_proved()) << rBern.reason.c_str();
        const auto dBern = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "bernoulliB(2, x)"), x, c.zero(),
            c.one());
        ASSERT_TRUE(dBern.is_proved()) << dBern.reason.c_str();
        EXPECT_EQ(dBern.value, c.zero());
    }

    // 2. Polylogarithm log-power integrals on [0, 1]
    {
        // int_0^1 log(x)^2 / (1 - x) dx = 2*zeta(3)
        const auto d1 = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "log(x)^2*(1 - x)^(-1)"), x, c.zero(),
            c.one());
        ASSERT_TRUE(d1.is_proved()) << d1.reason.c_str();
        EXPECT_EQ(d1.value,
                  c.simplify(keel::cas::parseExpr(c, "2*zeta(3)")));

        // int_0^1 log(x)^2 / (1 + x) dx = 3/2*zeta(3)
        const auto d2 = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "log(x)^2*(1 + x)^(-1)"), x, c.zero(),
            c.one());
        ASSERT_TRUE(d2.is_proved()) << d2.reason.c_str();
        EXPECT_EQ(d2.value,
                  c.simplify(keel::cas::parseExpr(c, "3/2*zeta(3)")));

        // int_0^1 log(x)^3 / (1 - x) dx = -pi^4 / 15
        const auto d3 = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "log(x)^3*(1 - x)^(-1)"), x, c.zero(),
            c.one());
        ASSERT_TRUE(d3.is_proved()) << d3.reason.c_str();
        EXPECT_EQ(d3.value,
                  c.simplify(keel::cas::parseExpr(c, "-1/15*pi^4")));
    }

    // 3. Bose-Einstein and Fermi-Dirac integrals on [0, +inf)
    {
        // int_0^inf x^3 / (exp(x) - 1) dx = pi^4 / 15
        const auto be3 = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "x^3*(exp(x) - 1)^(-1)"), x, c.zero(),
            inf);
        ASSERT_TRUE(be3.is_proved()) << be3.reason.c_str();
        EXPECT_EQ(be3.value,
                  c.simplify(keel::cas::parseExpr(c, "1/15*pi^4")));

        // int_0^inf x^2 / (exp(a*x) - 1) dx = 2*zeta(3) / a^3
        const auto be2 = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "x^2*(exp(a*x) - 1)^(-1)"), x,
            c.zero(), inf);
        ASSERT_TRUE(be2.is_proved()) << be2.reason.c_str();
        EXPECT_EQ(be2.value,
                  c.simplify(keel::cas::parseExpr(c, "2*a^(-3)*zeta(3)")));

        // int_0^inf x^3 / (exp(x) + 1) dx = 7*pi^4 / 120
        const auto fd3 = keel::cas::definite_integrate(
            c, keel::cas::parseExpr(c, "x^3*(exp(x) + 1)^(-1)"), x, c.zero(),
            inf);
        ASSERT_TRUE(fd3.is_proved()) << fd3.reason.c_str();
        EXPECT_EQ(fd3.value,
                  c.simplify(keel::cas::parseExpr(c, "7/120*pi^4")));
    }
}

TEST_F(RatIntTest, SurfaceIntegralsAndGreenStokesGaussTheorems)
{
    using keel::cas::AssumeDomain;
    using keel::cas::DefiniteBound;
    using keel::cas::Expr;
    using keel::cas::ParametricCurveSegment;
    using keel::cas::ParametricSurfacePatch;

    const Expr y = c.symbol("y");
    const Expr z = c.symbol("z");
    const Expr u = c.symbol("u");
    const Expr v = c.symbol("v");
    const Expr w = c.symbol("w");
    const Expr t = c.symbol("t");
    const Expr R = c.symbol("R");
    c.assume(R, AssumeDomain::Positive);
    const Expr pi = c.symbol("pi");
    const Expr twoPi = keel::cas::parseExpr(c, "2*pi");

    // 1. Surface integral of the 1st kind:
    //    Surface area of a sphere of radius R: iint_S 1 dS = 4*pi*R^2,
    //    and moment of inertia iint_S z^2 dS = 4/3*pi*R^4.
    {
        const std::vector<Expr> sphere = {
            keel::cas::parseExpr(c, "R*sin(u)*cos(v)"),
            keel::cas::parseExpr(c, "R*sin(u)*sin(v)"),
            keel::cas::parseExpr(c, "R*cos(u)")};
        const DefiniteBound uB{u, c.zero(), pi};
        const DefiniteBound vB{v, c.zero(), twoPi};

        const auto area = keel::cas::surface_integral(
            c, c.one(), {x, y, z}, sphere, uB, vB);
        ASSERT_TRUE(area.is_proved()) << area.reason.c_str();
        EXPECT_EQ(area.value,
                  c.simplify(keel::cas::parseExpr(c, "4*pi*R^2")));

        const auto momZ2 = keel::cas::surface_integral(
            c, keel::cas::parseExpr(c, "z^2"), {x, y, z}, sphere, uB, vB);
        ASSERT_TRUE(momZ2.is_proved()) << momZ2.reason.c_str();
        EXPECT_EQ(momZ2.value,
                  c.simplify(keel::cas::parseExpr(c, "4/3*pi*R^4")));
    }

    // 2. Surface integral of the 1st kind on paraboloid z = x^2 + y^2 (r in [0, 1]):
    //    iint_S (1 + 4*z)^(1/2) dS = iint (1 + 4*r^2)*r dr dtheta = 3*pi
    {
        const std::vector<Expr> parab = {
            keel::cas::parseExpr(c, "u*cos(v)"),
            keel::cas::parseExpr(c, "u*sin(v)"),
            keel::cas::parseExpr(c, "u^2")};
        const auto sInt = keel::cas::surface_integral(
            c, keel::cas::parseExpr(c, "(1 + 4*z)^(1/2)"), {x, y, z}, parab,
            DefiniteBound{u, c.zero(), c.one()},
            DefiniteBound{v, c.zero(), twoPi});
        ASSERT_TRUE(sInt.is_proved()) << sInt.reason.c_str();
        EXPECT_EQ(sInt.value,
                  c.simplify(keel::cas::parseExpr(c, "3*pi")));
    }

    // 3. Green's theorem in the plane:
    //    (a) Unit disk with F = (-y^3, x^3): oint (P dx + Q dy) = iint 3*(x^2 + y^2) dA = 3/2*pi
    //    (b) Rectangle [0, 2] x [0, 3] with 4 boundary segments and F = (x^2*y, x*y^2)
    {
        const std::vector<Expr> fieldDisk = {
            keel::cas::parseExpr(c, "-y^3"),
            keel::cas::parseExpr(c, "x^3")};
        const std::vector<Expr> circle = {
            keel::cas::parseExpr(c, "cos(t)"),
            keel::cas::parseExpr(c, "sin(t)")};
        const std::vector<DefiniteBound> diskBounds = {
            DefiniteBound{y,
                          keel::cas::parseExpr(c, "-(1 - x^2)^(1/2)"),
                          keel::cas::parseExpr(c, "(1 - x^2)^(1/2)")},
            DefiniteBound{x, c.number(-1), c.one()}};
        const auto greenDisk = keel::cas::verify_green_theorem(
            c, fieldDisk, {x, y}, circle, t, c.zero(), twoPi, diskBounds);
        ASSERT_TRUE(greenDisk.is_proved) << greenDisk.reason.c_str();
        EXPECT_EQ(greenDisk.lhs,
                  c.simplify(keel::cas::parseExpr(c, "3/2*pi")));
        EXPECT_EQ(greenDisk.rhs, greenDisk.lhs);

        const std::vector<Expr> fieldRect = {
            keel::cas::parseExpr(c, "x^2*y"),
            keel::cas::parseExpr(c, "x*y^2")};
        const std::vector<ParametricCurveSegment> rectBnd = {
            {{t, c.zero()}, t, c.zero(), c.number(2)},
            {{c.number(2), t}, t, c.zero(), c.number(3)},
            {{t, c.number(3)}, t, c.number(2), c.zero()},
            {{c.zero(), t}, t, c.number(3), c.zero()}};
        const std::vector<DefiniteBound> rectBounds = {
            DefiniteBound{y, c.zero(), c.number(3)},
            DefiniteBound{x, c.zero(), c.number(2)}};
        const auto greenRect = keel::cas::verify_green_theorem(
            c, fieldRect, {x, y}, rectBnd, rectBounds);
        ASSERT_TRUE(greenRect.is_proved) << greenRect.reason.c_str();
        EXPECT_EQ(greenRect.lhs, c.number(10));
        EXPECT_EQ(greenRect.rhs, c.number(10));
    }

    // 4. Kelvin-Stokes' theorem in R^3 on paraboloid cap z = 1 - x^2 - y^2 (z >= 0)
    //    with F = (-y, x, z^2) and upward normal r_u x r_v:
    //    oint_{dS} F . dr = iint_S (curl F) . dS = 2*pi
    {
        const std::vector<Expr> field = {
            keel::cas::parseExpr(c, "-y + x^2"),
            keel::cas::parseExpr(c, "x + z"),
            keel::cas::parseExpr(c, "y*z")};
        const std::vector<Expr> bndCircle = {
            keel::cas::parseExpr(c, "cos(t)"),
            keel::cas::parseExpr(c, "sin(t)"), c.zero()};
        const std::vector<Expr> cap = {
            keel::cas::parseExpr(c, "u*cos(v)"),
            keel::cas::parseExpr(c, "u*sin(v)"),
            keel::cas::parseExpr(c, "1 - u^2")};
        const auto stokesRes = keel::cas::verify_stokes_theorem(
            c, field, {x, y, z}, bndCircle, t, c.zero(), twoPi, cap,
            DefiniteBound{u, c.zero(), c.one()},
            DefiniteBound{v, c.zero(), twoPi});
        ASSERT_TRUE(stokesRes.is_proved) << stokesRes.reason.c_str();
        EXPECT_EQ(stokesRes.lhs, twoPi);
        EXPECT_EQ(stokesRes.rhs, twoPi);
    }

    // 5. Gauss-Ostrogradsky divergence theorem:
    //    (a) Sphere of radius R with F = (x^3, y^3, z^3):
    //        oiint_S F . dS = iiint_V 3*(x^2 + y^2 + z^2) dV = 12/5*pi*R^5
    //    (b) Unit cube [0, 1]^3 with 6 outward-oriented faces and F = (x^2, y^2, z^2):
    //        oiint_{dV} F . dS = iiint_V 2*(x + y + z) dV = 3
    {
        const std::vector<Expr> fieldSphere = {
            keel::cas::parseExpr(c, "x^3"),
            keel::cas::parseExpr(c, "y^3"),
            keel::cas::parseExpr(c, "z^3")};
        const std::vector<Expr> sphereSurf = {
            keel::cas::parseExpr(c, "R*sin(u)*cos(v)"),
            keel::cas::parseExpr(c, "R*sin(u)*sin(v)"),
            keel::cas::parseExpr(c, "R*cos(u)")};
        const std::vector<Expr> sphericalVolMap = {
            keel::cas::parseExpr(c, "w*sin(u)*cos(v)"),
            keel::cas::parseExpr(c, "w*sin(u)*sin(v)"),
            keel::cas::parseExpr(c, "w*cos(u)")};
        const std::vector<DefiniteBound> sphericalVolBounds = {
            DefiniteBound{w, c.zero(), R},
            DefiniteBound{u, c.zero(), pi},
            DefiniteBound{v, c.zero(), twoPi}};
        const auto gaussSphere = keel::cas::verify_gauss_divergence_theorem(
            c, fieldSphere, {x, y, z}, sphereSurf,
            DefiniteBound{u, c.zero(), pi}, DefiniteBound{v, c.zero(), twoPi},
            sphericalVolMap, sphericalVolBounds);
        ASSERT_TRUE(gaussSphere.is_proved) << gaussSphere.reason.c_str();
        EXPECT_EQ(gaussSphere.lhs,
                  c.simplify(keel::cas::parseExpr(c, "12/5*pi*R^5")));
        EXPECT_EQ(gaussSphere.rhs, gaussSphere.lhs);

        const std::vector<Expr> fieldCube = {
            keel::cas::parseExpr(c, "x^2*y"),
            keel::cas::parseExpr(c, "y^2*z"),
            keel::cas::parseExpr(c, "z^2*x")};
        const DefiniteBound u01{u, c.zero(), c.one()};
        const DefiniteBound v01{v, c.zero(), c.one()};
        // 6 outward faces of [0, 1]^3:
        const std::vector<ParametricSurfacePatch> cubeFaces = {
            // z = 1 (normal +e_z = r_u x r_v for r = (u, v, 1))
            {{u, v, c.one()}, u01, v01},
            // z = 0 (normal -e_z = r_u x r_v for r = (v, u, 0))
            {{v, u, c.zero()}, u01, v01},
            // x = 1 (normal +e_x = r_u x r_v for r = (1, u, v))
            {{c.one(), u, v}, u01, v01},
            // x = 0 (normal -e_x = r_u x r_v for r = (0, v, u))
            {{c.zero(), v, u}, u01, v01},
            // y = 1 (normal +e_y = r_u x r_v for r = (v, 1, u))
            {{v, c.one(), u}, u01, v01},
            // y = 0 (normal -e_y = r_u x r_v for r = (u, 0, v))
            {{u, c.zero(), v}, u01, v01}};
        const std::vector<DefiniteBound> cubeBounds = {
            DefiniteBound{z, c.zero(), c.one()},
            DefiniteBound{y, c.zero(), c.one()},
            DefiniteBound{x, c.zero(), c.one()}};
        const auto gaussCube = keel::cas::verify_gauss_divergence_theorem(
            c, fieldCube, {x, y, z}, cubeFaces, cubeBounds);
        ASSERT_TRUE(gaussCube.is_proved) << gaussCube.reason.c_str();
        EXPECT_EQ(gaussCube.lhs, keel::cas::parseExpr(c, "3/2"));
        EXPECT_EQ(gaussCube.rhs, keel::cas::parseExpr(c, "3/2"));
    }

    // 4. Incomplete gamma and hypergeometric integrals
    {
        const auto igInt = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "x^(3/2)*exp(-2*x)"), x);
        ASSERT_TRUE(igInt.is_proved()) << igInt.reason.c_str();
        EXPECT_EQ(c.simplify(igInt.antideriv),
                  c.simplify(keel::cas::parseExpr(
                      c, "-2^(-5/2)*igamma(5/2, 2*x)")));

        const auto hg1Int = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "hypergeom1F1(3, 4, 2*x)"), x);
        ASSERT_TRUE(hg1Int.is_proved()) << hg1Int.reason.c_str();
        EXPECT_EQ(c.simplify(hg1Int.antideriv),
                  c.simplify(keel::cas::parseExpr(
                      c, "3/4*hypergeom1F1(2, 3, 2*x)")));

        const auto hg2Int = keel::cas::integrate(
            c, keel::cas::parseExpr(c, "hypergeom2F1(2, 3, 5, x)"), x);
        ASSERT_TRUE(hg2Int.is_proved()) << hg2Int.reason.c_str();
        EXPECT_EQ(c.simplify(hg2Int.antideriv),
                  c.simplify(keel::cas::parseExpr(
                      c, "2*hypergeom2F1(1, 2, 4, x)")));

        // Euler's integral representation of 2F1 on [0, 1]
        const auto eul2F1 = keel::cas::definite_integrate(
            c,
            keel::cas::parseExpr(
                c, "x^(-1/2)*(1 - x)^(-1/2)*(1 - 1/3*x)^(-1/2)"),
            x, c.zero(), c.one());
        ASSERT_TRUE(eul2F1.is_proved()) << eul2F1.reason.c_str();
        EXPECT_EQ(eul2F1.value,
                  c.simplify(keel::cas::parseExpr(c, "2*ellipticK(1/3)")));
    }
}






