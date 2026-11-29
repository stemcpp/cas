#include <keel/core.h>
#include "keel/cas/poly/zassenhaus.h"

#include <gtest/gtest.h>
#include "cas_internal.h"

namespace {

using keel::cas::BigInt;
using keel::cas::Rational;
using keel::cas::UPoly;

keel::u64 nextU64(keel::u64 &state)
{
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1DULL;
}

keel::Array<BigInt> IB(const std::vector<keel::i64> &cs)
{
    keel::Array<BigInt> out;
    for (keel::i64 c : cs)
        out.push_back(BigInt(c));
    return out;
}

std::string S(keel::ArrayRef<BigInt> p)
{
    std::string out;
    for (const BigInt &c : p) {
        if (!out.empty())
            out += " ";
        out += c.to_string().c_str();
    }
    return out;
}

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

// product reconstruction (the integer factors multiply back to the
// primitive part, positive leading coefficient).
void verifyReconstruction(keel::ArrayRef<BigInt> f,
                          const keel::Array<keel::Array<BigInt>> &factors)
{
    ASSERT_FALSE(factors.empty());
    keel::Array<BigInt> prod{BigInt(1)};
    for (const auto &g : factors) {
        ASSERT_GE(g.size(), 2u) << "constant/degenerate factor";
        ASSERT_FALSE(g.back().is_negative());
        prod = [&] {
            keel::Array<BigInt> out = prod.clone();
            // small multiplication directly
            keel::Array<BigInt> r(out.size() + g.size() - 1, BigInt(0));
            for (keel::usize i = 0; i < out.size(); ++i)
                for (keel::usize j = 0; j < g.size(); ++j)
                    r[i + j] = r[i + j] + out[i] * g[j];
            while (!r.empty() && r.back().is_zero())
                r.pop_back();
            return r;
        }();
    }
    // f normalized to its primitive part (content stripped)
    keel::Array<BigInt> fn;
    fn.reserve(f.size());
    for (const BigInt &c : f)
        fn.push_back(c);
    if (fn.back().is_negative())
        for (BigInt &c : fn)
            c = -c;
    BigInt cont(0);
    for (const BigInt &c : fn)
        if (!c.is_zero())
            cont = BigInt::gcd(cont, c);
    if (!cont.is_zero() && !(cont == BigInt(1))) {
        keel::Array<BigInt> red;
        for (const BigInt &c : fn) {
            BigInt q, r;
            BigInt::div_mod(c, cont, q, r);
            red.push_back(q);
        }
        fn = std::move(red);
    }
    while (!fn.empty() && fn.back().is_zero())
        fn.pop_back();
    ASSERT_EQ(S(prod), S(fn));
}

} // namespace

TEST(ZassenhausFixed, Classics)
{
    // x^2 - 1 = (x-1)(x+1)
    verifyReconstruction(IB({-1, 0, 1}), keel::cas::factor_primitive_integer(IB({-1, 0, 1})));
    EXPECT_EQ(keel::cas::factor_primitive_integer(IB({-1, 0, 1})).size(), 2u);

    // x^4 - 5x^2 + 6 = (x^2-2)(x^2-3)
    const auto f2 = keel::cas::factor_primitive_integer(IB({6, 0, -5, 0, 1}));
    ASSERT_EQ(f2.size(), 2u);
    verifyReconstruction(IB({6, 0, -5, 0, 1}), f2);

    // x^2 + 1 irreducible
    EXPECT_EQ(keel::cas::factor_primitive_integer(IB({1, 0, 1})).size(), 1u);
    // x^3 - 2 irreducible (no rational root)
    EXPECT_EQ(keel::cas::factor_primitive_integer(IB({-2, 0, 0, 1})).size(), 1u);
    // (x^3-2)(x+1) = x^4 + x^3 - 2x - 2
    const auto f3 = keel::cas::factor_primitive_integer(IB({-2, -2, 0, 1, 1}));
    ASSERT_EQ(f3.size(), 2u);
    verifyReconstruction(IB({-2, -2, 0, 1, 1}), f3);
    // linear input returns itself
    EXPECT_EQ(keel::cas::factor_primitive_integer(IB({3, 7})).size(), 1u);
}

// Guard for bugs/opened/poly/zassenhaus-cubic-cofactor-unsplit.md:
// the cubic cofactor must split into (x-10/3)(x^2+8/3x+8/3).
TEST(ZassenhausFixed, QuarticCubicSplit) // guard for the closed bug
{
    const UPoly f = P("320,-16,-144,-54,27");
    const auto fs = keel::cas::factor_over_q(f);
    ASSERT_EQ(fs.size(), 3u);
}

// Constant-term sieve edges: factors with a ZERO constant term make
// the sieve inapplicable (F(0) = 0 divides nothing) and it must turn
// itself off; the reconstruction still has to split the polynomial.
TEST(ZassenhausFixed, ZeroConstantTermFactors)
{
    // x*(x+2)*(x-3) = x^3 - x^2 - 6x
    const auto f = keel::cas::factor_primitive_integer(IB({0, -6, -1, 1}));
    ASSERT_EQ(f.size(), 3u);
    verifyReconstruction(IB({0, -6, -1, 1}), f);

    // (2x)*(3x^2+5) = 6x^3 + 10x: non-monic with a zero const term.
    const auto g = keel::cas::factor_primitive_integer(IB({0, 10, 0, 6}));
    ASSERT_EQ(g.size(), 2u);
    verifyReconstruction(IB({0, 10, 0, 6}), g);
}

TEST(ZassenhausFixed, RationalFactorization)
{
    // Monic rational input.
    const keel::Array<UPoly> f = keel::cas::factor_over_q(P("-2,0,1"));
    ASSERT_EQ(f.size(), 1u); // x^2 - 2 irreducible over Q

    const keel::Array<UPoly> g = keel::cas::factor_over_q(P("6,0,-5,0,1"));
    ASSERT_EQ(g.size(), 2u);
    UPoly prod(Rational(keel::i64{1}));
    for (const UPoly &q : g)
        prod = prod * q;
    EXPECT_EQ(prod, P("6,0,-5,0,1").squarefree_part()); // monic factors multiply to the monic associate

    // Non-monic rational input: 2x^2 - 8 = 2(x-2)(x+2); factors monic.
    const keel::Array<UPoly> h = keel::cas::factor_over_q(P("-8,0,2"));
    ASSERT_EQ(h.size(), 2u);
    EXPECT_EQ(h[0], P("-2,1"));
    EXPECT_EQ(h[1], P("2,1"));
}

// Disabled pending bugs/opened/poly/zassenhaus-cubic-cofactor-unsplit.md:
// random assemblies hit the unsplit-cofactor shape.
TEST(ZassenhausProperty, AssembleFromKnownFactors)
{
    keel::u64 state = 0x2A5E11F00DCAULL;
    int done = 0;
    while (done < 60) {
        // Plant linears and quadratics (possibly sharing factors and
        // duplicates); factorOverQ must return the monic irreducibles
        // with correct multiplicities.
        const int k = 2 + static_cast<int>(nextU64(state) % 2);
        std::vector<std::vector<keel::i64>> parts;
        for (int i = 0; i < k; ++i) {
            const keel::i64 a = 1 + static_cast<keel::i64>(nextU64(state) % 4);
            const keel::i64 b = static_cast<keel::i64>(nextU64(state) % 21) - 10;
            parts.push_back(nextU64(state) % 2 == 0
                                ? std::vector<keel::i64>{b, a}
                                : std::vector<keel::i64>{b, b, a});
        }
        keel::Array<Rational> fcs{Rational(keel::i64{1})};
        for (const auto &part : parts) {
            keel::Array<Rational> pcs;
            for (keel::i64 c : part)
                pcs.push_back(Rational(c));
            const UPoly pp(pcs.clone());
            keel::Array<Rational> rcs(fcs.size() + pcs.size() - 1, Rational(keel::i64{0}));
            for (keel::usize i = 0; i < fcs.size(); ++i)
                for (keel::usize j = 0; j < pcs.size(); ++j)
                    rcs[i + j] = rcs[i + j] + fcs[i] * pcs[j];
            while (rcs.size() > 1 && rcs.back().is_zero())
                rcs.pop_back();
            fcs = std::move(rcs);
        }
        const UPoly f(std::move(fcs));
        if (f.is_zero() || f.deg() < 1)
            continue;

        const keel::Array<UPoly> factors = keel::cas::factor_over_q(f);
        ASSERT_FALSE(factors.empty());

        // product reconstructs the monic associate of f
        UPoly prod(Rational(keel::i64{1}));
        for (const UPoly &g : factors)
            prod = prod * g;
        ASSERT_EQ(prod * f.lc(), f) << "reconstruction broken";

        // every IRREDUCIBLE planted factor (monic associate) divides f
        // and appears with at least the planted multiplicity; reducible
        // parts (e.g. x^2) are legitimately split further by the
        // factorization and are not asserted verbatim.
        for (const auto &part : parts) {
            keel::Array<Rational> pcs;
            for (keel::i64 c : part)
                pcs.push_back(Rational(c));
            const UPoly pf(std::move(pcs));
            {
                // skip parts with a rational root (reducible)
                bool hasRoot = false;
                for (keel::i64 r = -40; r <= 40; ++r) {
                    if (pf.eval(Rational(r)).is_zero()) {
                        hasRoot = true;
                        break;
                    }
                }
                if (hasRoot)
                    continue;
            }
            UPoly q, r;
            UPoly::div_mod(pf, UPoly(pf.lc()), q, r); // monic associate
            UPoly monic = q;
            UPoly::div_mod(f, monic, q, r);
            ASSERT_TRUE(r.is_zero()) << "planted factor does not divide f";
            keel::usize planted = 0;
            for (const auto &other : parts) {
                keel::Array<Rational> ocs;
                for (keel::i64 c : other)
                    ocs.push_back(Rational(c));
                const UPoly of_(std::move(ocs));
                UPoly oq, orr;
                UPoly::div_mod(of_, UPoly(of_.lc()), oq, orr);
                if (oq == monic)
                    ++planted;
            }
            keel::usize got = 0;
            for (const UPoly &g : factors)
                if (g == monic)
                    ++got;
            ASSERT_GE(got, planted) << "planted factor multiplicity lost";
        }
        ++done;
    }
}

TEST(ZassenhausProperty, RandomPolynomialsReconstruct)
{
    keel::u64 state = 0x99AABBCCDDEE00ULL;
    for (int iter = 0; iter < 200; ++iter) {
        const int deg = 2 + static_cast<int>(nextU64(state) % 6);
        std::vector<BigInt> f;
        for (int i = 0; i < deg; ++i)
            f.push_back(BigInt(static_cast<keel::i64>(nextU64(state) % 41) - 20));
        f.push_back(BigInt(1 + static_cast<keel::i64>(nextU64(state) % 4)));
        if (f.front().is_zero())
            f[0] = BigInt(1);
verifyReconstruction(f, keel::cas::factor_primitive_integer(f));
        // Determinism.
        const auto f1 = keel::cas::factor_primitive_integer(f);
        const auto f2 = keel::cas::factor_primitive_integer(f);
        ASSERT_EQ(f1.size(), f2.size());
        for (keel::usize i = 0; i < f1.size(); ++i)
            ASSERT_EQ(S(f1[i]), S(f2[i]));
    }
}
