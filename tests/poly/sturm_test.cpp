#include <keel/core.h>
#include "stem/cas/poly/sturm.h"

#include <string>
#include <gtest/gtest.h>
#include "cas_internal.h"

namespace {

using stem::cas::BigInt;
using stem::cas::Rational;
using stem::cas::RootInterval;
using stem::cas::UPoly;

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
        if (!stem::cas::detail::try_parse_rational(r, tok))
            ADD_FAILURE() << "bad coeff: " << tok;
        cs.push_back(r);
        if (comma == std::string::npos)
            break;
        pos = comma + 1;
    }
    return UPoly(std::move(cs));
}

// Approximate decimal value (test values are small and exactly
// representable; used only against the float oracle with 1e-5 slack).
double toD(const Rational &r)
{
    return std::stod(std::string(r.num().to_string().as_ref())) / std::stod(std::string(r.den().to_string().as_ref()));
}

// Python oracle (Durand-Kerner): coefficients, real root count, roots.
struct Case
{
    const char *poly;
    int count;
    std::vector<double> roots;
};

const Case kCases[] = {
    {"-1,0,1", 2, {-1.000000000, 1.000000000}},
    {"1,0,1", 0, {}},
    {"0,-1,0,1", 3, {-1.000000000, 0.000000000, 1.000000000}},
    {"1,0,0,0,1", 0, {}},
    {"-6,11,-6,1", 3, {1.000000000, 2.000000000, 3.000000000}},
    {"0,0,0,1", 1, {-0.000000000}},
    {"-3,1", 1, {3.000000000}},
    {"2,0,1", 0, {}},
    {"3,1,5,2,1", 0, {}},
    {"-4,-4", 1, {-1.000000000}},
    {"-9,-6", 1, {-1.500000000}},
    {"3,3/2,5/2,-3/2,-2,0,6", 0, {}},
    {"-9,6,5,9,-3", 2, {0.699244433, 3.559554066}},
    {"6,8,6,-3,-2,-2", 1, {1.440340653}},
    {"0,6", 1, {0.000000000}},
    {"-5,-1", 1, {-5.000000000}},
    {"7,6,-4", 2, {-0.770690633, 2.270690633}},
    {"1,3,-4,-3,-1,3", 3, {-0.258739756, 0.775799152, 1.314010321}},
};

} // namespace

TEST(SturmFixed, OracleVectors)
{
    for (const Case &c : kCases) {
        const UPoly p = P(c.poly);
        const keel::Array<RootInterval> roots = stem::cas::isolate_real_roots(p);
        ASSERT_EQ(roots.size(), static_cast<keel::usize>(c.count)) << c.poly;
        ASSERT_EQ(roots.size(), c.roots.size());
        for (keel::usize i = 0; i < roots.size(); ++i) {
            const RootInterval iv = stem::cas::refine_root(
                p.squarefree_part(), roots[i],
                Rational(keel::i64{1}, BigInt(1000000)));
            EXPECT_LE(toD(iv.lo), c.roots[i] + 1e-5) << c.poly;
            EXPECT_GE(toD(iv.hi), c.roots[i] - 1e-5) << c.poly;
        }
    }
}

TEST(SturmFixed, KnownBounds)
{
    // sqrt(2) is the positive root of x^2 - 2.
    const UPoly q = P("-2,0,1");
    const keel::Array<RootInterval> roots = stem::cas::isolate_real_roots(q);
    ASSERT_EQ(roots.size(), 2u);
    const RootInterval r2 = stem::cas::refine_root(
        q, roots[1], Rational(keel::i64{1}, BigInt(1000000)));
    const double mid = 0.5 * (toD(r2.lo) + toD(r2.hi));
    EXPECT_NEAR(mid, 1.414213562, 1e-5);

    // All roots within the Cauchy bound.
    const Rational B = stem::cas::cauchy_root_bound(q);
    for (const RootInterval &iv : roots) {
        EXPECT_LE(iv.lo.abs(), B);
        EXPECT_LE(iv.hi.abs(), B);
    }
}

TEST(SturmProperty, IsolationInvariants)
{
    keel::u64 state = 0x5714571457145714ULL;
    for (int iter = 0; iter < 3000; ++iter) {
        const int deg = 1 + static_cast<int>(nextU64(state) % 6);
        keel::Array<Rational> cs;
        for (int i = 0; i < deg; ++i)
            cs.push_back(rr(state, 6));
        cs.push_back(rr(state, 5).is_zero() ? Rational(keel::i64{1}) : rr(state, 5));
        const UPoly p(std::move(cs));

        const UPoly psf = p.squarefree_part();
        if (p.is_const())
            continue; // generator can produce constants (trimmed zeros)
        const keel::Array<RootInterval> roots = stem::cas::isolate_real_roots(p);
        const keel::Array<UPoly> sturm = stem::cas::sturm_sequence(psf);

        // Pairwise disjoint interiors, ordered; endpoints may be exact
        // roots shared with neighbours.
        for (keel::usize i = 0; i < roots.size(); ++i) {
            if (roots[i].is_exact()) {
                EXPECT_TRUE(psf.eval(roots[i].lo).is_zero());
            } else if (!psf.eval(roots[i].lo).is_zero() && !psf.eval(roots[i].hi).is_zero()) {
                // Sign change: one simple root of the squarefree part.
                EXPECT_TRUE((psf.eval(roots[i].lo) * psf.eval(roots[i].hi)).signum() < 0);
                EXPECT_EQ(stem::cas::count_real_roots(sturm, roots[i].lo, roots[i].hi), 1u);
            }
            if (i + 1 < roots.size())
                EXPECT_LE(roots[i].hi, roots[i + 1].lo);
        }
        // Count outside all intervals is zero (within the Cauchy bound).
        const Rational B = stem::cas::cauchy_root_bound(p);
        EXPECT_EQ(stem::cas::count_real_roots(sturm, -B, B), roots.size());

        // Refinement keeps the root and shrinks the interval.
        for (const RootInterval &iv : roots) {
            const RootInterval fine = stem::cas::refine_root(
                psf, iv, Rational(keel::i64{1}, BigInt(1 << 20)));
            if (fine.is_exact()) {
                EXPECT_TRUE(psf.eval(fine.lo).is_zero());
            } else {
                EXPECT_LE(fine.hi - fine.lo, Rational(keel::i64{1}, BigInt(1 << 20)));
                if (!psf.eval(fine.lo).is_zero() && !psf.eval(fine.hi).is_zero())
                    EXPECT_TRUE((psf.eval(fine.lo) * psf.eval(fine.hi)).signum() < 0);
            }
        }
    }
}

TEST(SturmProperty, KnownRationalRootsContained)
{
    keel::u64 state = 0x244466668888ULL + 1;
    for (int iter = 0; iter < 2000; ++iter) {
        // Product of known rational roots: every root must be isolated.
        const int k = 1 + static_cast<int>(nextU64(state) % 4);
        std::vector<Rational> wanted;
        UPoly p(Rational(keel::i64{1}));
        for (int i = 0; i < k; ++i) {
            Rational r = rr(state, 8);
            if (r.is_zero())
                r = Rational(keel::i64{1});
            bool dup = false;
            for (const Rational &w : wanted)
                if (w == r)
                    dup = true;
            if (dup)
                continue;
            wanted.push_back(r);
            p = p * UPoly(keel::Array<Rational>{Rational(-r), Rational(keel::i64{1})});
        }
        const keel::Array<RootInterval> roots = stem::cas::isolate_real_roots(p);
        ASSERT_EQ(roots.size(), wanted.size());
        for (const Rational &w : wanted) {
            bool found = false;
            for (const RootInterval &iv : roots)
                if (iv.is_exact() ? iv.lo == w : (iv.lo < w && w < iv.hi))
                    found = true;
            EXPECT_TRUE(found) << "root " << w.to_string().c_str() << " of " << p.to_string().c_str();
        }
    }
}
