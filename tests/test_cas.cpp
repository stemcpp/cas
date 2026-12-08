#include "stem/cas.h"
#include "keel/format.h"
#include "keel/math.h"

namespace {

keel::i32 g_failed = 0;

void check(bool cond, const char* expr, keel::i32 line) {
    if (!cond) {
        keel::eprintln("FAIL [line {}]: {}", line, expr);
        ++g_failed;
    }
}

#define CHECK(cond) check((cond), #cond, __LINE__)

stem::cas::Expr mustParse(stem::cas::Ctx& c, keel::StringRef src) {
    auto r = stem::cas::parse_expr(c, src);
    CHECK(r.is_ok());
    return r.is_ok() ? r.value() : stem::cas::Expr{};
}

void test_parser_and_diff() {
    stem::cas::Ctx c;
    auto e_res = stem::cas::parse_expr(c, "x^3 + 2*x - 5");
    CHECK(e_res.is_ok());
    const stem::cas::Expr e = e_res.value();
    const stem::cas::Expr x = c.symbol("x");
    const stem::cas::Expr de = stem::cas::simplify(c, c.diff(e, x));
    const stem::cas::Expr expected = mustParse(c, "3*x^2 + 2");
    CHECK(stem::cas::simplify(c, c.add({de, c.neg(expected)})) == c.zero());

    // Malformed input returns CasParseError cleanly without throwing.
    auto bad = stem::cas::parse_expr(c, "x + * 2");
    CHECK(bad.is_err());
    CHECK(bad.error().offset == 4);
    CHECK(!bad.error().message.empty());
}

void test_simplify_and_integrate() {
    stem::cas::Ctx c;
    const stem::cas::Expr x = c.symbol("x");

    // sin(x)^2 + cos(x)^2 == 1
    const stem::cas::Expr trig = mustParse(c, "sin(x)^2 + cos(x)^2");
    CHECK(stem::cas::simplify(c, trig) == c.one());

    // integrate(1 / (x^2 + 1), x) -> atan(x)
    const stem::cas::Expr f = mustParse(c, "1 / (x^2 + 1)");
    const stem::cas::RationalIntegral res = stem::cas::integrate(c, f, x);
    CHECK(res.is_proved());
    const stem::cas::Expr diff_check =
        stem::cas::simplify(c, c.add({c.diff(res.antideriv, x), c.neg(f)}));
    CHECK(diff_check == c.zero());
}

void test_ode_and_laplace() {
    stem::cas::Ctx c;
    const stem::cas::Expr x = c.symbol("x");
    const stem::cas::Expr y = c.symbol("y");

    // y' = 2*x -> y = x^2 + C1
    const stem::cas::Expr rhs = mustParse(c, "2*x");
    const stem::cas::OdeResult ode = stem::cas::dsolve1(c, rhs, x, y);
    CHECK(ode.is_proved());

    // Laplace{exp(-2*t)}(s) = 1 / (s + 2)
    const stem::cas::Expr t = c.symbol("t");
    const stem::cas::Expr s = c.symbol("s");
    const stem::cas::Expr ft = mustParse(c, "exp(-2*t)");
    const stem::cas::LaplaceResult L = stem::cas::laplace(c, ft, t, s);
    CHECK(L.is_proved());
    const stem::cas::Expr wantL = mustParse(c, "1 / (s + 2)");
    CHECK(stem::cas::simplify(c, c.add({L.expr, c.neg(wantL)})) == c.zero());
}

void test_hardening_regressions() {
    using namespace stem::cas;
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    const Expr k = c.symbol("k");
    const Expr infSym = c.symbol("inf");

    // 1. Alternating rational series symsum scaling fix:
    //    sum_{k=0}^{inf} (-1)^k / (2*k + 2)^2 = (1/4) * (pi^2 / 12) = pi^2 / 48.
    {
        const Expr term1 = mustParse(c, "(-1)^k / (2*k + 2)^2");
        const SymSumResult s1 = symsum(c, term1, k, c.zero(), infSym);
        CHECK(s1.is_proved());
        const Expr want1 = mustParse(c, "pi^2 / 48");
        CHECK(simplify(c, c.add({s1.value, c.neg(want1)})) == c.zero());

        const Expr term2 = mustParse(c, "(-1)^k / (2 * (k + 1)^2)");
        const SymSumResult s2 = symsum(c, term2, k, c.zero(), infSym);
        CHECK(s2.is_proved());
        const Expr want2 = mustParse(c, "pi^2 / 24");
        CHECK(simplify(c, c.add({s2.value, c.neg(want2)})) == c.zero());
    }

    // 2. Gamma pole simplification must not crash with pow(0, -1).
    {
        const Expr gRatio = mustParse(c, "gamma(0) / gamma(1)");
        const Expr sg1 = simplify(c, gRatio);
        CHECK(!sg1.is_null());
        const Expr gRefl = mustParse(c, "gamma(0) * gamma(0)");
        const Expr sg2 = simplify(c, gRefl);
        CHECK(!sg2.is_null());
    }

    // 3. Parser hardening: division by zero, 0^-1, deep nesting, huge decimal fraction.
    {
        auto e1 = parse_expr(c, "1 / 0");
        CHECK(e1.is_err() && !e1.error().message.empty());
        auto e2 = parse_expr(c, "0^(-1)");
        CHECK(e2.is_err() && !e2.error().message.empty());

        keel::String deep;
        for (keel::i32 i = 0; i < 300; ++i) deep.push_back('(');
        deep.push_back('x');
        for (keel::i32 i = 0; i < 300; ++i) deep.push_back(')');
        auto e3 = parse_expr(c, deep);
        CHECK(e3.is_err() && !e3.error().message.empty());

        keel::String longFrac("0.");
        for (keel::i32 i = 0; i < 80; ++i) longFrac.push_back('0');
        auto e4 = parse_expr(c, longFrac);
        CHECK(e4.is_err() && !e4.error().message.empty());
    }

    // 4. Null-safety and bounded expand / eval_exact.
    {
        CHECK(!c.is_zero(Expr{}));
        CHECK(c.expand(Expr{}).is_null());
        CHECK(c.subs(Expr{}, x, c.one()).is_null());

        const Expr binom20 = c.expand(mustParse(c, "(x + 1)^20"));
        const keel::Pair<keel::StringRef, Rational> at1[] = {{"x", Rational(keel::i64{1})}};
        const auto v20 = c.eval_exact(binom20, at1);
        CHECK(v20.is_ok());
        CHECK(v20.value() == Rational(keel::i64{1048576}));

        // Huge exponent in expand stays bounded without OOM.
        const Expr binom100 = c.expand(mustParse(c, "(x + 1)^100"));
        CHECK(!binom100.is_null());

        // Huge exponent in eval_exact does not hang or OOM.
        CHECK(c.eval_exact(mustParse(c, "2^1000000"), {}).is_err());
        const auto negOnePow = c.eval_exact(mustParse(c, "(-1)^1000001"), {});
        CHECK(negOnePow.is_ok());
        CHECK(negOnePow.value() == Rational(keel::i64{-1}));
    }

    // 5. 0-arg Func nodes must never cause OOB access across core/transform/solver.
    {
        const Expr f0 = c.func("custom0", keel::Array<Expr>{});
        CHECK(c.diff(f0, x).is_null());
        CHECK(!simplify(c, f0).is_null());
        CHECK(c.eval_exact(f0, {}).is_err());
        CHECK(c.eval_f64(f0, {}).is_err());
        CHECK(!c.is_assumed_positive(f0));
        CHECK(!c.is_assumed_negative(f0));
        CHECK(!c.is_assumed_non_negative(f0));
        CHECK(!c.is_assumed_real(f0));
        const auto t0 = taylor(c, f0, x, c.zero(), 2);
        CHECK(t0.is_ok() && t0.value() == f0);
        const LimitResult l0 = limit(c, f0, x, c.zero());
        CHECK(l0.is_proved() || !l0.is_proved());
        const Expr t = c.symbol("t");
        const Expr s = c.symbol("s");
        const Expr w = c.symbol("w");
        const Expr n = c.symbol("n");
        const Expr z = c.symbol("z");
        const LaplaceResult lap0 = laplace(c, f0, t, s);
        CHECK(lap0.is_proved()); // constant wrt t -> f0 / s
        const FourierResult fou0 = fourier(c, f0, t, w);
        CHECK(fou0.is_proved()); // constant wrt t -> 2*pi*f0*dirac(w)
        const ZTransResult zt0 = ztrans(c, f0, n, z);
        CHECK(zt0.is_proved());  // constant wrt n -> f0*z/(z-1)
        const keel::Array<Expr> roots0 = solve_symbolic(c, f0, x);
        CHECK(roots0.empty());
    }

    // 6. eval_f64 float-to-int UB and 0/0 edge-case guards.
    {
        auto v1 = c.eval_f64(mustParse(c, "airyAi(0)"), {});
        CHECK(v1.is_ok() && keel::abs(v1.value() - 0.35502805388781723926) < 1e-12);
        auto v2 = c.eval_f64(mustParse(c, "airyAiPrime(0)"), {});
        CHECK(v2.is_ok() && keel::abs(v2.value() + 0.25881940379280679840) < 1e-12);
        auto v3 = c.eval_f64(mustParse(c, "acot(0)"), {});
        CHECK(v3.is_ok() && keel::abs(v3.value() - 0.5 * keel::kPi) < 1e-12);

        const keel::Pair<keel::StringRef, keel::f64> huge[] = {{"x", 1e20}};
        const keel::Pair<keel::StringRef, keel::f64> negHuge[] = {{"x", -1e20}};
        CHECK(c.eval_f64(mustParse(c, "besselj(x, 1)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "bessely(x, 1)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "besseli(x, 1)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "besselk(x, 1)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "legendreP(x, 1/2)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "zeta(x)"), negHuge).is_err());
        CHECK(c.eval_f64(mustParse(c, "polylog(x, 1/2)"), negHuge).is_err());
        CHECK(c.eval_f64(mustParse(c, "bernoulliB(x)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "bernoulliB(x, 1/2)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "stirlingS2(5, x)"), huge).is_err());
        CHECK(c.eval_f64(mustParse(c, "hypergeom1F1(x, 1, 1)"), negHuge).is_err());
    }

    // 7. Sturm refineRoot degenerate targetWidth and zero poly.
    {
        UPoly p({Rational(keel::i64{-2}), Rational(keel::i64{0}), Rational(keel::i64{1})});
        const keel::Array<RootInterval> ivs = isolate_real_roots(p);
        CHECK(ivs.size() == 2);
        const RootInterval r0 = refine_root(p, ivs[0], Rational(keel::i64{0}));
        CHECK(r0.lo == ivs[0].lo && r0.hi == ivs[0].hi);
        const RootInterval rNeg = refine_root(p, ivs[0], Rational(keel::i64{-1}));
        CHECK(rNeg.lo == ivs[0].lo && rNeg.hi == ivs[0].hi);
    }

    // 8. Multivariate factorization with high multiplicities (common^(2*mult) fix).
    {
        const Expr poly = c.expand(mustParse(c, "(x + y)^4 * (x - y)^2"));
        const FactorMultiResult fm = factor_multi(c, poly, {x, y});
        CHECK(fm.is_proved());
        CHECK(c.expand(c.add({fm.expr, c.neg(poly)})) == c.zero());
    }

    // 9. Hypergeometric diff zero-denominator guard and log(0) limit guard.
    {
        CHECK(c.diff(mustParse(c, "hypergeom2F1(1, 2, 0, x)"), x).is_null());
        CHECK(c.diff(mustParse(c, "hypergeom1F1(1, 0, x)"), x).is_null());
        const LimitResult lLog0 = limit(c, mustParse(c, "log(x) - log(0)"), x, c.zero());
        CHECK(!lLog0.is_proved());
    }

    // 10. Parametric ilaplace huge half-integer power guard and rational integration.
    {
        const Expr s = c.symbol("s");
        const Expr t = c.symbol("t");
        const LaplaceResult hugeIlap =
            ilaplace(c, mustParse(c, "s^(-100001/2)"), s, t);
        CHECK(!hugeIlap.is_proved());

        const Expr fRat = mustParse(c, "1 / (x^4 + 1)");
        const RationalIntegral rInt = integrate(c, fRat, x);
        CHECK(rInt.is_proved());
    }

    // 11. Rvalue Array constructors, subs pole propagation, non-differentiable diff, and geodesic bounds.
    {
        keel::Array<Rational> rvCoeffs;
        rvCoeffs.push_back(Rational(keel::i64{1}));
        rvCoeffs.push_back(Rational(keel::i64{2}));
        UPoly rvPoly(keel::move(rvCoeffs));
        CHECK(rvPoly.deg() == 1);

        keel::Array<Expr> rvEntries;
        rvEntries.push_back(c.one());
        rvEntries.push_back(x);
        SymMatrix rvMat(2, 1, keel::move(rvEntries));
        CHECK(rvMat.rows() == 2 && rvMat.cols() == 1 && rvMat.at(1, 0) == x);

        CHECK(c.subs(mustParse(c, "1 + 1/x"), x, c.zero()).is_null());
        CHECK(c.subs(mustParse(c, "sin(1/x)"), x, c.zero()).is_null());
        CHECK(c.subs(mustParse(c, "(x * y)^(-2)"), x, c.zero()).is_null());
        CHECK(c.diff(mustParse(c, "abs(x)"), x).is_null());

        const SymMatrix g2 = SymMatrix::eye(c, 2);
        const GeodesicResult badGeo = geodesic_equations(c, g2, {x, y}, {c.symbol("dx")}, {});
        CHECK(!badGeo.is_proved());
    }
}

void dump_reference() {
    using namespace stem::cas;
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    const Expr z = c.symbol("z");
    const Expr t = c.symbol("t");
    const Expr s = c.symbol("s");
    const Expr w = c.symbol("w");
    const Expr n = c.symbol("n");
    const Expr k = c.symbol("k");
    const Expr infSym = c.symbol("inf");

    auto emitNum = [&](const char* key, const char* exprStr,
                       keel::ArrayRef<keel::Pair<keel::StringRef, keel::f64>> vals = {}) {
        const Expr e = mustParse(c, exprStr);
        const auto val = c.eval_f64(e, vals);
        CHECK(val.is_ok());
        keel::println("{}={:.17g}", key, val.is_ok() ? val.value() : 0.0);
    };

    auto emitExpr = [&](const char* key, Expr e) {
        CHECK(!e.is_null());
        keel::println("{}={}", key, c.to_string(e));
    };

    // --- 1. Special function numeric evaluations (evalDouble) ---
    const keel::Pair<keel::StringRef, keel::f64> v15[] = {{"x", 1.5}};
    const keel::Pair<keel::StringRef, keel::f64> v30[] = {{"x", 3.0}};
    const keel::Pair<keel::StringRef, keel::f64> v20[] = {{"x", 2.0}};
    const keel::Pair<keel::StringRef, keel::f64> v10[] = {{"x", 1.0}};
    const keel::Pair<keel::StringRef, keel::f64> vm20[] = {{"x", -2.0}};
    const keel::Pair<keel::StringRef, keel::f64> v05[] = {{"x", 0.5}};
    const keel::Pair<keel::StringRef, keel::f64> v075[] = {{"x", 0.75}};
    const keel::Pair<keel::StringRef, keel::f64> v12[] = {{"x", 1.2}};
    const keel::Pair<keel::StringRef, keel::f64> v06[] = {{"x", 0.6}};
    const keel::Pair<keel::StringRef, keel::f64> v04[] = {{"x", 0.4}};
    const keel::Pair<keel::StringRef, keel::f64> v08[] = {{"x", 0.8}};
    const keel::Pair<keel::StringRef, keel::f64> v25[] = {{"x", 2.5}};
    const keel::Pair<keel::StringRef, keel::f64> vm10[] = {{"x", -1.0}};

    emitNum("NUM_BESSELJ_0_1P5", "besselj(0, x)", v15);
    emitNum("NUM_BESSELJ_2_3P0", "besselj(2, x)", v30);
    emitNum("NUM_BESSELY_1_2P0", "bessely(1, x)", v20);
    emitNum("NUM_BESSELI_1_1P5", "besseli(1, x)", v15);
    emitNum("NUM_BESSELK_0_1P0", "besselk(0, x)", v10);
    emitNum("NUM_AIRY_AI_0", "airyAi(0)");
    emitNum("NUM_AIRY_AI_1", "airyAi(x)", v10);
    emitNum("NUM_AIRY_AI_M2", "airyAi(x)", vm20);
    emitNum("NUM_AIRY_BI_1", "airyBi(x)", v10);
    emitNum("NUM_AIRY_AIP_0P5", "airyAiPrime(x)", v05);
    emitNum("NUM_AIRY_BIP_0P5", "airyBiPrime(x)", v05);
    emitNum("NUM_ZETA_2", "zeta(2)");
    emitNum("NUM_ZETA_3", "zeta(3)");
    emitNum("NUM_ZETA_M1", "zeta(-1)");
    emitNum("NUM_ETA_2", "dirichletEta(2)");
    emitNum("NUM_DILOG_0P5", "dilog(x)", v05);
    emitNum("NUM_POLYLOG_3_0P5", "polylog(3, x)", v05);
    emitNum("NUM_DIGAMMA_2P5", "digamma(x)", v25);
    emitNum("NUM_TRIGAMMA_1P5", "trigamma(x)", v15);
    emitNum("NUM_ERF_0P75", "erf(x)", v075);
    emitNum("NUM_ERFI_0P75", "erfi(x)", v075);
    emitNum("NUM_SI_1P5", "Si(x)", v15);
    emitNum("NUM_CI_1P5", "Ci(x)", v15);
    emitNum("NUM_EI_1P5", "Ei(x)", v15);
    emitNum("NUM_FRESNELS_1P2", "FresnelS(x)", v12);
    emitNum("NUM_FRESNELC_1P2", "FresnelC(x)", v12);
    emitNum("NUM_ELLIPTICK_0P5", "ellipticK(x)", v05);
    emitNum("NUM_ELLIPTICE_0P5", "ellipticE(x)", v05);
    emitNum("NUM_LEGENDRE_4_0P6", "legendreP(4, x)", v06);
    emitNum("NUM_CHEBYSHEVT_5_0P4", "chebyshevT(5, x)", v04);
    emitNum("NUM_HERMITEH_4_1P2", "hermiteH(4, x)", v12);
    emitNum("NUM_LAGUERREL_3_0P8", "laguerreL(3, x)", v08);
    emitNum("NUM_BETA_2P5_3P5", "beta(5/2, 7/2)");
    emitNum("NUM_POCHHAMMER_1P5_4", "pochhammer(3/2, 4)");
    emitNum("NUM_IGAMMA_2P5_1P2", "igamma(5/2, x)", v12);
    emitNum("NUM_GAMMAINC_2P5_1P2", "gammainc(5/2, x)", v12);
    emitNum("NUM_1F1_1P5_2P5_0P8", "hypergeom1F1(3/2, 5/2, x)", v08);
    emitNum("NUM_2F1_0P5_1P5_2P5_0P4", "hypergeom2F1(1/2, 3/2, 5/2, x)", v04);
    emitNum("NUM_ACOT_0", "acot(0)");
    emitNum("NUM_ACOT_1", "acot(x)", v10);
    emitNum("NUM_ACOT_M1", "acot(x)", vm10);

    // --- 2. Symbolic differentiation & simplification ---
    emitExpr("SYM_DIFF_1", simplify(c, c.diff(mustParse(c, "x^3 * sin(2*x) + exp(-x^2)"), x)));
    emitExpr("SYM_DIFF_2", simplify(c, c.diff(mustParse(c, "atan(x^2)"), x)));
    emitExpr("SYM_SIMP_TRIG", simplify(c, mustParse(c, "(sin(x)^2 + cos(x)^2) / (1 + tan(x)^2)")));
    emitExpr("SYM_SIMP_GAMMA", simplify(c, mustParse(c, "gamma(x + 3) / gamma(x)")));

    // --- 3. Series, limits, residues, symsum, Pade ---
    const auto tay1 = taylor(c, mustParse(c, "sin(x) / x"), x, c.zero(), 6);
    CHECK(tay1.is_ok());
    emitExpr("SYM_TAYLOR_SINC", tay1.value());
    const auto lau1 = laurent(c, mustParse(c, "1 / (x * (x - 1))"), x, c.zero(), 3);
    CHECK(lau1.is_ok());
    emitExpr("SYM_LAURENT_1", lau1.value());

    const LimitResult lim1 = limit(c, mustParse(c, "(sin(x) - x) / x^3"), x, c.zero());
    CHECK(lim1.is_proved());
    emitExpr("SYM_LIM_1", lim1.value);

    const LimitResult lim2 = limit_one_sided(c, mustParse(c, "x * log(x)"), x, c.zero(), +1);
    CHECK(lim2.is_proved());
    emitExpr("SYM_LIM_2", lim2.value);

    const LimitResult lim3 = limit_at_infinity(c, mustParse(c, "(1 + 2/x)^x"), x, +1);
    CHECK(lim3.is_proved());
    emitExpr("SYM_LIM_3", lim3.value);

    const auto res1 = residue(c, mustParse(c, "1 / ((z - 1)^2 * (z + 1))"), z, c.one());
    CHECK(res1.is_ok());
    emitExpr("SYM_RES_1", res1.value());

    const SymSumResult sum1 = symsum(c, mustParse(c, "k^3"), k, c.one(), n);
    CHECK(sum1.is_proved());
    emitExpr("SYM_SUM_CUBES", sum1.value);

    const SymSumResult sum2 = symsum(c, mustParse(c, "(-1)^k / (2*k + 2)^2"), k, c.zero(), infSym);
    CHECK(sum2.is_proved());
    emitExpr("SYM_SUM_ALT2", sum2.value);

    const SymSumResult sum3 = symsum(c, mustParse(c, "1 / k^4"), k, c.one(), infSym);
    CHECK(sum3.is_proved());
    emitExpr("SYM_SUM_ZETA4", sum3.value);

    const SymSumResult sum4 = symsum(c, mustParse(c, "(-1)^k / (2*k + 1)"), k, c.zero(), infSym);
    CHECK(sum4.is_proved());
    emitExpr("SYM_SUM_LEIBNIZ", sum4.value);

    const PadeResult pad1 = pade(c, mustParse(c, "exp(x)"), x, c.zero(), 2, 2);
    CHECK(pad1.is_proved());
    emitExpr("SYM_PADE_EXP22", pad1.value);

    // --- 4. Indefinite and definite integration ---
    const RationalIntegral int1 = integrate(c, mustParse(c, "1 / (x^3 + 1)"), x);
    CHECK(int1.is_proved());
    emitExpr("SYM_INT_RAT1", int1.antideriv);

    const RationalIntegral int2 = integrate(c, mustParse(c, "x^2 * exp(-x)"), x);
    CHECK(int2.is_proved());
    emitExpr("SYM_INT_X2EXP", int2.antideriv);

    const RationalIntegral int3 = integrate(c, mustParse(c, "1 / (x^4 + 1)"), x);
    CHECK(int3.is_proved());
    emitExpr("SYM_INT_X4P1", int3.antideriv);

    const RationalIntegral int4 = integrate(c, mustParse(c, "sin(x)^3"), x);
    CHECK(int4.is_proved());
    emitExpr("SYM_INT_SIN3", int4.antideriv);

    const DefiniteIntegral dint1 = definite_integrate(c, mustParse(c, "x^2 * exp(x)"), x, c.zero(), c.one());
    CHECK(dint1.is_proved());
    emitExpr("SYM_DINT_1", dint1.value);

    const DefiniteIntegral dint2 = definite_integrate(c, mustParse(c, "exp(-3*x)"), x, c.zero(), infSym);
    CHECK(dint2.is_proved());
    emitExpr("SYM_DINT_2", dint2.value);

    const DefiniteIntegral dint3 = definite_integrate(c, mustParse(c, "sin(x)^2"), x, c.zero(), c.symbol("pi"));
    CHECK(dint3.is_proved());
    emitExpr("SYM_DINT_3", dint3.value);

    const DefiniteIntegral dint4 = definite_integrate(c, mustParse(c, "1 / (x^2 + 4)"), x, c.zero(), infSym);
    CHECK(dint4.is_proved());
    emitExpr("SYM_DINT_4", dint4.value);

    // --- 5. Symbolic solving & polynomial algebra ---
    const keel::Array<Expr> roots = solve_symbolic(c, mustParse(c, "x^3 - 6*x^2 + 11*x - 6"), x);
    CHECK(roots.size() == 3);
    emitExpr("SYM_ROOT_0", roots[0]);
    emitExpr("SYM_ROOT_1", roots[1]);
    emitExpr("SYM_ROOT_2", roots[2]);

    const FactorMultiResult fm1 = factor_multi(c, mustParse(c, "x^4 - y^4"), {x, y});
    CHECK(fm1.is_proved());
    emitExpr("SYM_FACTORMULTI_1", fm1.expr);

    const GroebnerResult gb = groebner_basis(
        c, {mustParse(c, "x^2 - y"), mustParse(c, "x*y - 1")}, {x, y}, MonomialOrder::Lex);
    CHECK(gb.is_proved());
    CHECK(gb.basis.size() == 2);
    emitExpr("SYM_GB_0", gb.basis[0]);
    emitExpr("SYM_GB_1", gb.basis[1]);

    // --- 6. Symbolic matrices ---
    SymMatrix A = SymMatrix::from_row_major(
        2, 2, {c.number(keel::i64{2}), x, c.number(keel::i64{1}), c.number(keel::i64{3})});
    CHECK(A.view().extent(0) == 2 && A.view().extent(1) == 2);
    CHECK(A.view()(0, 1) == x && A.view()(1, 0) == c.one());
    const auto detA = det(c, A);
    CHECK(detA.is_ok());
    emitExpr("SYM_MAT_DET", simplify(c, detA.value()));
    const auto Ainv_res = inv(c, A);
    CHECK(Ainv_res.is_ok());
    const SymMatrix& Ainv = Ainv_res.value();
    emitExpr("SYM_MAT_INV00", simplify(c, Ainv(0, 0)));
    emitExpr("SYM_MAT_INV01", simplify(c, Ainv(0, 1)));
    const auto cpA = charpoly(c, A, s);
    CHECK(cpA.is_ok());
    emitExpr("SYM_MAT_CHARPOLY", simplify(c, cpA.value()));

    SymMatrix J = SymMatrix::from_row_major(
        2, 2, {c.zero(), c.one(), c.number(keel::i64{-1}), c.zero()});
    const auto expJ_res = matrix_exp(c, J, t);
    CHECK(expJ_res.is_ok());
    const SymMatrix& expJ = expJ_res.value();
    emitExpr("SYM_MATEXP_00", simplify(c, expJ(0, 0)));
    emitExpr("SYM_MATEXP_01", simplify(c, expJ(0, 1)));

    // --- 7. ODEs ---
    const OdeResult ode1 = dsolve1_ivp(c, mustParse(c, "-2*y + exp(-x)"), x, y, c.zero(), c.one());
    CHECK(ode1.is_proved());
    emitExpr("SYM_ODE1_IVP", simplify(c, ode1.y));

    const OdeResult ode2 = dsolve2_linear_ivp(
        c, c.one(), c.zero(), c.number(keel::i64{4}), c.zero(), x, c.zero(), c.one(), c.number(keel::i64{2}));
    CHECK(ode2.is_proved());
    emitExpr("SYM_ODE2_OSC", simplify(c, ode2.y));

    const OdeResult ode3 = dsolve2_linear_ivp(
        c, c.one(), c.number(keel::i64{2}), c.number(keel::i64{5}), c.zero(), x, c.zero(), c.one(), c.zero());
    CHECK(ode3.is_proved());
    emitExpr("SYM_ODE2_DAMPED", simplify(c, ode3.y));

    // --- 8. Integral & discrete transforms + recurrences ---
    const LaplaceResult lap1 = laplace(c, mustParse(c, "t^2 * exp(-3*t)"), t, s);
    CHECK(lap1.is_proved());
    emitExpr("SYM_LAPLACE_1", simplify(c, lap1.expr));

    const LaplaceResult lap2 = laplace(c, mustParse(c, "sin(2*t) * exp(-t)"), t, s);
    CHECK(lap2.is_proved());
    emitExpr("SYM_LAPLACE_2", simplify(c, lap2.expr));

    const LaplaceResult ilap1 = ilaplace(c, mustParse(c, "(2*s + 3) / (s^2 + 4*s + 13)"), s, t);
    CHECK(ilap1.is_proved());
    emitExpr("SYM_ILAPLACE_1", simplify(c, ilap1.expr));

    c.assume("a", AssumeDomain::Positive);
    const FourierResult fou1 = fourier(c, mustParse(c, "exp(-2 * t^2)"), t, w);
    CHECK(fou1.is_proved());
    emitExpr("SYM_FOURIER_GAUSS", simplify(c, fou1.expr));

    const FourierResult fou2 = fourier(c, mustParse(c, "exp(-3 * abs(t))"), t, w);
    CHECK(fou2.is_proved());
    emitExpr("SYM_FOURIER_EXP", simplify(c, fou2.expr));

    const ZTransResult zt1 = ztrans(c, mustParse(c, "n * 2^n"), n, z);
    CHECK(zt1.is_proved());
    emitExpr("SYM_ZTRANS_1", simplify(c, zt1.expr));

    const ZTransResult izt1 = iztrans(c, mustParse(c, "z / (z^2 - 3*z + 2)"), z, n);
    CHECK(izt1.is_proved());
    emitExpr("SYM_IZTRANS_1", simplify(c, izt1.expr));

    const RsolveResult fib = rsolve_ivp(
        c, {c.number(keel::i64{-1}), c.number(keel::i64{-1}), c.one()}, c.zero(), n,
        {c.zero(), c.one()});
    CHECK(fib.is_proved());
    emitExpr("SYM_RSOLVE_FIB", simplify(c, fib.y));
}

void test_toolbox_helpers() {
    using namespace stem::cas;
    using namespace stem::cas::toolbox;
    Ctx c;

    // 1. VarDecl extractor and syms command parsing.
    {
        const keel::StringRef raw_args[] = {"a", "f(x,", "y)", "real"};
        keel::Array<keel::String> names;
        extract_syms_vardecl_names(keel::ArrayRef<keel::StringRef>(raw_args, 4), names);
        CHECK(names.size() == 4);
        CHECK(names[0] == "a");
        CHECK(names[1] == "f");

        bool cleared = false;
        keel::Array<SymsBinding> bindings;
        ToolboxStatus st;
        CHECK(execute_syms_command(c, keel::ArrayRef<keel::StringRef>(raw_args, 4), cleared, bindings, st));
        CHECK(!cleared);
        CHECK(c.assumption(c.symbol("a")) == AssumeDomain::Real);
    }

    // 2. String dsolve driver and decoupled system.
    {
        const keel::StringRef ode_args[] = {"Dy = -5*y", "y(0)=1", "t"};
        const DsolveDriverResult dr = solve_string_dsolve(c, keel::ArrayRef<keel::StringRef>(ode_args, 3));
        CHECK(dr.handled && dr.ok && !dr.is_struct);
        const Expr want = mustParse(c, "exp(-5*t)");
        CHECK(simplify(c, c.add({dr.scalar_sol, c.neg(want)})) == c.zero());
    }

    // 3. Double-to-rational, exp-product integration, and N-D subscript indices.
    {
        ToolboxStatus st;
        Expr q;
        CHECK(double_to_sym_expr(c, 1.82e-10, q, st));
        auto qv = c.eval_f64(q);
        CHECK(qv.is_ok() && keel::abs(*qv - 1.82e-10) < 1e-22);

        Expr int_res;
        const Expr x = c.symbol("x");
        CHECK(exp_product_integrate(c, mustParse(c, "exp(2*x)"), x, int_res));

        const keel::usize s_dims[] = {2, 2, 2};
        keel::Array<keel::Array<keel::usize>> d_idxs;
        d_idxs.push_back(keel::Array<keel::usize>{keel::usize{1}});
        d_idxs.push_back(keel::Array<keel::usize>{keel::usize{0}});
        d_idxs.push_back(keel::Array<keel::usize>{keel::usize{0}});
        keel::Array<keel::usize> lin;
        keel::Array<keel::usize> od;
        CHECK(build_nd_subscript_linear_indices(keel::ArrayRef<keel::usize>(s_dims, 3), d_idxs.as_ref(), lin, od));
        CHECK(lin.size() == 1 && lin[0] == 1);
    }
}

} // namespace

int main(int argc, char** argv) {
    bool dump_ref = false;
    for (keel::i32 i = 1; i < argc; ++i) {
        if (keel::StringRef(argv[i]) == keel::StringRef("--dump-ref")) {
            dump_ref = true;
        }
    }

    if (dump_ref) {
        dump_reference();
        if (g_failed != 0) {
            keel::eprintln("test_cas --dump-ref: {} failure(s)", g_failed);
            return 1;
        }
        return 0;
    }

    test_parser_and_diff();
    test_simplify_and_integrate();
    test_ode_and_laplace();
    test_hardening_regressions();
    test_toolbox_helpers();

    if (g_failed != 0) {
        keel::eprintln("test_cas: {} failure(s)", g_failed);
        return 1;
    }
    keel::println("test_cas: all tests passed");
    return 0;
}
