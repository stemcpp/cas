#include <keel/core.h>
#include "keel/cas/ode/dsolve.h"

#include "test_parse_helper.hpp"
#include "keel/cas/core/simplify.h"

#include <gtest/gtest.h>

#include <cmath>
#include <random>
#include <string>
#include "cas_internal.h"

namespace keel::cas {

using namespace keel::cas;
namespace {

Expr P(Ctx &c, const std::string &s) { return parseExpr(c, s); }

bool checkOde1(Ctx &c, Expr ySol, Expr rhs, Expr x, Expr y)
{
    const Expr dy = c.diff(ySol, x);
    const Expr rhsSub = c.subs(rhs, y, ySol);
    const Expr res = c.simplify(c.add({dy, c.neg(rhsSub)}));
    if (c.is_zero(res))
        return true;
    const Expr rat = simplify_rational_expr(c, res);
    if (!rat.is_null() && c.is_zero(c.simplify(c.expand(c.expand(rat)))))
        return true;
    return false;
}

bool checkOde2(Ctx &c, Expr ySol, Expr a, Expr b, Expr d, Expr f, Expr x)
{
    const Expr dy = c.diff(ySol, x);
    const Expr d2y = c.diff(dy, x);
    const Expr lhs = c.add({c.mul({a, d2y}), c.mul({b, dy}), c.mul({d, ySol})});
    const Expr res = c.simplify(c.add({lhs, c.neg(f)}));
    return c.is_zero(res);
}

bool sameExpr(Ctx &c, Expr a, Expr b)
{
    return c.is_zero(c.simplify(c.add({a, c.neg(b)})));
}

// ============================================================================
// Layer 1: Fixed oracle vectors
// ============================================================================

TEST(DsolveTest, FirstOrderQuadratureAndLinear)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");

    // 1. Pure quadrature: y' = 3*x^2 - 2*x + 1 -> y = x^3 - x^2 + x + C1
    {
        const Expr rhs = P(c, "3*x^2 - 2*x + 1");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y));
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "x^3 - x^2 + x + C1")));
    }

    // 2. Constant-coefficient linear: y' = -2*y + 4 -> y = 2 + C1 * exp(-2*x)
    {
        const Expr rhs = P(c, "-2*y + 4");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y));
    }

    // 3. Linear with exponential forcing: y' = -3*y + exp(-x)
    {
        const Expr rhs = P(c, "-3*y + exp(-x)");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y));
    }

    // 4. Variable-coefficient linear: y' = (2/x)*y + x^3
    // Integrating factor mu = x^-2 -> d/dx(y/x^2) = x -> y = x^4/2 + C1*x^2
    {
        const Expr rhs = P(c, "(2/x)*y + x^3");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y));
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "1/2*x^4 + C1*x^2")));
    }
}

TEST(DsolveTest, FirstOrderSeparableAndBernoulli)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");

    // 1. Separable: y' = x * y^2 -> -1/y = x^2/2 + C1 -> y = -1 / (x^2/2 + C1)
    {
        const Expr rhs = P(c, "x * y^2");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y));
    }

    // 2. Separable: y' = (2*x) / y -> y^2/2 = x^2 + C1
    {
        const Expr rhs = P(c, "2*x / y");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y));
    }

    // 3. Bernoulli (n = 2): y' = (1/x)*y + x*y^2
    {
        const Expr rhs = P(c, "(1/x)*y + x*y^2");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y));
    }
}

TEST(DsolveTest, FirstOrderIVP)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");

    // 1. y' = -2*y + 6, y(0) = 5 -> y(x) = 3 + 2*exp(-2*x)
    {
        const Expr rhs = P(c, "-2*y + 6");
        const OdeResult sol = dsolve1_ivp(c, rhs, x, y, c.zero(), c.number(5));
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "3 + 2*exp(-2*x)")))
            << "got: " << c.to_string(sol.y).c_str();
    }

    // 2. Separable IVP: y' = x * y^2, y(0) = 1 -> y(x) = 2 / (2 - x^2)
    {
        const Expr rhs = P(c, "x * y^2");
        const OdeResult sol = dsolve1_ivp(c, rhs, x, y, c.zero(), c.one());
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "2 / (2 - x^2)")))
            << "got: " << c.to_string(sol.y).c_str();
    }
}

TEST(DsolveTest, SecondOrderHomogeneousThreeRegimes)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Overdamped (distinct real roots r = 1, 2): y'' - 3*y' + 2*y = 0
    {
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.number(-3), c.number(2), c.zero(), x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.number(-3), c.number(2), c.zero(), x));
    }

    // 2. Critically damped (repeated root r = -2): y'' + 4*y' + 4*y = 0
    {
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.number(4), c.number(4), c.zero(), x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.number(4), c.number(4), c.zero(), x));
    }

    // 3. Undamped harmonic oscillator (r = +-2i): y'' + 4*y = 0
    {
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.zero(), c.number(4), c.zero(), x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.zero(), c.number(4), c.zero(), x));
    }

    // 4. Underdamped oscillator (r = -1 +- 2i): y'' + 2*y' + 5*y = 0
    {
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.number(2), c.number(5), c.zero(), x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.number(2), c.number(5), c.zero(), x));
    }
}

TEST(DsolveTest, SecondOrderForcedAndResonance)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Polynomial forcing: y'' - y = x^2
    {
        const Expr fx = P(c, "x^2");
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.zero(), c.number(-1), fx, x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.zero(), c.number(-1), fx, x));
    }

    // 2. Polynomial forcing with d = 0 resonance: y'' + y' = 2*x
    {
        const Expr fx = P(c, "2*x");
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.one(), c.zero(), fx, x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.one(), c.zero(), fx, x));
    }

    // 3. Non-resonant exponential forcing: y'' - 3*y' + 2*y = 4*exp(3*x)
    {
        const Expr fx = P(c, "4*exp(3*x)");
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.number(-3), c.number(2), fx, x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.number(-3), c.number(2), fx, x));
    }

    // 4. Simple exponential resonance (k = 1 is a simple root): y'' - 3*y' + 2*y = exp(x)
    {
        const Expr fx = P(c, "exp(x)");
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.number(-3), c.number(2), fx, x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.number(-3), c.number(2), fx, x));
    }

    // 5. Double exponential resonance (k = 1 is a double root): y'' - 2*y' + y = 6*exp(x)
    {
        const Expr fx = P(c, "6*exp(x)");
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.number(-2), c.one(), fx, x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.number(-2), c.one(), fx, x));
    }

    // 6. Non-resonant trigonometric forcing: y'' + 4*y = 3*sin(x)
    {
        const Expr fx = P(c, "3*sin(x)");
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.zero(), c.number(4), fx, x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.zero(), c.number(4), fx, x));
    }

    // 7. Pure trigonometric resonance: y'' + 4*y = 8*sin(2*x)
    {
        const Expr fx = P(c, "8*sin(2*x)");
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.zero(), c.number(4), fx, x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol.y, c.one(), c.zero(), c.number(4), fx, x));
    }
}

TEST(DsolveTest, SecondOrderIVP)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Harmonic oscillator IVP: y'' + y = 0, y(0) = 1, y'(0) = 2 -> cos(x) + 2*sin(x)
    {
        const OdeResult sol = dsolve2_linear_ivp(
            c, c.one(), c.zero(), c.one(), c.zero(), x, c.zero(), c.one(), c.number(2));
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "cos(x) + 2*sin(x)")))
            << "got: " << c.to_string(sol.y).c_str();
    }

    // 2. Critically damped IVP: y'' + 2*y' + y = 0, y(0) = 1, y'(0) = 0 -> (1 + x)*exp(-x)
    {
        const OdeResult sol = dsolve2_linear_ivp(
            c, c.one(), c.number(2), c.one(), c.zero(), x, c.zero(), c.one(), c.zero());
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "(1 + x)*exp(-x)")))
            << "got: " << c.to_string(sol.y).c_str();
    }

    // 3. Resonant forced IVP: y'' + y = cos(x), y(0) = 0, y'(0) = 0 -> 1/2*x*sin(x)
    {
        const Expr fx = P(c, "cos(x)");
        const OdeResult sol = dsolve2_linear_ivp(
            c, c.one(), c.zero(), c.one(), fx, x, c.zero(), c.zero(), c.zero());
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "1/2*x*sin(x)")))
            << "got: " << c.to_string(sol.y).c_str();
    }
}

// ============================================================================
// Layer 2: Property tests — randomized 1st- and 2nd-order linear ODEs
// ============================================================================

TEST(DsolveTest, RandomFirstAndSecondOrderLinearProperty)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    std::mt19937 rng(0xD5017E42u);
    std::uniform_int_distribution<int> coeffDist(-4, 4);

    for (int iter = 0; iter < 40; ++iter) {
        int a = coeffDist(rng);
        if (a == 0)
            a = 1;
        const int c0 = coeffDist(rng);
        const int c1 = coeffDist(rng);
        // 1st-order: y' = -a*y + c0 + c1*x
        const Expr rhs = c.add({c.mul({c.number(-a), y}),
                                c.number(c0), c.mul({c.number(c1), x})});
        const OdeResult sol1 = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol1.is_proved()) << "iter " << iter << ": " << sol1.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol1.y, rhs, x, y));

        // 2nd-order: y'' + a*y' + b*y = c0 + c1*x
        const int b = coeffDist(rng);
        const Expr fx = c.add({c.number(c0), c.mul({c.number(c1), x})});
        const OdeResult sol2 =
            dsolve2_linear(c, c.one(), c.number(a), c.number(b), fx, x);
        ASSERT_TRUE(sol2.is_proved()) << "iter " << iter << ": " << sol2.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sol2.y, c.one(), c.number(a), c.number(b), fx, x));
    }
}

// ============================================================================
// Layer 3: Boundary & edge cases
// ============================================================================

TEST(DsolveTest, BoundaryAndEdgeCases)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    const Expr C1 = c.symbol("C1");

    // 1. Null inputs return Unevaluated cleanly
    EXPECT_FALSE(dsolve1(c, Expr{}, x, y).is_proved());
    EXPECT_FALSE(dsolve2_linear(c, Expr{}, c.zero(), c.zero(), c.zero(), x).is_proved());

    // 2. Trivial ODE y' = 0 -> y = C1
    {
        const OdeResult sol = dsolve1(c, c.zero(), x, y);
        ASSERT_TRUE(sol.is_proved());
        EXPECT_EQ(sol.y, C1);
    }

    // 3. Free particle y'' = 0 -> y = C1 + C2*x
    {
        const OdeResult sol =
            dsolve2_linear(c, c.one(), c.zero(), c.zero(), c.zero(), x);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol.y, P(c, "C1 + C2*x")));
    }

    // 4. Non-elementary ODE y' = sin(x*y) returns honest Unevaluated
    {
        const OdeResult sol = dsolve1(c, P(c, "sin(x*y)"), x, y);
        EXPECT_FALSE(sol.is_proved());
        EXPECT_EQ(sol.status, keel::cas::CasStatus::Unevaluated);
    }
}

// ============================================================================
// Layer 1 & 2: First-Order Linear ODE Systems (dsolveSystem1Linear / IVP)
// ============================================================================

TEST(DsolveTest, LinearOdeSystemsDistinctRepeatedAndComplexEigenvalues)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Distinct real eigenvalues: y' = [1, 2; 2, 1] * y, y(0) = [1; -1] -> [exp(-x); -exp(-x)]
    //    and y(0) = [1; 1] -> [exp(3*x); exp(3*x)]
    {
        const SymMatrix A = SymMatrix::from_row_major(
            2, 2, {c.one(), c.number(2), c.number(2), c.one()});
        const OdeSystemResult gen = dsolve_system1_linear(c, A, x);
        ASSERT_TRUE(gen.is_proved()) << gen.reason.c_str();
        ASSERT_EQ(gen.y.size(), 2u);

        const OdeSystemResult ivp1 = dsolve_system1_linear_ivp(
            c, A, x, c.zero(), {c.one(), c.number(-1)});
        ASSERT_TRUE(ivp1.is_proved()) << ivp1.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp1.y[0], P(c, "exp(-x)")));
        EXPECT_TRUE(sameExpr(c, ivp1.y[1], P(c, "-exp(-x)")));

        const OdeSystemResult ivp2 = dsolve_system1_linear_ivp(
            c, A, x, c.zero(), {c.one(), c.one()});
        ASSERT_TRUE(ivp2.is_proved()) << ivp2.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp2.y[0], P(c, "exp(3*x)")));
        EXPECT_TRUE(sameExpr(c, ivp2.y[1], P(c, "exp(3*x)")));
    }

    // 2. Defective / repeated eigenvalue (Jordan block):
    //    y' = [2, 1; 0, 2] * y, y(0) = [1; 3] -> [(1 + 3*x)*exp(2*x); 3*exp(2*x)]
    {
        const SymMatrix A = SymMatrix::from_row_major(
            2, 2, {c.number(2), c.one(), c.zero(), c.number(2)});
        const OdeSystemResult ivp = dsolve_system1_linear_ivp(
            c, A, x, c.zero(), {c.one(), c.number(3)});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y[0], P(c, "(1 + 3*x)*exp(2*x)")));
        EXPECT_TRUE(sameExpr(c, ivp.y[1], P(c, "3*exp(2*x)")));
    }

    // 3. Complex-conjugate eigenvalues alpha +- i*w (-1 +- 2*i):
    //    y' = [-1, -2; 2, -1] * y, y(0) = [1; 0] -> [exp(-x)*cos(2*x); exp(-x)*sin(2*x)]
    {
        const SymMatrix A = SymMatrix::from_row_major(
            2, 2, {c.number(-1), c.number(-2), c.number(2), c.number(-1)});
        const OdeSystemResult ivp = dsolve_system1_linear_ivp(
            c, A, x, c.zero(), {c.one(), c.zero()});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y[0], P(c, "exp(-x)*cos(2*x)")));
        EXPECT_TRUE(sameExpr(c, ivp.y[1], P(c, "exp(-x)*sin(2*x)")));
    }

    // 4. 3x3 Jordan block with non-zero initial point x0 = 1:
    //    y' = [-1, 1, 0; 0, -1, 1; 0, 0, -1] * y, y(1) = [0; 0; 2]
    //    -> [(x - 1)^2 * exp(-(x - 1)); 2*(x - 1)*exp(-(x - 1)); 2*exp(-(x - 1))]
    {
        const SymMatrix A = SymMatrix::from_row_major(
            3, 3,
            {c.number(-1), c.one(), c.zero(), c.zero(),
             c.number(-1), c.one(), c.zero(), c.zero(),
             c.number(-1)});
        const OdeSystemResult ivp = dsolve_system1_linear_ivp(
            c, A, x, c.one(), {c.zero(), c.zero(), c.number(2)});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(
            sameExpr(c, ivp.y[0], P(c, "(x - 1)^2*exp(1 - x)")));
        EXPECT_TRUE(
            sameExpr(c, ivp.y[1], P(c, "2*(x - 1)*exp(1 - x)")));
        EXPECT_TRUE(sameExpr(c, ivp.y[2], P(c, "2*exp(1 - x)")));
    }

    // 5. Inhomogeneous forced system:
    //    y' = [0, 1; -1, 0] * y + [0; cos(x)], y(0) = [0; 0]
    //    -> [1/2*x*sin(x); 1/2*sin(x) + 1/2*x*cos(x)]
    {
        const SymMatrix A = SymMatrix::from_row_major(
            2, 2, {c.zero(), c.one(), c.number(-1), c.zero()});
        const std::vector<Expr> f = {c.zero(), P(c, "cos(x)")};
        const OdeSystemResult ivp = dsolve_system1_linear_ivp(
            c, A, f, x, c.zero(), {c.zero(), c.zero()});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y[0], P(c, "1/2*x*sin(x)")));
        EXPECT_TRUE(
            sameExpr(c, ivp.y[1], P(c, "1/2*sin(x) + 1/2*x*cos(x)")));
    }
}

TEST(DsolveTest, PropertyRandom2x2LinearOdeSystems)
{
    Ctx c;
    const Expr x = c.symbol("x");
    std::mt19937 rng(0x5150DE01u);
    std::uniform_int_distribution<int> d(-3, 3);

    for (int iter = 0; iter < 35; ++iter) {
        const SymMatrix A = SymMatrix::from_row_major(
            2, 2,
            {c.number(d(rng)), c.number(d(rng)),
             c.number(d(rng)), c.number(d(rng))});
        const std::vector<Expr> y0 = {c.number(d(rng)), c.number(d(rng))};
        const OdeSystemResult res =
            dsolve_system1_linear_ivp(c, A, x, c.zero(), y0);
        ASSERT_TRUE(res.is_proved())
            << "iter " << iter << " A=" << A.to_string(c).c_str() << ": " << res.reason.c_str();
        ASSERT_EQ(res.y.size(), 2u);
        for (keel::usize i = 0; i < 2; ++i) {
            const Expr dy = c.diff(res.y[i], x);
            const Expr rhs = c.add(
                {c.mul({A.at(i, 0), res.y[0]}), c.mul({A.at(i, 1), res.y[1]})});
            EXPECT_TRUE(sameExpr(c, dy, rhs)) << "iter " << iter << " comp " << i;
            EXPECT_TRUE(sameExpr(c, c.subs(res.y[i], x, c.zero()), y0[i]))
                << "iter " << iter << " init " << i;
        }
    }
}

// ============================================================================
// Item 56: Homogeneous & Exact 1st-Order ODEs, 2nd-Order Euler-Cauchy ODEs,
//          and N-th Order Constant-Coefficient Linear ODEs
// ============================================================================

TEST(DsolveTest, FirstOrderHomogeneousAndExactOde)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");

    // 1. Homogeneous 1st-order ODE: y' = y/x + exp(y/x)
    {
        const Expr rhs = P(c, "y/x + exp(y/x)");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y))
            << "got: " << c.to_string(sol.y).c_str();

        // IVP: y(1) = 0 -> -x * log(1 - log(x)) = x * log(1 / (1 - log(x)))
        const OdeResult ivp = dsolve1_ivp(c, rhs, x, y, c.one(), c.zero());
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(checkOde1(c, ivp.y, rhs, x, y))
            << "got: " << c.to_string(ivp.y).c_str();
        EXPECT_TRUE(c.is_zero(c.simplify(c.subs(ivp.y, x, c.one()))))
            << "got at x=1: " << c.to_string(c.subs(ivp.y, x, c.one())).c_str();
    }

    // 2. Homogeneous rational ODE: y' = (x^2 + y^2) / (x * y)
    {
        const Expr rhs = P(c, "(x^2 + y^2)/(x*y)");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y))
            << "got: " << c.to_string(sol.y).c_str();
    }

    // 3. Exact 1st-order ODE: (2*x*y + 3*x^2)*dx + (x^2 + 2*y)*dy = 0
    //    <=> y' = -(2*x*y + 3*x^2) / (x^2 + 2*y)
    {
        const Expr rhs = P(c, "-(2*x*y + 3*x^2)/(x^2 + 2*y)");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y))
            << "got: " << c.to_string(sol.y).c_str();
    }

    // 4. Integrating factor mu(x) = x: (3*x*y + y^2)*dx + (x^2 + x*y)*dy = 0
    //    <=> y' = -(3*x*y + y^2) / (x^2 + x*y)
    {
        const Expr rhs = P(c, "-(3*x*y + y^2)/(x^2 + x*y)");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y))
            << "got: " << c.to_string(sol.y).c_str();
    }

    // 5. Integrating factor mu(y) = y^(-2): dx + ((y^2 - x)/y)*dy = 0
    //    <=> y' = -y / (y^2 - x)
    {
        const Expr rhs = P(c, "-y/(y^2 - x)");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, sol.y, rhs, x, y))
            << "got: " << c.to_string(sol.y).c_str();
    }
}

TEST(DsolveTest, SecondOrderEulerCauchyOdeAndIVP)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Distinct real indicial roots: x^2*y'' - 2*x*y' + 2*y = 0 (r = 1, 2)
    //    IVP: y(1) = 3, y'(1) = 5 -> x + 2*x^2
    {
        const OdeResult gen = dsolve2_euler_cauchy(
            c, c.one(), c.number(-2), c.number(2), c.zero(), x);
        ASSERT_TRUE(gen.is_proved()) << gen.reason.c_str();

        const OdeResult ivp = dsolve2_euler_cauchy_ivp(
            c, c.one(), c.number(-2), c.number(2), c.zero(), x, c.one(),
            c.number(3), c.number(5));
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "x + 2*x^2")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 2. Repeated indicial root: x^2*y'' + 3*x*y' + y = 0 (r = -1)
    //    IVP: y(1) = 2, y'(1) = 1 -> (2 + 3*log(x)) / x
    {
        const OdeResult ivp = dsolve2_euler_cauchy_ivp(
            c, c.one(), c.number(3), c.one(), c.zero(), x, c.one(),
            c.number(2), c.one());
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "(2 + 3*log(x))/x")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 3. Complex-conjugate indicial roots: x^2*y'' + x*y' + 4*y = 0 (r = +-2*i)
    //    IVP: y(1) = 1, y'(1) = 4 -> cos(2*log(x)) + 2*sin(2*log(x))
    {
        const OdeResult ivp = dsolve2_euler_cauchy_ivp(
            c, c.one(), c.one(), c.number(4), c.zero(), x, c.one(),
            c.one(), c.number(4));
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "cos(2*log(x)) + 2*sin(2*log(x))")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 4. Inhomogeneous Euler-Cauchy: x^2*y'' - 2*x*y' + 2*y = 2*x^3
    //    IVP: y(1) = 1, y'(1) = 3 -> x^3
    {
        const Expr fx = P(c, "2*x^3");
        const OdeResult ivp = dsolve2_euler_cauchy_ivp(
            c, c.one(), c.number(-2), c.number(2), fx, x, c.one(),
            c.one(), c.number(3));
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "x^3")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 5. Resonant Euler-Cauchy with double root r = 1:
    //    x^2*y'' - x*y' + y = x,  y(1) = 0, y'(1) = 0 -> 1/2*x*log(x)^2
    {
        const OdeResult ivp = dsolve2_euler_cauchy_ivp(
            c, c.one(), c.number(-1), c.one(), x, x, c.one(),
            c.zero(), c.zero());
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "1/2*x*log(x)^2")))
            << "got: " << c.to_string(ivp.y).c_str();
    }
}

TEST(DsolveTest, NthOrderConstantCoefficientLinearOdeAndIVP)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. 3rd-order distinct roots: y''' - 6*y'' + 11*y' - 6*y = 0 (r = 1, 2, 3)
    //    IVP: y(0) = 3, y'(0) = 6, y''(0) = 14 -> exp(x) + exp(2*x) + exp(3*x)
    {
        const std::vector<Expr> coeffs = {
            c.number(-6), c.number(11), c.number(-6), c.one()};
        const OdeResult ivp = dsolve_n_linear_ivp(
            c, coeffs, c.zero(), x, c.zero(),
            {c.number(3), c.number(6), c.number(14)});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "exp(x) + exp(2*x) + exp(3*x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 2. 3rd-order triple root with resonant forcing:
    //    (D - 1)^3 y = y''' - 3*y'' + 3*y' - y = 6*exp(x)
    //    IVP: y(0) = 0, y'(0) = 0, y''(0) = 0 -> x^3 * exp(x)
    {
        const std::vector<Expr> coeffs = {
            c.number(-1), c.number(3), c.number(-3), c.one()};
        const Expr fx = P(c, "6*exp(x)");
        const OdeResult ivp = dsolve_n_linear_ivp(
            c, coeffs, fx, x, c.zero(), {c.zero(), c.zero(), c.zero()});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "x^3*exp(x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 3. 4th-order mixed real + complex roots (Euler-Bernoulli beam):
    //    y'''' - y = 0 (r = 1, -1, i, -i)
    //    IVP: y(0) = 2, y'(0) = 0, y''(0) = 0, y'''(0) = 0 -> 1/2*exp(x) + 1/2*exp(-x) + cos(x)
    {
        const std::vector<Expr> coeffs = {
            c.number(-1), c.zero(), c.zero(), c.zero(), c.one()};
        const OdeResult ivp = dsolve_n_linear_ivp(
            c, coeffs, c.zero(), x, c.zero(),
            {c.number(2), c.zero(), c.zero(), c.zero()});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "1/2*exp(x) + 1/2*exp(-x) + cos(x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 4. 4th-order repeated complex roots (biharmonic):
    //    (D^2 + 1)^2 y = y'''' + 2*y'' + y = 0
    //    IVP: y(0) = 0, y'(0) = 1, y''(0) = 0, y'''(0) = 1 -> 1/2*(x + 1)*sin(x) - 1/2*x*cos(x)
    //    Wait: let's check y = x*sin(x):
    //      y(0) = 0, y'(x) = sin(x) + x*cos(x) => y'(0) = 0
    //      y''(x) = 2*cos(x) - x*sin(x) => y''(0) = 2
    //      y'''(x) = -3*sin(x) - x*cos(x) => y'''(0) = 0
    {
        const std::vector<Expr> coeffs = {
            c.one(), c.zero(), c.number(2), c.zero(), c.one()};
        const OdeResult ivp = dsolve_n_linear_ivp(
            c, coeffs, c.zero(), x, c.zero(),
            {c.zero(), c.zero(), c.number(2), c.zero()});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "x*sin(x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 5. 4th-order pure integrator with polynomial forcing:
    //    y'''' = 24,  y(0) = 1, y'(0) = 2, y''(0) = 0, y'''(0) = 0 -> 1 + 2*x + x^4
    {
        const std::vector<Expr> coeffs = {
            c.zero(), c.zero(), c.zero(), c.zero(), c.one()};
        const OdeResult ivp = dsolve_n_linear_ivp(
            c, coeffs, c.number(24), x, c.zero(),
            {c.one(), c.number(2), c.zero(), c.zero()});
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "1 + 2*x + x^4")))
            << "got: " << c.to_string(ivp.y).c_str();
    }
}

TEST(DsolveTest, RiccatiClairautAndSecondOrderNonlinearOde)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    const Expr dy = c.symbol("dy");

    // 1. Riccati ODE with polynomial particular solution yp(x) = x:
    //    y' = 1 + x^2 - 2*x*y + y^2
    {
        const Expr rhs = P(c, "1 + x^2 - 2*x*y + y^2");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(
            sameExpr(c, c.diff(sol.y, x), c.subs(rhs, y, sol.y)));

        // Riccati IVP: y(0) = 1 -> y(x) = x + 1/(1 - x)
        const OdeResult ivp = dsolve1_ivp(c, rhs, x, y, c.zero(), c.one());
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "x + 1/(1 - x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 2. Riccati ODE with supplied particular solution via `dsolve1Riccati`:
    //    y' = -1/x^2 - y/x + y^2  (particular solution yp = 1/x)
    {
        const Expr rhs = P(c, "-1/x^2 - y/x + y^2");
        const OdeResult sol = dsolve1_riccati(c, rhs, x, y, P(c, "1/x"));
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(
            sameExpr(c, c.diff(sol.y, x), c.subs(rhs, y, sol.y)));
    }

    // 3. Euler-Cauchy Riccati ODE solved automatically via 2nd-order reduction:
    //    y' = y^2 - 2/x^2
    {
        const Expr rhs = P(c, "y^2 - 2/x^2");
        const OdeResult sol = dsolve1(c, rhs, x, y);
        ASSERT_TRUE(sol.is_proved()) << sol.reason.c_str();
        EXPECT_TRUE(
            sameExpr(c, c.diff(sol.y, x), c.subs(rhs, y, sol.y)));
    }

    // 4. Clairaut ODE: y = x * y' - (y')^2 -> general C1*x - C1^2, singular x^2/4
    {
        const Expr p = c.symbol("p");
        const ClairautResult cl = dsolve1_clairaut(c, P(c, "-p^2"), x, p);
        ASSERT_TRUE(cl.is_proved()) << cl.reason.c_str();
        EXPECT_TRUE(sameExpr(c, cl.general, P(c, "C1*x - C1^2")));
        ASSERT_FALSE(cl.singular.is_null());
        EXPECT_TRUE(sameExpr(c, cl.singular, P(c, "1/4*x^2")));
    }

    // 5. 2nd-order nonlinear ODE (missing y): y'' = -dy^2 and y'' = -2*x*dy^2
    //    IVP1: y'' = -dy^2, y(1) = 0, y'(1) = 1 -> y(x) = log(x)
    //    IVP2: y'' = -2*x*dy^2, y(0) = 0, y'(0) = 1 -> y(x) = atan(x)
    {
        const Expr rhs1 = P(c, "-dy^2");
        const OdeResult gen1 = dsolve2_nonlinear(c, rhs1, x, y, dy);
        ASSERT_TRUE(gen1.is_proved()) << gen1.reason.c_str();

        const OdeResult ivp1 =
            dsolve2_nonlinear_ivp(c, rhs1, x, y, dy, c.one(), c.zero(), c.one());
        ASSERT_TRUE(ivp1.is_proved()) << ivp1.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp1.y, P(c, "log(x)")))
            << "got: " << c.to_string(ivp1.y).c_str();

        const Expr rhs2 = P(c, "-2*x*dy^2");
        const OdeResult ivp2 =
            dsolve2_nonlinear_ivp(c, rhs2, x, y, dy, c.zero(), c.zero(), c.one());
        ASSERT_TRUE(ivp2.is_proved()) << ivp2.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp2.y, P(c, "atan(x)")))
            << "got: " << c.to_string(ivp2.y).c_str();
    }

    // 6. 2nd-order nonlinear autonomous ODE (missing x): y'' = 2 * y * y'
    //    IVP: y(0) = 0, y'(0) = 1 -> y(x) = tan(x)
    {
        const Expr rhs = P(c, "2*y*dy");
        const OdeResult ivp =
            dsolve2_nonlinear_ivp(c, rhs, x, y, dy, c.zero(), c.zero(), c.one());
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "tan(x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 7. 2nd-order nonlinear autonomous ODE: y * y'' = (y')^2  (i.e. y'' = dy^2 / y)
    //    IVP: y(0) = 1, y'(0) = 2 -> y(x) = exp(2*x)
    {
        const Expr rhs = P(c, "dy^2 / y");
        const OdeResult gen = dsolve2_nonlinear(c, rhs, x, y, dy);
        ASSERT_TRUE(gen.is_proved()) << gen.reason.c_str();

        const OdeResult ivp = dsolve2_nonlinear_ivp(
            c, rhs, x, y, dy, c.zero(), c.one(), c.number(2));
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "exp(2*x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 8. 2nd-order nonlinear autonomous ODE: y'' = 2*y^3
    //    IVP: y(0) = 1, y'(0) = 1 -> dp/dy = 2*y^3 / p => p^2 = y^4 => p = y^2 => y(x) = 1/(1 - x)
    {
        const Expr rhs = P(c, "2*y^3");
        const OdeResult ivp =
            dsolve2_nonlinear_ivp(c, rhs, x, y, dy, c.zero(), c.one(), c.one());
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "1/(1 - x)")))
            << "got: " << c.to_string(ivp.y).c_str();
    }
}

TEST(DsolveTest, SpecialFunctionSecondOrderOdes)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");

    // 1. Airy ODE: y'' - x*y = 0 and shifted/scaled y'' - 8*(x - 1)*y = 0
    {
        const OdeResult sol1 =
            dsolve2_linear(c, c.one(), c.zero(), c.neg(x), c.zero(), x);
        ASSERT_TRUE(sol1.is_proved()) << sol1.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol1.y, P(c, "C1*airyAi(x) + C2*airyBi(x)")))
            << "got: " << c.to_string(sol1.y).c_str();

        const OdeResult sol2 = dsolve2_special(
            c, c.one(), c.zero(), P(c, "-8*(x - 1)"), c.zero(), x);
        ASSERT_TRUE(sol2.is_proved()) << sol2.reason.c_str();
        EXPECT_TRUE(sameExpr(c, sol2.y,
                             P(c, "C1*airyAi(2*x - 2) + C2*airyBi(2*x - 2)")))
            << "got: " << c.to_string(sol2.y).c_str();

        // Airy Riccati ODE: y' = x - y^2 solved via 2nd-order Airy reduction
        const Expr ricRhs = P(c, "x - y^2");
        const OdeResult ricSol = dsolve1(c, ricRhs, x, y);
        ASSERT_TRUE(ricSol.is_proved()) << ricSol.reason.c_str();
        EXPECT_TRUE(checkOde1(c, ricSol.y, ricRhs, x, y));
    }

    // 2. Bessel and Modified Bessel ODEs (concrete and symbolic orders):
    //    x^2*y'' + x*y' + (4*x^2 - 9)*y = 0 -> C1*besselj(3, 2*x) + C2*bessely(3, 2*x)
    //    x^2*y'' + x*y' + (x^2 - nu^2)*y = 0 -> C1*besselj(nu, x) + C2*bessely(nu, x)
    //    x^2*y'' + x*y' - (9*x^2 + 4)*y = 0 -> C1*besseli(2, 3*x) + C2*besselk(2, 3*x)
    {
        const OdeResult bes1 = dsolve2_special(
            c, P(c, "x^2"), x, P(c, "4*x^2 - 9"), c.zero(), x);
        ASSERT_TRUE(bes1.is_proved()) << bes1.reason.c_str();
        EXPECT_TRUE(sameExpr(c, bes1.y,
                             P(c, "C1*besselj(3, 2*x) + C2*bessely(3, 2*x)")))
            << "got: " << c.to_string(bes1.y).c_str();

        const OdeResult besSym = dsolve2_special(
            c, P(c, "x^2"), x, P(c, "x^2 - nu^2"), c.zero(), x);
        ASSERT_TRUE(besSym.is_proved()) << besSym.reason.c_str();
        EXPECT_TRUE(checkOde2(c, besSym.y, P(c, "x^2"), x, P(c, "x^2 - nu^2"),
                              c.zero(), x));

        const OdeResult modBes = dsolve2_special(
            c, P(c, "x^2"), x, P(c, "-(9*x^2 + 4)"), c.zero(), x);
        ASSERT_TRUE(modBes.is_proved()) << modBes.reason.c_str();
        EXPECT_TRUE(sameExpr(c, modBes.y,
                             P(c, "C1*besseli(2, 3*x) + C2*besselk(2, 3*x)")))
            << "got: " << c.to_string(modBes.y).c_str();

        // Spherical Bessel ODE (n = 1): x^2*y'' + 2*x*y' + (x^2 - 2)*y = 0
        const OdeResult sphBes = dsolve2_special(
            c, P(c, "x^2"), P(c, "2*x"), P(c, "x^2 - 2"), c.zero(), x);
        ASSERT_TRUE(sphBes.is_proved()) << sphBes.reason.c_str();
        EXPECT_TRUE(checkOde2(c, sphBes.y, P(c, "x^2"), P(c, "2*x"),
                              P(c, "x^2 - 2"), c.zero(), x));
    }

    // 3. Legendre's ODE: (1 - x^2)*y'' - 2*x*y' + 6*y = 0 (n = 2) and symbolic n*(n + 1)
    {
        const OdeResult legGen = dsolve2_special(
            c, P(c, "1 - x^2"), P(c, "-2*x"), c.number(6), c.zero(), x);
        ASSERT_TRUE(legGen.is_proved()) << legGen.reason.c_str();
        EXPECT_TRUE(checkOde2(c, legGen.y, P(c, "1 - x^2"), P(c, "-2*x"),
                              c.number(6), c.zero(), x));

        const OdeResult legIVP = dsolve2_special_ivp(
            c, P(c, "1 - x^2"), P(c, "-2*x"), c.number(6), c.zero(), x,
            c.zero(), P(c, "-1/2"), c.zero());
        ASSERT_TRUE(legIVP.is_proved()) << legIVP.reason.c_str();
        EXPECT_TRUE(sameExpr(c, legIVP.y, P(c, "3/2*x^2 - 1/2")))
            << "got: " << c.to_string(legIVP.y).c_str();

        const OdeResult legSym = dsolve2_special(
            c, P(c, "1 - x^2"), P(c, "-2*x"), P(c, "n*(n + 1)"), c.zero(), x);
        ASSERT_TRUE(legSym.is_proved()) << legSym.reason.c_str();
        EXPECT_TRUE(sameExpr(c, legSym.y, P(c, "C1*legendreP(n, x)")))
            << "got: " << c.to_string(legSym.y).c_str();
    }

    // 4. Chebyshev 1st & 2nd kind ODEs:
    //    (1 - x^2)*y'' - x*y' + 9*y = 0 (n = 3) and symbolic n^2
    //    (1 - x^2)*y'' - 3*x*y' + 8*y = 0 (n = 2)
    {
        const OdeResult chebIVP = dsolve2_special_ivp(
            c, P(c, "1 - x^2"), P(c, "-x"), c.number(9), c.zero(), x,
            c.zero(), c.zero(), c.number(-3));
        ASSERT_TRUE(chebIVP.is_proved()) << chebIVP.reason.c_str();
        EXPECT_TRUE(sameExpr(c, chebIVP.y, P(c, "4*x^3 - 3*x")))
            << "got: " << c.to_string(chebIVP.y).c_str();

        const OdeResult chebSym = dsolve2_special(
            c, P(c, "1 - x^2"), P(c, "-x"), P(c, "n^2"), c.zero(), x);
        ASSERT_TRUE(chebSym.is_proved()) << chebSym.reason.c_str();
        EXPECT_TRUE(checkOde2(c, chebSym.y, P(c, "1 - x^2"), P(c, "-x"),
                              P(c, "n^2"), c.zero(), x));

        const OdeResult cheb2 = dsolve2_special(
            c, P(c, "1 - x^2"), P(c, "-3*x"), c.number(8), c.zero(), x);
        ASSERT_TRUE(cheb2.is_proved()) << cheb2.reason.c_str();
        EXPECT_TRUE(checkOde2(c, cheb2.y, P(c, "1 - x^2"), P(c, "-3*x"),
                              c.number(8), c.zero(), x));
    }

    // 5. Hermite's ODE: y'' - 2*x*y' + 6*y = 0 (n = 3) and symbolic 2*n
    {
        const OdeResult hermIVP = dsolve2_special_ivp(
            c, c.one(), P(c, "-2*x"), c.number(6), c.zero(), x, c.zero(),
            c.zero(), c.number(-12));
        ASSERT_TRUE(hermIVP.is_proved()) << hermIVP.reason.c_str();
        EXPECT_TRUE(sameExpr(c, hermIVP.y, P(c, "8*x^3 - 12*x")))
            << "got: " << c.to_string(hermIVP.y).c_str();

        const OdeResult hermSym = dsolve2_special(
            c, c.one(), P(c, "-2*x"), P(c, "2*n"), c.zero(), x);
        ASSERT_TRUE(hermSym.is_proved()) << hermSym.reason.c_str();
        EXPECT_TRUE(sameExpr(c, hermSym.y, P(c, "C1*hermiteH(n, x)")))
            << "got: " << c.to_string(hermSym.y).c_str();
    }

    // 6. Laguerre's ODE: x*y'' + (1 - x)*y' + 2*y = 0 (n = 2) and symbolic n
    {
        const OdeResult lagGen = dsolve2_special(
            c, x, P(c, "1 - x"), c.number(2), c.zero(), x);
        ASSERT_TRUE(lagGen.is_proved()) << lagGen.reason.c_str();
        EXPECT_TRUE(checkOde2(c, lagGen.y, x, P(c, "1 - x"), c.number(2),
                              c.zero(), x));

        const OdeResult lagSym = dsolve2_special(
            c, x, P(c, "1 - x"), P(c, "n"), c.zero(), x);
        ASSERT_TRUE(lagSym.is_proved()) << lagSym.reason.c_str();
        EXPECT_TRUE(sameExpr(c, lagSym.y, P(c, "C1*laguerreL(n, x)")))
            << "got: " << c.to_string(lagSym.y).c_str();
    }
}

TEST(DsolveTest, PowerSeriesAndFrobeniusOdeSolver)
{
    Ctx c;
    const Expr x = c.symbol("x");

    // 1. Airy ODE Taylor series around x0 = 0 up to order 6:
    //    y'' - x*y = 0 -> C1*(1 + x^3/6 + x^6/180) + C2*(x + x^4/12)
    {
        const OdeResult gen = dsolve_series(
            c, c.one(), c.zero(), c.neg(x), c.zero(), x, c.zero(), 6);
        ASSERT_TRUE(gen.is_proved()) << gen.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, gen.y,
            P(c, "C1*(1 + 1/6*x^3 + 1/180*x^6) + C2*(x + 1/12*x^4)")))
            << "got: " << c.to_string(gen.y).c_str();

        const OdeResult ivp = dsolve_series_ivp(
            c, c.one(), c.zero(), c.neg(x), c.zero(), x, c.zero(), c.one(),
            c.zero(), 6);
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivp.y, P(c, "1 + 1/6*x^3 + 1/180*x^6")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 2. Forced variable-coefficient IVP around ordinary point x0 = 0:
    //    y'' + x*y' + y = 2*x, y(0) = 1, y'(0) = 0
    //    Exact solution is y(x) = x + (1 - x)*exp(-x^2/2) = 1 + x - 1/2*x^2 - 1/6*x^3 + 1/8*x^4 + ...
    //    Wait: let's check c0 = 1, c1 = 0:
    //      n=0: 2*c2 = -q0*c0 = -1 => c2 = -1/2
    //      n=1: 6*c3 = r1 - (p1*c1 + q0*c1) = 2 => c3 = 1/3
    //      n=2: 12*c4 = -(2*p1*c2 + q0*c2) = 3/2 => c4 = 1/8
    {
        const OdeResult ivp = dsolve_series_ivp(
            c, c.one(), x, c.one(), P(c, "2*x"), x, c.zero(), c.one(),
            c.zero(), 5);
        ASSERT_TRUE(ivp.is_proved()) << ivp.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, ivp.y, P(c, "1 - 1/2*x^2 + 1/3*x^3 + 1/8*x^4 - 1/15*x^5")))
            << "got: " << c.to_string(ivp.y).c_str();
    }

    // 3. Frobenius series at regular singular point x0 = 0:
    //    Bessel ODE of order nu = 1/3: x^2*y'' + x*y' + (x^2 - 1/9)*y = 0
    //    Indicial roots r1 = 1/3, r2 = -1/3:
    //      y1(x) = x^(1/3) * (1 - 3/16*x^2 + 9/896*x^4)
    //      y2(x) = x^(-1/3) * (1 - 3/8*x^2 + 9/320*x^4)
    {
        const OdeResult frob = dsolve_series(
            c, P(c, "x^2"), x, P(c, "x^2 - 1/9"), c.zero(), x, c.zero(), 4);
        ASSERT_TRUE(frob.is_proved()) << frob.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, frob.y,
            P(c, "C1*x^(1/3)*(1 - 3/16*x^2 + 9/896*x^4) + "
                 "C2*x^(-1/3)*(1 - 3/8*x^2 + 9/320*x^4)")))
            << "got: " << c.to_string(frob.y).c_str();
    }

    // 4. Kummer's confluent hypergeometric ODE:
    //    x*y'' + (1/2 - x)*y' - 2*y = 0
    {
        const OdeResult kum = dsolve2_special(
            c, x, P(c, "1/2 - x"), P(c, "-2"), c.zero(), x);
        ASSERT_TRUE(kum.is_proved()) << kum.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, kum.y,
            P(c, "C1*hypergeom1F1(2, 1/2, x) + C2*x^(1/2)*hypergeom1F1(5/2, 3/2, x)")))
            << "got: " << c.to_string(kum.y).c_str();
    }

    // 5. Gauss's hypergeometric ODE:
    //    x*(1 - x)*y'' + (1/2 - 4*x)*y' - 2*y = 0  (a = 1, b = 2, c = 1/2)
    {
        const OdeResult gauss = dsolve2_special(
            c, P(c, "x*(1 - x)"), P(c, "1/2 - 4*x"), P(c, "-2"), c.zero(), x);
        ASSERT_TRUE(gauss.is_proved()) << gauss.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, gauss.y,
            P(c, "C1*hypergeom2F1(1, 2, 1/2, x) + "
                 "C2*x^(1/2)*hypergeom2F1(3/2, 5/2, 3/2, x)")))
            << "got: " << c.to_string(gauss.y).c_str();
    }
}

TEST(DsolveTest, PartialDifferentialEquationsPdsolve)
{
    Ctx c;
    const Expr x = c.symbol("x");
    const Expr y = c.symbol("y");
    const Expr t = c.symbol("t");
    const Expr u = c.symbol("u");
    const Expr s = c.symbol("s");

    // 1. 1st-order PDE general solutions via method of characteristics:
    //    2*u_x + 3*u_y = 0 -> u = F(3*x - 2*y)
    {
        const PdeResult r1 = pdsolve1_quasilinear(
            c, c.number(2), c.number(3), c.zero(), x, y, u);
        ASSERT_TRUE(r1.is_proved()) << r1.reason.c_str();
        EXPECT_TRUE(sameExpr(c, r1.u, P(c, "F(3*x - 2*y)")))
            << "got: " << c.to_string(r1.u).c_str();

        // u_x + 2*u_y = -3*u -> u = F(2*x - y)*exp(-3*x)
        const PdeResult r2 = pdsolve1_quasilinear(
            c, c.one(), c.number(2), P(c, "-3*u"), x, y, u);
        ASSERT_TRUE(r2.is_proved()) << r2.reason.c_str();
        EXPECT_TRUE(sameExpr(c, r2.u, P(c, "F(2*x - y)*exp(-3*x)")))
            << "got: " << c.to_string(r2.u).c_str();

        // Euler homogeneous PDE: x*u_x + y*u_y = 2*u -> u = x^2*F(y/x)
        const PdeResult r3 = pdsolve1_quasilinear(
            c, x, y, P(c, "2*u"), x, y, u);
        ASSERT_TRUE(r3.is_proved()) << r3.reason.c_str();
        const Expr res3 = c.simplify(c.add(
            {c.mul({x, c.diff(r3.u, x)}),
             c.mul({y, c.diff(r3.u, y)}),
             c.neg(c.mul({c.number(2), r3.u}))}));
        EXPECT_TRUE(c.is_zero(res3));
    }

    // 2. 1st-order PDE Cauchy initial value problems:
    {
        // Linear advection: c*u_x + u_t = 0, u(s, 0) = sin(s) -> u(x, t) = sin(x - c*t)
        const Expr cSpd = c.symbol("c");
        const PdeResult adv = pdsolve1_cauchy(
            c, cSpd, c.one(), c.zero(), x, t, u, s, s, c.zero(),
            P(c, "sin(s)"));
        ASSERT_TRUE(adv.is_proved()) << adv.reason.c_str();
        EXPECT_TRUE(sameExpr(c, adv.u, P(c, "sin(x - c*t)")))
            << "got: " << c.to_string(adv.u).c_str();

        // Variable-coefficient PDE: x*u_x + y*u_y = 2*u with u(s, 1) = s^2 + 1 -> x^2 + y^2
        const PdeResult varPde = pdsolve1_cauchy(
            c, x, y, P(c, "2*u"), x, y, u, s, s, c.one(), P(c, "s^2 + 1"));
        ASSERT_TRUE(varPde.is_proved()) << varPde.reason.c_str();
        EXPECT_TRUE(sameExpr(c, varPde.u, P(c, "x^2 + y^2")))
            << "got: " << c.to_string(varPde.u).c_str();

        // Quasilinear inviscid Burgers' equation:
        //   u*u_x + u_t = 0,  u(s, 0) = 2*s + 1  ->  u(x, t) = (2*x + 1)/(2*t + 1)
        const PdeResult burgers = pdsolve1_cauchy(
            c, u, c.one(), c.zero(), x, t, u, s, s, c.zero(),
            P(c, "2*s + 1"));
        ASSERT_TRUE(burgers.is_proved()) << burgers.reason.c_str();
        EXPECT_TRUE(sameExpr(c, burgers.u, P(c, "(2*x + 1)/(2*t + 1)")))
            << "got: " << c.to_string(burgers.u).c_str();
    }

    // 3. 1D wave equation via d'Alembert's formula and Duhamel's principle:
    {
        const Expr cSpd = c.symbol("c");
        const PdeResult genWave = pdsolve_wave_dalembert(c, cSpd, x, t);
        ASSERT_TRUE(genWave.is_proved()) << genWave.reason.c_str();
        EXPECT_TRUE(sameExpr(c, genWave.u, P(c, "F1(x - c*t) + F2(x + c*t)")));

        // u_tt - 4*u_xx = 0, u(x, 0) = cos(x), u_t(x, 0) = sin(x)
        //   -> 3/4*cos(x - 2*t) + 1/4*cos(x + 2*t)
        const PdeResult ivpWave = pdsolve_wave_dalembert(
            c, c.number(2), x, t, P(c, "cos(x)"), P(c, "sin(x)"));
        ASSERT_TRUE(ivpWave.is_proved()) << ivpWave.reason.c_str();
        EXPECT_TRUE(sameExpr(c, ivpWave.u,
                             P(c, "3/4*cos(x - 2*t) + 1/4*cos(x + 2*t)")))
            << "got: " << c.to_string(ivpWave.u).c_str();

        // Forced wave equation: u_tt - c^2*u_xx = 6*x*t, u(x, 0) = x^2, u_t(x, 0) = 0
        //   -> x^2 + c^2*t^2 + x*t^3
        const PdeResult forcedWave = pdsolve_wave_dalembert(
            c, cSpd, x, t, P(c, "x^2"), c.zero(), P(c, "6*x*t"));
        ASSERT_TRUE(forcedWave.is_proved()) << forcedWave.reason.c_str();
        EXPECT_TRUE(sameExpr(c, forcedWave.u, P(c, "x^2 + c^2*t^2 + x*t^3")))
            << "got: " << c.to_string(forcedWave.u).c_str();
    }

    // 4. 1D heat & wave equations on [0, L] via Fourier separation of variables,
    //    plus 2D Laplace equation on [0, pi] x [0, 1]:
    {
        const Expr alpha = c.symbol("alpha");
        const Expr piSym = c.symbol("pi");

        // Heat Dirichlet on [0, pi]: u_t = alpha*u_xx, u(x, 0) = 3*sin(x) - 5*sin(2*x)
        const PdeResult heatDir = pdsolve_heat_1d(
            c, alpha, piSym, P(c, "3*sin(x) - 5*sin(2*x)"), x, t,
            PdeBoundaryKind::Dirichlet, 3);
        ASSERT_TRUE(heatDir.is_proved()) << heatDir.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, heatDir.u,
            P(c, "3*exp(-alpha*t)*sin(x) - 5*exp(-4*alpha*t)*sin(2*x)")))
            << "got: " << c.to_string(heatDir.u).c_str();

        // Heat Neumann on [0, pi]: u_t = alpha*u_xx, u(x, 0) = 4 + 2*cos(3*x)
        const PdeResult heatNeu = pdsolve_heat_1d(
            c, alpha, piSym, P(c, "4 + 2*cos(3*x)"), x, t,
            PdeBoundaryKind::Neumann, 3);
        ASSERT_TRUE(heatNeu.is_proved()) << heatNeu.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, heatNeu.u, P(c, "4 + 2*exp(-9*alpha*t)*cos(3*x)")))
            << "got: " << c.to_string(heatNeu.u).c_str();

        // Wave Dirichlet on [0, pi]: u_tt = 9*u_xx, u(x, 0) = sin(x), u_t(x, 0) = 6*sin(2*x)
        const PdeResult waveDir = pdsolve_wave_1d(
            c, c.number(3), piSym, P(c, "sin(x)"), P(c, "6*sin(2*x)"), x, t,
            PdeBoundaryKind::Dirichlet, 3);
        ASSERT_TRUE(waveDir.is_proved()) << waveDir.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, waveDir.u, P(c, "cos(3*t)*sin(x) + sin(6*t)*sin(2*x)")))
            << "got: " << c.to_string(waveDir.u).c_str();

        // 2D Laplace on [0, pi] x [0, 1]: u_xx + u_yy = 0, u(x, 1) = 2*sin(x)
        const PdeResult lap2d = pdsolve_laplace_2d_rect(
            c, piSym, c.one(), P(c, "2*sin(x)"), x, y, 2);
        ASSERT_TRUE(lap2d.is_proved()) << lap2d.reason.c_str();
        EXPECT_TRUE(sameExpr(
            c, lap2d.u, P(c, "2*sinh(y)/sinh(1)*sin(x)")))
            << "got: " << c.to_string(lap2d.u).c_str();
    }
}

} // namespace
} // namespace keel::cas
