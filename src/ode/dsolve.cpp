#include "keel/core.h"
#include "keel/algo.h"
#include "keel/cas/ode/dsolve.h"

#include "keel/cas/core/series.h"
#include "keel/cas/core/simplify.h"
#include "keel/cas/core/symsolve.h"
#include "keel/cas/integrate/ratint.h"
#include "keel/cas/linalg/symmatrix.h"
#include "keel/cas/poly/zassenhaus.h"

#include "keel/array.h"
#include "keel/format.h"
#include "keel/string.h"

#include "cas_internal.h"

namespace keel::cas {

namespace {

bool checkOdeBudget(const Ctx &c, Budget *budget)
{
    if (!budget)
        return true;
    return budget->step() && budget->record_arena_bytes(c.node_count() * 32);
}

bool mentionsSym(const Ctx &c, Expr e, Expr sym)
{
    if (e.is_null())
        return false;
    if (e == sym)
        return true;
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        if (mentionsSym(c, c.child(e, i), sym))
            return true;
    return false;
}

bool isZeroSimp(Ctx &c, Expr e)
{
    if (e.is_null())
        return false;
    if (c.is_zero(e))
        return true;
    const Expr fastExp = c.expand(c.expand(e));
    if (!fastExp.is_null() && c.is_zero(fastExp))
        return true;
    const Expr s = c.simplify(e);
    if (s.is_null())
        return false;
    if (c.is_zero(s))
        return true;
    const Expr expS = c.simplify(c.expand(c.expand(s)));
    if (!expS.is_null() && c.is_zero(expS))
        return true;
    const Expr r = simplify_rational_expr(c, s);
    if (!r.is_null()) {
        if (c.is_zero(r))
            return true;
        const Expr expR = c.simplify(c.expand(c.expand(r)));
        if (!expR.is_null() && c.is_zero(expR))
            return true;
    }
    return false;
}

// Normalize a logarithm argument so log(-x) and log(x) match on positive/negative branches
// during symbolic integration, and simplify exp(a + c*log(u)) -> exp(a) * u^c.
Expr expOfIntegral(Ctx &c, Expr intA)
{
    const Expr expd = c.expand(intA);
    keel::Array<Expr> factors;
    keel::Array<Expr> remAdd;
    auto processTerm = [&](Expr t) {
        if (c.kind(t) == NodeKind::Func && c.func_name(t) == "log") {
            factors.push_back(c.child(t, 0));
        } else if (c.kind(t) == NodeKind::Mul && c.child_count(t) == 2 &&
                   c.kind(c.child(t, 0)) == NodeKind::Number &&
                   c.kind(c.child(t, 1)) == NodeKind::Func &&
                   c.func_name(c.child(t, 1)) == "log") {
            factors.push_back(
                c.pow(c.child(c.child(t, 1), 0), c.child(t, 0)));
        } else {
            remAdd.push_back(t);
        }
    };

    if (c.kind(expd) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(expd); ++i)
            processTerm(c.child(expd, i));
    } else {
        processTerm(expd);
    }
    if (!remAdd.empty())
        factors.push_back(c.func("exp", c.add(remAdd)));
    return c.simplify(factors.empty() ? c.one() : c.mul(factors));
}

void splitRationalNumDen(Ctx &c, Expr e, Expr &numOut, Expr &denOut);

bool verifyOde1(Ctx &c, Expr ySol, Expr rhs, Expr x, Expr y)
{
    if (ySol.is_null())
        return false;
    const Expr dy = c.diff(ySol, x);
    if (dy.is_null())
        return false;
    const Expr subRhs = c.subs(rhs, y, ySol);
    if (subRhs.is_null())
        return false;
    if (isZeroSimp(c, c.add({dy, c.neg(subRhs)})))
        return true;

    Expr num, den;
    splitRationalNumDen(c, rhs, num, den);
    if (!num.is_null() && !den.is_null()) {
        const Expr subDen = c.expand(c.subs(den, y, ySol));
        if (!isZeroSimp(c, subDen)) {
            const Expr subNum = c.expand(c.subs(num, y, ySol));
            const Expr cross =
                c.expand(c.expand(c.add({c.mul({subDen, dy}), c.neg(subNum)})));
            if (isZeroSimp(c, cross))
                return true;
        }
    }
    return false;
}

bool verifyOde2(Ctx &c, Expr ySol, Expr a, Expr b, Expr d, Expr f, Expr x)
{
    if (ySol.is_null())
        return false;
    const Expr dy = c.diff(ySol, x);
    if (dy.is_null())
        return false;
    const Expr d2y = c.diff(dy, x);
    if (d2y.is_null())
        return false;
    const Expr lhs =
        c.add({c.mul({a, d2y}), c.mul({b, dy}), c.mul({d, ySol})});
    return isZeroSimp(c, c.add({lhs, c.neg(f)}));
}

// Split an expression into a linear combination of `x`-dependent basis atoms:
// each additive child is split into `(constFactor, xAtom)` where `constFactor`
// is independent of `x`.
void splitIntoBasisTerms(Ctx &c, Expr e, Expr x,
                         keel::Array<keel::Pair<Expr, Expr>> &out)
{
    const Expr expd = c.expand(e);
    auto processTerm = [&](Expr t) {
        if (c.is_zero(t))
            return;
        if (!mentionsSym(c, t, x)) {
            out.emplace_back(t, c.one());
            return;
        }
        if (c.kind(t) == NodeKind::Mul) {
            keel::Array<Expr> constPart;
            keel::Array<Expr> xPart;
            for (keel::usize i = 0; i < c.child_count(t); ++i) {
                const Expr f = c.child(t, i);
                if (mentionsSym(c, f, x))
                    xPart.push_back(f);
                else
                    constPart.push_back(f);
            }
            const Expr coef =
                constPart.empty() ? c.one() : c.simplify(c.mul(constPart));
            const Expr atom =
                xPart.empty() ? c.one() : c.simplify(c.mul(xPart));
            out.emplace_back(coef, atom);
            return;
        }
        out.emplace_back(c.one(), c.simplify(t));
    };

    if (c.kind(expd) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(expd); ++i)
            processTerm(c.child(expd, i));
    } else {
        processTerm(expd);
    }
}

void addUniqueAtom(Ctx &c, keel::Array<Expr> &atoms, Expr atom)
{
    if (atom.is_null() || c.is_zero(atom))
        return;
    for (const Expr &existing : atoms) {
        if (existing == atom)
            return;
    }
    atoms.push_back(atom);
}

// Differential-closure Method of Undetermined Coefficients for
// L[y] = a*y'' + b*y' + d*y = f(x) (also supports 1st-order when a == 0).
bool tryUndeterminedCoeffs(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                           Budget *budget, Expr &ypOut)
{
    // Build the differential-closure basis from f(x), x*f(x), and x^2*f(x).
    keel::Array<Expr> rawAtoms;
    const Expr seeds[3] = {
        f,
        c.mul({x, f}),
        c.mul({c.pow(x, c.number(keel::i64{2})), f}),
    };

    for (const Expr &seed : seeds) {
        Expr cur = seed;
        for (keel::i32 drv = 0; drv < 4; ++drv) {
            if (drv > 0)
                cur = c.diff(cur, x);
            keel::Array<keel::Pair<Expr, Expr>> terms;
            splitIntoBasisTerms(c, cur, x, terms);
            for (const auto &kv : terms)
                addUniqueAtom(c, rawAtoms, kv.second);
            if (rawAtoms.size() > 16)
                return false; // not a D-finite poly-exp-trig forcing term
        }
    }

    auto applyL = [&](Expr phi) -> Expr {
        const Expr d1 = c.diff(phi, x);
        const Expr d2 = c.is_zero(a) ? c.zero() : c.diff(d1, x);
        return c.simplify(
            c.add({c.mul({a, d2}), c.mul({b, d1}), c.mul({d, phi})}));
    };

    // Keep only non-kernel basis functions phi_j where L[phi_j] != 0.
    keel::Array<Expr> phiBasis;
    keel::Array<Expr> psiImages;
    keel::Array<Expr> rowAtoms;

    keel::Array<keel::Pair<Expr, Expr>> fTerms;
    splitIntoBasisTerms(c, f, x, fTerms);
    for (const auto &kv : fTerms)
        addUniqueAtom(c, rowAtoms, kv.second);

    for (const Expr &phi : rawAtoms) {
        const Expr psi = applyL(phi);
        if (psi.is_null() || isZeroSimp(c, psi))
            continue;
        phiBasis.push_back(phi);
        psiImages.push_back(psi);
        keel::Array<keel::Pair<Expr, Expr>> psiTerms;
        splitIntoBasisTerms(c, psi, x, psiTerms);
        for (const auto &kv : psiTerms)
            addUniqueAtom(c, rowAtoms, kv.second);
    }

    if (phiBasis.empty() || rowAtoms.empty())
        return false;

    auto findAtomRow = [&](Expr atom) -> keel::usize {
        for (keel::usize r = 0; r < rowAtoms.size(); ++r)
            if (rowAtoms[r] == atom)
                return r;
        return rowAtoms.size();
    };

    keel::Array<Expr> activePhi;
    keel::Array<Expr> activePsi;
    for (keel::usize col = 0; col < phiBasis.size(); ++col) {
        activePhi.push_back(phiBasis[col]);
        activePsi.push_back(psiImages[col]);

        const keel::usize mRows = rowAtoms.size();
        const keel::usize nCols = activePhi.size();
        if (mRows < nCols)
            continue;

        SymMatrix M = SymMatrix::zeros(c, mRows, nCols);
        for (keel::usize j = 0; j < nCols; ++j) {
            keel::Array<keel::Pair<Expr, Expr>> terms;
            splitIntoBasisTerms(c, activePsi[j], x, terms);
            for (const auto &kv : terms) {
                const keel::usize r = findAtomRow(kv.second);
                if (r < mRows)
                    M.at(r, j) = c.simplify(c.add({M.at(r, j), kv.first}));
            }
        }

        SymMatrix rhsVec = SymMatrix::zeros(c, mRows, 1);
        for (const auto &kv : fTerms) {
            const keel::usize r = findAtomRow(kv.second);
            if (r < mRows)
                rhsVec.at(r, 0) = c.simplify(c.add({rhsVec.at(r, 0), kv.first}));
        }

        const SymMatrix sol = detail::mat_or_empty(linsolve(c, M, rhsVec, budget));
        if (!sol.empty()) {
            keel::Array<Expr> ypTerms;
            for (keel::usize j = 0; j < nCols; ++j) {
                if (!c.is_zero(sol.at(j, 0)))
                    ypTerms.push_back(c.mul({sol.at(j, 0), activePhi[j]}));
            }
            ypOut = ypTerms.empty() ? c.zero() : c.simplify(c.add(ypTerms));
            if (isZeroSimp(c, c.add({applyL(ypOut), c.neg(f)})))
                return true;
        }
    }

    return false;
}

// Try solving a linear 1st-order ODE: y' = A(x) * y + B(x).
bool tryLinearOde1(Ctx &c, Expr rhs, Expr x, Expr y, Expr C1, Budget *budget,
                   Expr &yOut)
{
    const Expr A = c.simplify(c.diff(rhs, y));
    if (A.is_null() || mentionsSym(c, A, y))
        return false;
    const Expr B = c.simplify(c.add({rhs, c.neg(c.mul({A, y}))}));
    if (B.is_null() || mentionsSym(c, B, y))
        return false;

    // Integrate A(x) dx
    const RationalIntegral intA = integrate(c, A, x, budget);
    if (!intA.is_proved())
        return false;

    const Expr expPos = expOfIntegral(c, intA.antideriv);
    if (isZeroSimp(c, B)) {
        yOut = c.simplify(c.mul({C1, expPos}));
        return true;
    }

    const Expr expNeg = expOfIntegral(c, c.neg(intA.antideriv));
    const Expr integrand = c.simplify(c.mul({B, expNeg}));
    const RationalIntegral intB = integrate(c, integrand, x, budget);
    if (intB.is_proved()) {
        yOut = c.simplify(c.mul({expPos, c.add({intB.antideriv, C1})}));
        return true;
    }

    // Constant-coefficient 1st-order linear ODE y' - A*y = B(x) with
    // polynomial/exponential/trig forcing B(x) via undetermined coefficients.
    if (!mentionsSym(c, A, x)) {
        Expr yp;
        if (tryUndeterminedCoeffs(c, c.zero(), c.one(), c.neg(A), B, x, budget,
                                  yp)) {
            yOut = c.simplify(c.add({c.mul({C1, expPos}), yp}));
            return true;
        }
    }

    return false;
}

// Try solving a separable 1st-order ODE: y' = g(x) * h(y).
bool trySeparableOde1(Ctx &c, Expr rhs, Expr x, Expr y, Expr C1,
                      Budget *budget, Expr &yOut)
{
    const Expr factoredRhs = c.simplify(rhs);
    keel::Array<Expr> xFactors;
    keel::Array<Expr> yFactors;

    auto classifyFactor = [&](Expr f) -> bool {
        const bool hasX = mentionsSym(c, f, x);
        const bool hasY = mentionsSym(c, f, y);
        if (hasX && hasY)
            return false;
        if (hasY)
            yFactors.push_back(f);
        else
            xFactors.push_back(f);
        return true;
    };

    if (c.kind(factoredRhs) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(factoredRhs); ++i)
            if (!classifyFactor(c.child(factoredRhs, i)))
                return false;
    } else {
        if (!classifyFactor(factoredRhs))
            return false;
    }

    if (yFactors.empty())
        return false; // handled by quadrature

    const Expr gX = xFactors.empty() ? c.one() : c.mul(xFactors);
    const Expr hY = c.mul(yFactors);
    if (isZeroSimp(c, hY))
        return false;

    const Expr invHY = c.simplify(c.pow(hY, c.number(keel::i64{-1})));
    const RationalIntegral intG = integrate(c, gX, x, budget);
    if (!intG.is_proved())
        return false;
    const RationalIntegral intH = integrate(c, invHY, y, budget);
    if (!intH.is_proved())
        return false;

    // Solve H(y) - (G(x) + C1) = 0 for y.
    const Expr implicitEq =
        c.add({intH.antideriv, c.neg(intG.antideriv), c.neg(C1)});
    const keel::Array<Expr> sols = solve_symbolic(c, implicitEq, y, budget);
    Expr bestCand;
    for (const Expr &cand : sols) {
        if (verifyOde1(c, cand, rhs, x, y)) {
            if (bestCand.is_null() || c.expr_cost(cand) < c.expr_cost(bestCand))
                bestCand = cand;
        }
    }
    if (!bestCand.is_null()) {
        yOut = bestCand;
        return true;
    }
    return false;
}

// Try solving a Bernoulli 1st-order ODE: y' = A(x)*y + B(x)*y^n (n != 0, 1).
bool tryBernoulliOde1(Ctx &c, Expr rhs, Expr x, Expr y, Expr C1,
                      Budget *budget, Expr &yOut)
{
    const Expr expd = c.expand(rhs);
    if (c.kind(expd) != NodeKind::Add)
        return false;

    keel::Array<Expr> linearTerms;
    keel::Array<Expr> powerCoeffs;
    Rational nExp(0);
    bool hasPower = false;

    for (keel::usize i = 0; i < c.child_count(expd); ++i) {
        const Expr term = c.child(expd, i);
        // Extract power of y in `term`
        Rational pY(0);
        keel::Array<Expr> xRest;
        bool validTerm = true;
        auto inspectFactor = [&](Expr f) {
            if (!mentionsSym(c, f, y)) {
                xRest.push_back(f);
            } else if (f == y) {
                pY += Rational(keel::i64{1});
            } else if (c.kind(f) == NodeKind::Pow && c.child(f, 0) == y &&
                       c.kind(c.child(f, 1)) == NodeKind::Number) {
                pY += c.number_value(c.child(f, 1));
            } else {
                validTerm = false;
            }
        };

        if (c.kind(term) == NodeKind::Mul) {
            for (keel::usize j = 0; j < c.child_count(term); ++j)
                inspectFactor(c.child(term, j));
        } else {
            inspectFactor(term);
        }
        if (!validTerm)
            return false;

        const Expr cof = xRest.empty() ? c.one() : c.mul(xRest);
        if (pY == Rational(keel::i64{1})) {
            linearTerms.push_back(cof);
        } else if (!pY.is_zero()) {
            if (!hasPower) {
                nExp = pY;
                hasPower = true;
            } else if (!(nExp == pY)) {
                return false;
            }
            powerCoeffs.push_back(cof);
        } else {
            return false;
        }
    }

    if (!hasPower || powerCoeffs.empty())
        return false;
    const Rational oneMinusN = Rational(keel::i64{1}) - nExp;
    if (oneMinusN.is_zero())
        return false;

    const Expr A = linearTerms.empty() ? c.zero() : c.simplify(c.add(linearTerms));
    const Expr B = c.simplify(c.add(powerCoeffs));

    // Substitute u = y^(1 - n): u' = (1 - n)*A(x)*u + (1 - n)*B(x)
    const Expr uSym = c.symbol("_ode_u");
    const Expr scale = c.number(oneMinusN);
    const Expr uRhs =
        c.add({c.mul({scale, A, uSym}), c.mul({scale, B})});
    Expr uSol;
    if (!tryLinearOde1(c, uRhs, x, uSym, C1, budget, uSol))
        return false;

    const Rational invOneMinusN = Rational(keel::i64{1}) / oneMinusN;
    yOut = c.simplify(c.pow(uSol, c.number(invOneMinusN)));
    return true;
}

// Try solving a homogeneous 1st-order ODE: y' = F(y / x) via y = u * x.
bool tryHomogeneousOde1(Ctx &c, Expr rhs, Expr x, Expr y, Expr C1,
                        Budget *budget, Expr &yOut)
{
    const Expr uSym = c.symbol("_ode_hom_u");
    Expr Fu = c.simplify(c.subs(rhs, y, c.mul({uSym, x})));
    if (Fu.is_null())
        return false;
    if (mentionsSym(c, Fu, x)) {
        const Expr ratFu = simplify_rational_expr(c, Fu);
        if (!ratFu.is_null())
            Fu = ratFu;
    }
    if (mentionsSym(c, Fu, x))
        return false;

    Expr diffU = c.simplify(c.add({Fu, c.neg(uSym)}));
    if (const Expr ratDiff = simplify_rational_expr(c, diffU); !ratDiff.is_null())
        diffU = ratDiff;
    if (isZeroSimp(c, diffU)) {
        yOut = c.simplify(c.mul({C1, x}));
        return verifyOde1(c, yOut, rhs, x, y);
    }

    // u' = (F(u) - u) / x
    const Expr uRhs = c.simplify(c.div(diffU, x));
    Expr uSol;
    if (trySeparableOde1(c, uRhs, x, uSym, C1, budget, uSol) ||
        tryLinearOde1(c, uRhs, x, uSym, C1, budget, uSol) ||
        tryBernoulliOde1(c, uRhs, x, uSym, C1, budget, uSol)) {
        const Expr cand = c.simplify(c.mul({uSol, x}));
        if (verifyOde1(c, cand, rhs, x, y)) {
            yOut = cand;
            return true;
        }
    }

    // Separable integration int du / (F(u) - u) = log(x) + C1, also trying
    // exponentiated algebraic forms exp(k * H(u)) = C1 * x^k.
    const Expr invDiffU = c.simplify(c.pow(diffU, c.number(keel::i64{-1})));
    const RationalIntegral intU = integrate(c, invDiffU, uSym, budget);
    if (!intU.is_proved())
        return false;

    const keel::i64 kScales[] = {1, -1, 2, -2, 3, -3, 4, -4};
    for (keel::i64 k : kScales) {
        const Expr kExpr = c.number(k);
        const Expr lhsExp = expOfIntegral(c, c.mul({kExpr, intU.antideriv}));
        const Expr rhsExp = c.mul({C1, c.pow(x, kExpr)});
        const Expr algEq = c.simplify(c.add({lhsExp, c.neg(rhsExp)}));
        const keel::Array<Expr> sols = solve_symbolic(c, algEq, uSym, budget);
        for (const Expr &uCand : sols) {
            const Expr cand = c.simplify(c.mul({uCand, x}));
            if (verifyOde1(c, cand, rhs, x, y)) {
                yOut = cand;
                return true;
            }
        }
    }

    return false;
}

void splitRationalNumDen(Ctx &c, Expr e, Expr &numOut, Expr &denOut)
{
    Expr rat = simplify_rational_expr(c, e);
    if (rat.is_null())
        rat = c.simplify(e);

    keel::Array<Expr> numFactors;
    keel::Array<Expr> denFactors;
    auto inspect = [&](Expr f) {
        if (c.kind(f) == NodeKind::Pow &&
            c.kind(c.child(f, 1)) == NodeKind::Number &&
            c.number_value(c.child(f, 1)).signum() < 0) {
            const Rational posExp = -c.number_value(c.child(f, 1));
            denFactors.push_back(c.pow(c.child(f, 0), c.number(posExp)));
        } else {
            numFactors.push_back(f);
        }
    };

    if (c.kind(rat) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(rat); ++i)
            inspect(c.child(rat, i));
    } else {
        inspect(rat);
    }

    numOut = numFactors.empty() ? c.one() : c.simplify(c.mul(numFactors));
    denOut = denFactors.empty() ? c.one() : c.simplify(c.mul(denFactors));
}

// Try solving an exact 1st-order ODE M(x, y)*dx + N(x, y)*dy = 0, or one
// admitting an integrating factor mu(x) or mu(y).
bool tryExactOde1(Ctx &c, Expr rhs, Expr x, Expr y, Expr C1, Budget *budget,
                  Expr &yOut)
{
    Expr num, den;
    splitRationalNumDen(c, rhs, num, den);
    if (num.is_null() || den.is_null() || isZeroSimp(c, den))
        return false;

    // y' = num / den  <=>  (-num)*dx + den*dy = 0
    Expr M = c.simplify(c.neg(num));
    Expr N = c.simplify(den);

    const Expr My = c.diff(M, y);
    const Expr Nx = c.diff(N, x);
    if (My.is_null() || Nx.is_null())
        return false;

    const Expr diffMN = c.simplify(c.add({My, c.neg(Nx)}));
    if (!isZeroSimp(c, diffMN)) {
        bool foundMu = false;
        // Try integrating factor mu(x): p(x) = (M_y - N_x) / N independent of y
        Expr px = simplify_rational_expr(c, c.div(diffMN, N));
        if (px.is_null())
            px = c.simplify(c.div(diffMN, N));
        if (!px.is_null() && !mentionsSym(c, px, y)) {
            const RationalIntegral intP = integrate(c, px, x, budget);
            if (intP.is_proved()) {
                const Expr mu = expOfIntegral(c, intP.antideriv);
                M = c.simplify(c.expand(c.mul({mu, M})));
                N = c.simplify(c.expand(c.mul({mu, N})));
                foundMu = isZeroSimp(c, c.add({c.diff(M, y), c.neg(c.diff(N, x))}));
            }
        }

        // Try integrating factor mu(y): q(y) = (N_x - M_y) / M independent of x
        if (!foundMu && !isZeroSimp(c, M)) {
            Expr qy = simplify_rational_expr(c, c.div(c.neg(diffMN), M));
            if (qy.is_null())
                qy = c.simplify(c.div(c.neg(diffMN), M));
            if (!qy.is_null() && !mentionsSym(c, qy, x)) {
                const RationalIntegral intQ = integrate(c, qy, y, budget);
                if (intQ.is_proved()) {
                    const Expr mu = expOfIntegral(c, intQ.antideriv);
                    M = c.simplify(c.expand(c.mul({mu, M})));
                    N = c.simplify(c.expand(c.mul({mu, N})));
                    foundMu =
                        isZeroSimp(c, c.add({c.diff(M, y), c.neg(c.diff(N, x))}));
                }
            }
        }

        if (!foundMu)
            return false;
    }

    // Reconstruct potential Phi(x, y) = int M(x, y) dx + int (N - d/dy int M dx) dy
    const RationalIntegral intMx = integrate(c, c.expand(M), x, budget);
    if (!intMx.is_proved())
        return false;

    Expr remY = c.simplify(c.expand(c.add({N, c.neg(c.diff(intMx.antideriv, y))})));
    if (mentionsSym(c, remY, x)) {
        const Expr ratRem = simplify_rational_expr(c, remY);
        if (!ratRem.is_null())
            remY = ratRem;
    }
    if (mentionsSym(c, remY, x))
        return false;

    const RationalIntegral intNy = integrate(c, remY, y, budget);
    if (!intNy.is_proved())
        return false;

    const Expr Phi = c.simplify(c.add({intMx.antideriv, intNy.antideriv}));
    const Expr implicitEq = c.add({Phi, c.neg(C1)});
    const keel::Array<Expr> sols = solve_symbolic(c, implicitEq, y, budget);
    for (const Expr &cand : sols) {
        if (verifyOde1(c, cand, rhs, x, y)) {
            yOut = cand;
            return true;
        }
    }
    return false;
}

// Extract quadratic polynomial coefficients `q0(x), q1(x), q2(x)` of `rhs` in `y`:
//   rhs(x, y) == q0(x) + q1(x)*y + q2(x)*y^2  (with q2 != 0).
bool extractRiccatiCoeffs(Ctx &c, Expr rhs, Expr y, Expr &q0Out, Expr &q1Out,
                          Expr &q2Out)
{
    const Expr expd = c.expand(rhs);
    const Expr d1 = c.diff(expd, y);
    if (d1.is_null())
        return false;
    const Expr d2 = c.diff(d1, y);
    if (d2.is_null())
        return false;
    const Expr d3 = c.diff(d2, y);
    if (d3.is_null() || !isZeroSimp(c, d3))
        return false;
    // Also ensure expd has no negative or fractional powers of y (e.g. d2 is y-free)
    if (mentionsSym(c, c.simplify(d2), y))
        return false;
    q2Out = c.simplify(
        c.mul({c.number(Rational(keel::i64{1}, BigInt(2))), d2}));
    if (isZeroSimp(c, q2Out))
        return false;
    q1Out = c.simplify(c.subs(d1, y, c.zero()));
    q0Out = c.simplify(c.subs(expd, y, c.zero()));
    if (q1Out.is_null() || q0Out.is_null())
        return false;
    const Expr recon = c.add(
        {q0Out, c.mul({q1Out, y}), c.mul({q2Out, c.pow(y, c.number(2))})});
    return isZeroSimp(c, c.add({expd, c.neg(recon)}));
}

// Reduce a Riccati ODE `y' = q0 + q1*y + q2*y^2` given a particular solution `yp(x)`
// via `y(x) = yp(x) + 1/u(x)` -> `u' = -(q1 + 2*q2*yp)*u - q2`.
bool solveRiccatiWithParticular(Ctx &c, Expr rhs, Expr q1, Expr q2, Expr yp,
                                Expr x, Expr y, Expr C1, Budget *budget,
                                Expr &yOut)
{
    if (yp.is_null() || !verifyOde1(c, yp, rhs, x, y))
        return false;
    const Expr uSym = c.symbol("_riccati_u");
    const Expr uLinCoef =
        c.simplify(c.neg(c.add({q1, c.mul({c.number(2), q2, yp})})));
    const Expr uRhs = c.add({c.mul({uLinCoef, uSym}), c.neg(q2)});
    Expr uSol;
    if (!tryLinearOde1(c, uRhs, x, uSym, C1, budget, uSol) || uSol.is_null() ||
        c.is_zero(uSol)) {
        return false;
    }
    const Expr cand =
        c.simplify(c.add({yp, c.pow(uSol, c.number(keel::i64{-1}))}));
    if (verifyOde1(c, cand, rhs, x, y)) {
        yOut = cand;
        return true;
    }
    return false;
}

// 7. Riccati 1st-order ODE: y' = q0(x) + q1(x)*y + q2(x)*y^2
bool tryRiccatiOde1(Ctx &c, Expr rhs, Expr x, Expr y, Expr C1, Budget *budget,
                    Expr &yOut)
{
    Expr q0, q1, q2;
    if (!extractRiccatiCoeffs(c, rhs, y, q0, q1, q2) || isZeroSimp(c, q0))
        return false;

    // 7a. Try algebraic roots of q0(x) + q1(x)*y + q2(x)*y^2 = 0 (exact when constant)
    //     and power-law / linear ansatze yp(x) = k * x^m (m in {-1, 0, 1, 2}) or a*x + b.
    {
        const keel::Array<Expr> algRoots = solve_symbolic(c, rhs, y, budget);
        for (const Expr &r : algRoots) {
            if (solveRiccatiWithParticular(c, rhs, q1, q2, r, x, y, C1, budget,
                                           yOut)) {
                return true;
            }
        }

        const Expr kSym = c.symbol("_riccati_k");
        for (keel::i32 m : {0, 1, -1, 2}) {
            const Expr xm =
                (m == 0) ? c.one() : c.pow(x, c.number(keel::as<keel::i64>(m)));
            const Expr ypAns = c.mul({kSym, xm});
            const Expr dyp = c.diff(ypAns, x);
            const Expr res = c.simplify(
                c.expand(c.add({dyp, c.neg(c.subs(rhs, y, ypAns))})));
            // Check at x = 1 and x = 2 to determine candidate constants kSym
            const Expr resAt1 = c.simplify(c.subs(res, x, c.one()));
            if (!resAt1.is_null() && mentionsSym(c, resAt1, kSym)) {
                const keel::Array<Expr> kVals =
                    solve_symbolic(c, resAt1, kSym, budget);
                for (const Expr &kv : kVals) {
                    const Expr ypCand = c.simplify(c.subs(ypAns, kSym, kv));
                    if (solveRiccatiWithParticular(c, rhs, q1, q2, ypCand, x, y,
                                                   C1, budget, yOut)) {
                        return true;
                    }
                }
            }
        }
    }

    // 7b. 2nd-order linear reduction y(x) = -v'(x) / (q2(x) * v(x)):
    //     v'' - (q1 + q2'/q2)*v' + (q0*q2)*v = 0.
    {
        const Expr dq2 = c.diff(q2, x);
        if (!dq2.is_null()) {
            const Expr bCoeff =
                c.simplify(c.neg(c.add({q1, c.div(dq2, q2)})));
            const Expr dCoeff = c.simplify(c.mul({q0, q2}));
            const Expr C2 = c.symbol("C2");
            // Constant-coefficient 2nd-order linear reduction
            if (!mentionsSym(c, bCoeff, x) && !mentionsSym(c, dCoeff, x)) {
                const OdeResult vSol = dsolve2_linear(
                    c, c.one(), bCoeff, dCoeff, c.zero(), x, budget);
                if (vSol.is_proved()) {
                    const Expr v = c.simplify(c.subs(vSol.y, C2, c.one()));
                    const Expr dv = c.diff(v, x);
                    if (!dv.is_null() && !isZeroSimp(c, v)) {
                        const Expr cand =
                            c.simplify(c.neg(c.div(dv, c.mul({q2, v}))));
                        if (verifyOde1(c, cand, rhs, x, y)) {
                            yOut = cand;
                            return true;
                        }
                    }
                }
            }
            // Euler-Cauchy 2nd-order linear reduction: x^2*v'' + bEC*x*v' + dEC*v = 0
            const Expr bEC = simplify_rational_expr(c, c.mul({x, bCoeff}));
            const Expr dEC =
                simplify_rational_expr(c, c.mul({c.pow(x, c.number(2)), dCoeff}));
            if (!bEC.is_null() && !dEC.is_null() && !mentionsSym(c, bEC, x) &&
                !mentionsSym(c, dEC, x)) {
                const OdeResult vSol = dsolve2_euler_cauchy(
                    c, c.one(), bEC, dEC, c.zero(), x, budget);
                if (vSol.is_proved()) {
                    const Expr v = c.simplify(c.subs(vSol.y, C2, c.one()));
                    const Expr dv = c.diff(v, x);
                    if (!dv.is_null() && !isZeroSimp(c, v)) {
                        const Expr cand =
                            c.simplify(c.neg(c.div(dv, c.mul({q2, v}))));
                        if (verifyOde1(c, cand, rhs, x, y)) {
                            yOut = cand;
                            return true;
                        }
                    }
                }
            } else {
                const OdeResult vSol = dsolve2_special(
                    c, c.one(), bCoeff, dCoeff, c.zero(), x, budget);
                if (vSol.is_proved()) {
                    const Expr v = c.simplify(c.subs(vSol.y, C2, c.one()));
                    const Expr dv = c.diff(v, x);
                    if (!dv.is_null() && !isZeroSimp(c, v)) {
                        const Expr cand =
                            c.simplify(c.neg(c.div(dv, c.mul({q2, v}))));
                        if (verifyOde1(c, cand, rhs, x, y)) {
                            yOut = cand;
                            return true;
                        }
                    }
                }
            }
        }
    }

    return false;
}

} // namespace

OdeResult dsolve1(Ctx &c, Expr rhs, Expr x, Expr y, Budget *budget)
{
    OdeResult out;
    if (rhs.is_null() || x.is_null() || y.is_null()) {
        out.reason.assign("null input expression");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr C1 = c.symbol("C1");

    // 1. Direct quadrature: y' = f(x)
    if (!mentionsSym(c, rhs, y)) {
        const RationalIntegral r = integrate(c, rhs, x, budget);
        if (r.is_proved()) {
            const Expr cand = c.simplify(c.add({r.antideriv, C1}));
            if (verifyOde1(c, cand, rhs, x, y)) {
                out.status = OdeResult::Status::Proved;
                out.y = cand;
                return out;
            }
        }
    }

    // 2. Linear 1st-order ODE: y' = A(x)*y + B(x)
    {
        Expr cand;
        if (tryLinearOde1(c, rhs, x, y, C1, budget, cand) &&
            verifyOde1(c, cand, rhs, x, y)) {
            out.status = OdeResult::Status::Proved;
            out.y = cand;
            return out;
        }
    }

    // 3. Separable 1st-order ODE: y' = g(x) * h(y)
    {
        Expr cand;
        if (trySeparableOde1(c, rhs, x, y, C1, budget, cand) &&
            verifyOde1(c, cand, rhs, x, y)) {
            out.status = OdeResult::Status::Proved;
            out.y = cand;
            return out;
        }
    }

    // 4. Bernoulli 1st-order ODE: y' = A(x)*y + B(x)*y^n
    {
        Expr cand;
        if (tryBernoulliOde1(c, rhs, x, y, C1, budget, cand) &&
            verifyOde1(c, cand, rhs, x, y)) {
            out.status = OdeResult::Status::Proved;
            out.y = cand;
            return out;
        }
    }

    // 5. Homogeneous 1st-order ODE: y' = F(y / x)
    {
        Expr cand;
        if (tryHomogeneousOde1(c, rhs, x, y, C1, budget, cand) &&
            verifyOde1(c, cand, rhs, x, y)) {
            out.status = OdeResult::Status::Proved;
            out.y = cand;
            return out;
        }
    }

    // 6. Exact 1st-order ODE / integrating factor mu(x) or mu(y)
    {
        Expr cand;
        if (tryExactOde1(c, rhs, x, y, C1, budget, cand) &&
            verifyOde1(c, cand, rhs, x, y)) {
            out.status = OdeResult::Status::Proved;
            out.y = cand;
            return out;
        }
    }

    // 7. Riccati 1st-order ODE: y' = q0(x) + q1(x)*y + q2(x)*y^2
    {
        Expr cand;
        if (tryRiccatiOde1(c, rhs, x, y, C1, budget, cand) &&
            verifyOde1(c, cand, rhs, x, y)) {
            out.status = OdeResult::Status::Proved;
            out.y = cand;
            return out;
        }
    }

    out.reason.assign("ODE outside supported 1st-order classes or uncertified");
    return out;
}

OdeResult dsolve1_riccati(Ctx &c, Expr rhs, Expr x, Expr y, Expr yPart,
                         Budget *budget)
{
    OdeResult out;
    if (rhs.is_null() || x.is_null() || y.is_null()) {
        out.reason.assign("null input expression");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }
    const Expr C1 = c.symbol("C1");
    Expr q0, q1, q2;
    if (!extractRiccatiCoeffs(c, rhs, y, q0, q1, q2)) {
        out.reason.assign("not a quadratic Riccati ODE in y");
        return out;
    }
    Expr cand;
    if (!yPart.is_null()) {
        if (solveRiccatiWithParticular(c, rhs, q1, q2, yPart, x, y, C1, budget,
                                       cand)) {
            out.status = OdeResult::Status::Proved;
            out.y = cand;
            return out;
        }
        out.reason.assign("supplied yPart does not satisfy the Riccati ODE or reduction failed");
        return out;
    }
    if (tryRiccatiOde1(c, rhs, x, y, C1, budget, cand)) {
        out.status = OdeResult::Status::Proved;
        out.y = cand;
        return out;
    }
    out.reason.assign("unable to find particular solution for Riccati ODE");
    return out;
}

ClairautResult dsolve1_clairaut(Ctx &c, Expr gOfP, Expr x, Expr p,
                               Budget *budget)
{
    ClairautResult out;
    if (gOfP.is_null() || x.is_null() || p.is_null() ||
        c.kind(x) != NodeKind::Symbol || c.kind(p) != NodeKind::Symbol) {
        out.reason.assign("invalid Clairaut input arguments");
        return out;
    }
    if (mentionsSym(c, gOfP, x)) {
        out.reason.assign("Clairaut nonlinearity g(p) must not depend on x");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    auto verifyClairaut = [&](Expr yCand) -> bool {
        if (yCand.is_null())
            return false;
        const Expr dy = c.diff(yCand, x);
        if (dy.is_null())
            return false;
        const Expr rhsClairaut =
            c.add({c.mul({x, dy}), c.subs(gOfP, p, dy)});
        return isZeroSimp(c, c.add({yCand, c.neg(rhsClairaut)}));
    };

    const Expr C1 = c.symbol("C1");
    const Expr yGen =
        c.simplify(c.add({c.mul({C1, x}), c.subs(gOfP, p, C1)}));
    if (!verifyClairaut(yGen)) {
        out.reason.assign("Clairaut general family failed certificate");
        return out;
    }
    out.general = yGen;
    out.status = ClairautResult::Status::Proved;

    // Singular envelope solution: x + g'(p) = 0
    const Expr dg = c.diff(gOfP, p);
    if (!dg.is_null()) {
        const Expr envEq = c.add({x, dg});
        const keel::Array<Expr> pRoots = solve_symbolic(c, envEq, p, budget);
        for (const Expr &pSol : pRoots) {
            const Expr ySing = c.simplify(
                c.add({c.mul({x, pSol}), c.subs(gOfP, p, pSol)}));
            if (verifyClairaut(ySing)) {
                out.singular = ySing;
                break;
            }
        }
    }
    return out;
}

OdeResult dsolve1_ivp(Ctx &c, Expr rhs, Expr x, Expr y, Expr x0, Expr y0,
                     Budget *budget)
{
    OdeResult gen = dsolve1(c, rhs, x, y, budget);
    if (!gen.is_proved())
        return gen;

    const Expr C1 = c.symbol("C1");
    keel::Array<Expr> branches = {gen.y};
    const Expr negGen = c.simplify(c.neg(gen.y));
    if (!(negGen == gen.y) && verifyOde1(c, negGen, rhs, x, y))
        branches.push_back(negGen);

    for (const Expr &branch : branches) {
        const Expr atX0 = c.simplify(c.subs(branch, x, x0));
        const Expr icEq = c.add({atX0, c.neg(y0)});
        const keel::Array<Expr> c1Vals = solve_symbolic(c, icEq, C1, budget);
        for (const Expr &cVal : c1Vals) {
            const Expr yPart = c.simplify(c.subs(branch, C1, cVal));
            const Expr checkIC =
                c.simplify(c.add({c.subs(yPart, x, x0), c.neg(y0)}));
            if (c.is_zero(checkIC) && verifyOde1(c, yPart, rhs, x, y)) {
                OdeResult out;
                out.status = OdeResult::Status::Proved;
                out.y = yPart;
                return out;
            }
        }
    }

    OdeResult fail;
    fail.reason.assign("unable to resolve initial condition y(x0) = y0");
    return fail;
}

// ============================================================================
// 2nd-Order Constant-Coefficient Linear ODE Solver
// ============================================================================

OdeResult dsolve2_linear(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                        Budget *budget)
{
    OdeResult out;
    if (a.is_null() || b.is_null() || d.is_null() || f.is_null() || x.is_null()) {
        out.reason.assign("null input expression");
        return out;
    }
    if (isZeroSimp(c, a)) {
        out.reason.assign("leading coefficient a must be non-zero");
        return out;
    }
    if (mentionsSym(c, a, x) || mentionsSym(c, b, x) || mentionsSym(c, d, x)) {
        return dsolve2_special(c, a, b, d, f, x, budget);
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr C1 = c.symbol("C1");
    const Expr C2 = c.symbol("C2");
    const Expr two = c.number(keel::i64{2});
    const Expr four = c.number(keel::i64{4});
    const Expr twoA = c.mul({two, a});
    const Expr disc =
        c.simplify(c.add({c.pow(b, two), c.neg(c.mul({four, a, d}))}));

    Expr y1, y2;
    if (isZeroSimp(c, disc)) {
        // Critically damped: double root r = -b / (2*a)
        const Expr r = c.simplify(c.div(c.neg(b), twoA));
        y1 = c.simplify(c.func("exp", c.mul({r, x})));
        y2 = c.simplify(c.mul({x, y1}));
    } else if (c.kind(disc) == NodeKind::Number &&
               c.number_value(disc).signum() < 0) {
        // Underdamped (complex conjugate roots alpha +- i*omega):
        // real fundamental basis exp(alpha*x)*cos(omega*x), exp(alpha*x)*sin(omega*x).
        const Expr alpha = c.simplify(c.div(c.neg(b), twoA));
        const Expr negDisc = c.neg(disc);
        const keel::Array<Expr> wRoots = solve_symbolic(
            c, c.add({c.mul({four, c.pow(a, two), c.pow(x, two)}), c.neg(negDisc)}),
            x, budget);
        Expr omega = wRoots.empty()
                         ? c.simplify(c.div(
                               c.pow(negDisc, c.number(Rational(keel::i64{1}, BigInt(2)))),
                               twoA))
                         : wRoots.back();
        const Expr env = c.simplify(c.func("exp", c.mul({alpha, x})));
        y1 = c.simplify(c.mul({env, c.func("cos", c.mul({omega, x}))}));
        y2 = c.simplify(c.mul({env, c.func("sin", c.mul({omega, x}))}));
    } else {
        // Overdamped (two distinct real/symbolic roots r1, r2)
        const Expr rSym = c.symbol("_ode_r");
        const Expr charEq =
            c.add({c.mul({a, c.pow(rSym, two)}), c.mul({b, rSym}), d});
        const keel::Array<Expr> roots = solve_symbolic(c, charEq, rSym, budget);
        if (roots.size() < 2) {
            out.reason.assign("unable to solve characteristic equation");
            return out;
        }
        y1 = c.simplify(c.func("exp", c.mul({roots[0], x})));
        y2 = c.simplify(c.func("exp", c.mul({roots[1], x})));
    }

    const Expr yh = c.simplify(c.add({c.mul({C1, y1}), c.mul({C2, y2})}));
    if (isZeroSimp(c, f)) {
        if (verifyOde2(c, yh, a, b, d, f, x)) {
            out.status = OdeResult::Status::Proved;
            out.y = yh;
            return out;
        }
        out.reason.assign("homogeneous solution failed verification");
        return out;
    }

    // Particular solution y_p(x):
    // 1. Differential-closure Undetermined Coefficients via SymMatrix::linsolve.
    Expr yp;
    bool foundYp = tryUndeterminedCoeffs(c, a, b, d, f, x, budget, yp);

    // 2. Fallback: Variation of Parameters via Wronskian W = y1*y2' - y1'*y2.
    if (!foundYp) {
        const Expr dy1 = c.diff(y1, x);
        const Expr dy2 = c.diff(y2, x);
        const Expr W =
            c.simplify(c.add({c.mul({y1, dy2}), c.neg(c.mul({dy1, y2}))}));
        if (!isZeroSimp(c, W)) {
            const Expr aW = c.mul({a, W});
            const Expr int1 = c.simplify(c.neg(c.div(c.mul({y2, f}), aW)));
            const Expr int2 = c.simplify(c.div(c.mul({y1, f}), aW));
            const RationalIntegral u1 = integrate(c, int1, x, budget);
            const RationalIntegral u2 = integrate(c, int2, x, budget);
            if (u1.is_proved() && u2.is_proved()) {
                yp = c.simplify(
                    c.add({c.mul({u1.antideriv, y1}), c.mul({u2.antideriv, y2})}));
                foundYp = verifyOde2(c, yp, a, b, d, f, x);
            }
        }
    }

    if (!foundYp) {
        out.reason.assign("particular integral could not be determined or certified");
        return out;
    }

    const Expr yTotal = c.simplify(c.add({yh, yp}));
    if (verifyOde2(c, yTotal, a, b, d, f, x)) {
        out.status = OdeResult::Status::Proved;
        out.y = yTotal;
        return out;
    }

    out.reason.assign("combined ODE solution failed verification");
    return out;
}

OdeResult dsolve2_linear_ivp(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                           Expr x0, Expr y0, Expr dy0, Budget *budget)
{
    OdeResult gen = dsolve2_linear(c, a, b, d, f, x, budget);
    if (!gen.is_proved())
        return gen;

    const Expr C1 = c.symbol("C1");
    const Expr C2 = c.symbol("C2");
    const Expr dyGen = c.diff(gen.y, x);

    const Expr yAt0 = c.simplify(c.subs(gen.y, x, x0));
    const Expr dyAt0 = c.simplify(c.subs(dyGen, x, x0));

    // Extract 2x2 linear system for (C1, C2):
    //   m00 * C1 + m01 * C2 + const0 = y0
    //   m10 * C1 + m11 * C2 + const1 = dy0
    const Expr m00 = c.simplify(c.diff(yAt0, C1));
    const Expr m01 = c.simplify(c.diff(yAt0, C2));
    const Expr const0 =
        c.simplify(c.subs(c.subs(yAt0, C1, c.zero()), C2, c.zero()));

    const Expr m10 = c.simplify(c.diff(dyAt0, C1));
    const Expr m11 = c.simplify(c.diff(dyAt0, C2));
    const Expr const1 =
        c.simplify(c.subs(c.subs(dyAt0, C1, c.zero()), C2, c.zero()));

    const SymMatrix M(2, 2, {m00, m01, m10, m11});
    const SymMatrix rhs(2, 1,
                        {c.simplify(c.add({y0, c.neg(const0)})),
                         c.simplify(c.add({dy0, c.neg(const1)}))});
    const SymMatrix sol = detail::mat_or_empty(linsolve(c, M, rhs, budget));
    if (sol.empty()) {
        OdeResult fail;
        fail.reason.assign("singular Wronskian at initial point x0");
        return fail;
    }

    const Expr yIVP = c.simplify(
        c.subs(c.subs(gen.y, C1, sol.at(0, 0)), C2, sol.at(1, 0)));
    const Expr dyIVP = c.diff(yIVP, x);
    if (verifyOde2(c, yIVP, a, b, d, f, x) &&
        isZeroSimp(c, c.add({c.subs(yIVP, x, x0), c.neg(y0)})) &&
        isZeroSimp(c, c.add({c.subs(dyIVP, x, x0), c.neg(dy0)}))) {
        OdeResult out;
        out.status = OdeResult::Status::Proved;
        out.y = yIVP;
        return out;
    }

    OdeResult fail;
    fail.reason.assign("IVP solution failed verification");
    return fail;
}

// ============================================================================
// 2nd-Order Euler-Cauchy Equidimensional Linear ODE Solver
// ============================================================================

namespace {

bool verifyOde2EulerCauchy(Ctx &c, Expr ySol, Expr a, Expr b, Expr d, Expr f,
                           Expr x)
{
    if (ySol.is_null())
        return false;
    const Expr dy = c.diff(ySol, x);
    if (dy.is_null())
        return false;
    const Expr d2y = c.diff(dy, x);
    if (d2y.is_null())
        return false;
    const Expr x2 = c.pow(x, c.number(keel::i64{2}));
    const Expr lhs =
        c.add({c.mul({a, x2, d2y}), c.mul({b, x, dy}), c.mul({d, ySol})});
    return isZeroSimp(c, c.add({lhs, c.neg(f)}));
}

} // namespace

OdeResult dsolve2_euler_cauchy(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                             Budget *budget)
{
    OdeResult out;
    if (a.is_null() || b.is_null() || d.is_null() || f.is_null() || x.is_null()) {
        out.reason.assign("null input expression");
        return out;
    }
    if (isZeroSimp(c, a) || mentionsSym(c, a, x) || mentionsSym(c, b, x) ||
        mentionsSym(c, d, x)) {
        out.reason.assign("coefficients a, b, d must be non-zero constants in x");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr C1 = c.symbol("C1");
    const Expr C2 = c.symbol("C2");
    const Expr two = c.number(keel::i64{2});
    const Expr four = c.number(keel::i64{4});
    const Expr twoA = c.mul({two, a});

    // Indicial equation for y = x^r:
    //   a * r * (r - 1) + b * r + d = a * r^2 + (b - a) * r + d = 0
    const Expr bInd = c.simplify(c.add({b, c.neg(a)}));
    const Expr disc =
        c.simplify(c.add({c.pow(bInd, two), c.neg(c.mul({four, a, d}))}));

    Expr y1, y2;
    if (isZeroSimp(c, disc)) {
        // Repeated indicial root r = (a - b) / (2*a)
        const Expr r = c.simplify(c.div(c.neg(bInd), twoA));
        y1 = c.simplify(c.pow(x, r));
        y2 = c.simplify(c.mul({y1, c.func("log", x)}));
    } else if (c.kind(disc) == NodeKind::Number &&
               c.number_value(disc).signum() < 0) {
        // Complex-conjugate indicial roots alpha +- i*omega:
        // y1 = x^alpha * cos(omega * log(x)), y2 = x^alpha * sin(omega * log(x))
        const Expr alpha = c.simplify(c.div(c.neg(bInd), twoA));
        const Expr negDisc = c.neg(disc);
        const keel::Array<Expr> wRoots = solve_symbolic(
            c, c.add({c.mul({four, c.pow(a, two), c.pow(x, two)}), c.neg(negDisc)}),
            x, budget);
        Expr omega = wRoots.empty()
                         ? c.simplify(c.div(
                               c.pow(negDisc, c.number(Rational(keel::i64{1}, BigInt(2)))),
                               twoA))
                         : wRoots.back();
        const Expr env = c.simplify(c.pow(x, alpha));
        const Expr logX = c.func("log", x);
        y1 = c.simplify(c.mul({env, c.func("cos", c.mul({omega, logX}))}));
        y2 = c.simplify(c.mul({env, c.func("sin", c.mul({omega, logX}))}));
    } else {
        // Distinct real/symbolic indicial roots r1, r2
        const Expr rSym = c.symbol("_ode_ec_r");
        const Expr indEq =
            c.add({c.mul({a, c.pow(rSym, two)}), c.mul({bInd, rSym}), d});
        const keel::Array<Expr> roots = solve_symbolic(c, indEq, rSym, budget);
        if (roots.size() < 2) {
            out.reason.assign("unable to solve Euler-Cauchy indicial equation");
            return out;
        }
        y1 = c.simplify(c.pow(x, roots[0]));
        y2 = c.simplify(c.pow(x, roots[1]));
    }

    const Expr yh = c.simplify(c.add({c.mul({C1, y1}), c.mul({C2, y2})}));
    if (isZeroSimp(c, f)) {
        if (verifyOde2EulerCauchy(c, yh, a, b, d, f, x)) {
            out.status = OdeResult::Status::Proved;
            out.y = yh;
            return out;
        }
        out.reason.assign("Euler-Cauchy homogeneous solution failed verification");
        return out;
    }

    // Particular solution y_p(x):
    // 1. Variation of Parameters with leading coefficient a * x^2:
    //    u1 = -int y2 * f / (a * x^2 * W) dx,  u2 = int y1 * f / (a * x^2 * W) dx
    Expr yp;
    bool foundYp = false;
    {
        const Expr dy1 = c.diff(y1, x);
        const Expr dy2 = c.diff(y2, x);
        const Expr W =
            c.simplify(c.add({c.mul({y1, dy2}), c.neg(c.mul({dy1, y2}))}));
        if (!isZeroSimp(c, W)) {
            const Expr ax2W =
                c.simplify(c.mul({a, c.pow(x, two), W}));
            const Expr int1 = c.simplify(c.neg(c.div(c.mul({y2, f}), ax2W)));
            const Expr int2 = c.simplify(c.div(c.mul({y1, f}), ax2W));
            const RationalIntegral u1 = integrate(c, int1, x, budget);
            const RationalIntegral u2 = integrate(c, int2, x, budget);
            if (u1.is_proved() && u2.is_proved()) {
                yp = c.simplify(
                    c.add({c.mul({u1.antideriv, y1}), c.mul({u2.antideriv, y2})}));
                foundYp = verifyOde2EulerCauchy(c, yp, a, b, d, f, x);
            }
        }
    }

    // 2. Fallback: x = exp(t) reduction to constant-coefficient ODE
    //    a * Y''(t) + (b - a) * Y'(t) + d * Y(t) = f(exp(t))
    if (!foundYp) {
        const Expr tSym = c.symbol("_ode_ec_t");
        const Expr ft = c.simplify(c.subs(f, x, c.func("exp", tSym)));
        Expr Yp;
        if (tryUndeterminedCoeffs(c, a, bInd, d, ft, tSym, budget, Yp)) {
            yp = c.simplify(c.subs(Yp, tSym, c.func("log", x)));
            foundYp = verifyOde2EulerCauchy(c, yp, a, b, d, f, x);
        }
    }

    if (!foundYp) {
        out.reason.assign("Euler-Cauchy particular integral could not be determined or certified");
        return out;
    }

    const Expr yTotal = c.simplify(c.add({yh, yp}));
    if (verifyOde2EulerCauchy(c, yTotal, a, b, d, f, x)) {
        out.status = OdeResult::Status::Proved;
        out.y = yTotal;
        return out;
    }

    out.reason.assign("combined Euler-Cauchy ODE solution failed verification");
    return out;
}

OdeResult dsolve2_euler_cauchy_ivp(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                                Expr x0, Expr y0, Expr dy0, Budget *budget)
{
    if (x0.is_null() || isZeroSimp(c, x0)) {
        OdeResult fail;
        fail.reason.assign("Euler-Cauchy initial point x0 must be non-zero");
        return fail;
    }

    OdeResult gen = dsolve2_euler_cauchy(c, a, b, d, f, x, budget);
    if (!gen.is_proved())
        return gen;

    const Expr C1 = c.symbol("C1");
    const Expr C2 = c.symbol("C2");
    const Expr dyGen = c.diff(gen.y, x);

    const Expr yAt0 = c.simplify(c.subs(gen.y, x, x0));
    const Expr dyAt0 = c.simplify(c.subs(dyGen, x, x0));

    const Expr m00 = c.simplify(c.diff(yAt0, C1));
    const Expr m01 = c.simplify(c.diff(yAt0, C2));
    const Expr const0 =
        c.simplify(c.subs(c.subs(yAt0, C1, c.zero()), C2, c.zero()));

    const Expr m10 = c.simplify(c.diff(dyAt0, C1));
    const Expr m11 = c.simplify(c.diff(dyAt0, C2));
    const Expr const1 =
        c.simplify(c.subs(c.subs(dyAt0, C1, c.zero()), C2, c.zero()));

    const SymMatrix M(2, 2, {m00, m01, m10, m11});
    const SymMatrix rhs(2, 1,
                        {c.simplify(c.add({y0, c.neg(const0)})),
                         c.simplify(c.add({dy0, c.neg(const1)}))});
    const SymMatrix sol = detail::mat_or_empty(linsolve(c, M, rhs, budget));
    if (sol.empty()) {
        OdeResult fail;
        fail.reason.assign("singular Wronskian at initial point x0");
        return fail;
    }

    const Expr yIVP = c.simplify(
        c.subs(c.subs(gen.y, C1, sol.at(0, 0)), C2, sol.at(1, 0)));
    const Expr dyIVP = c.diff(yIVP, x);
    if (verifyOde2EulerCauchy(c, yIVP, a, b, d, f, x) &&
        isZeroSimp(c, c.add({c.subs(yIVP, x, x0), c.neg(y0)})) &&
        isZeroSimp(c, c.add({c.subs(dyIVP, x, x0), c.neg(dy0)}))) {
        OdeResult out;
        out.status = OdeResult::Status::Proved;
        out.y = yIVP;
        return out;
    }

    OdeResult fail;
    fail.reason.assign("Euler-Cauchy IVP solution failed verification");
    return fail;
}

// ============================================================================
// N-th Order Constant-Coefficient Linear ODE Solver
// ============================================================================

namespace {

bool verifyOdeN(Ctx &c, Expr ySol, keel::ArrayRef<Expr> coeffs, Expr f,
                Expr x)
{
    if (ySol.is_null() || coeffs.size() < 2)
        return false;
    const keel::usize n = coeffs.size() - 1;
    keel::Array<Expr> lhsTerms;
    Expr curDrv = ySol;
    for (keel::usize k = 0; k <= n; ++k) {
        if (k > 0) {
            curDrv = c.diff(curDrv, x);
            if (curDrv.is_null())
                return false;
        }
        if (!c.is_zero(coeffs[k]))
            lhsTerms.push_back(c.mul({coeffs[k], curDrv}));
    }
    const Expr lhs = lhsTerms.empty() ? c.zero() : c.add(lhsTerms);
    return isZeroSimp(c, c.add({lhs, c.neg(f)}));
}

bool tryUndeterminedCoeffsN(Ctx &c, keel::ArrayRef<Expr> coeffs, Expr f,
                            Expr x, Budget *budget, Expr &ypOut)
{
    const keel::usize n = coeffs.size() - 1;
    keel::Array<Expr> rawAtoms;
    for (keel::usize k = 0; k <= n; ++k) {
        const Expr xk =
            (k == 0) ? c.one()
                     : c.pow(x, c.number(keel::as<keel::i64>(k)));
        Expr cur = c.mul({xk, f});
        for (keel::usize drv = 0; drv < n + 2; ++drv) {
            if (drv > 0)
                cur = c.diff(cur, x);
            keel::Array<keel::Pair<Expr, Expr>> terms;
            splitIntoBasisTerms(c, cur, x, terms);
            for (const auto &kv : terms)
                addUniqueAtom(c, rawAtoms, kv.second);
            if (rawAtoms.size() > 24)
                return false;
        }
    }

    auto applyL = [&](Expr phi) -> Expr {
        keel::Array<Expr> terms;
        Expr curDrv = phi;
        for (keel::usize k = 0; k <= n; ++k) {
            if (k > 0)
                curDrv = c.diff(curDrv, x);
            if (!c.is_zero(coeffs[k]))
                terms.push_back(c.mul({coeffs[k], curDrv}));
        }
        return terms.empty() ? c.zero() : c.simplify(c.add(terms));
    };

    keel::Array<Expr> phiBasis;
    keel::Array<Expr> psiImages;
    keel::Array<Expr> rowAtoms;

    keel::Array<keel::Pair<Expr, Expr>> fTerms;
    splitIntoBasisTerms(c, f, x, fTerms);
    for (const auto &kv : fTerms)
        addUniqueAtom(c, rowAtoms, kv.second);

    for (const Expr &phi : rawAtoms) {
        const Expr psi = applyL(phi);
        if (psi.is_null() || isZeroSimp(c, psi))
            continue;
        phiBasis.push_back(phi);
        psiImages.push_back(psi);
        keel::Array<keel::Pair<Expr, Expr>> psiTerms;
        splitIntoBasisTerms(c, psi, x, psiTerms);
        for (const auto &kv : psiTerms)
            addUniqueAtom(c, rowAtoms, kv.second);
    }

    if (phiBasis.empty() || rowAtoms.empty())
        return false;

    auto findAtomRow = [&](Expr atom) -> keel::usize {
        for (keel::usize r = 0; r < rowAtoms.size(); ++r)
            if (rowAtoms[r] == atom)
                return r;
        return rowAtoms.size();
    };

    keel::Array<Expr> activePhi;
    keel::Array<Expr> activePsi;
    for (keel::usize col = 0; col < phiBasis.size(); ++col) {
        activePhi.push_back(phiBasis[col]);
        activePsi.push_back(psiImages[col]);

        const keel::usize mRows = rowAtoms.size();
        const keel::usize nCols = activePhi.size();
        if (mRows < nCols)
            continue;

        SymMatrix M = SymMatrix::zeros(c, mRows, nCols);
        for (keel::usize j = 0; j < nCols; ++j) {
            keel::Array<keel::Pair<Expr, Expr>> terms;
            splitIntoBasisTerms(c, activePsi[j], x, terms);
            for (const auto &kv : terms) {
                const keel::usize r = findAtomRow(kv.second);
                if (r < mRows)
                    M.at(r, j) = c.simplify(c.add({M.at(r, j), kv.first}));
            }
        }

        SymMatrix rhsVec = SymMatrix::zeros(c, mRows, 1);
        for (const auto &kv : fTerms) {
            const keel::usize r = findAtomRow(kv.second);
            if (r < mRows)
                rhsVec.at(r, 0) =
                    c.simplify(c.add({rhsVec.at(r, 0), kv.first}));
        }

        const SymMatrix sol = detail::mat_or_empty(linsolve(c, M, rhsVec, budget));
        if (!sol.empty()) {
            keel::Array<Expr> ypTerms;
            for (keel::usize j = 0; j < nCols; ++j) {
                if (!c.is_zero(sol.at(j, 0)))
                    ypTerms.push_back(c.mul({sol.at(j, 0), activePhi[j]}));
            }
            ypOut = ypTerms.empty() ? c.zero() : c.simplify(c.add(ypTerms));
            if (isZeroSimp(c, c.add({applyL(ypOut), c.neg(f)})))
                return true;
        }
    }

    return false;
}

bool buildHomogeneousBasisN(Ctx &c, keel::ArrayRef<Expr> coeffs, Expr x,
                            Budget *budget, keel::Array<Expr> &basisOut)
{
    const keel::usize n = coeffs.size() - 1;
    basisOut.clear();

    // Check if all coefficients are rational numbers so we can factor P(lambda)
    // over Q with exact multiplicities via factorOverQ.
    bool allRational = true;
    keel::Array<Rational> ratCoeffs(n + 1);
    for (keel::usize k = 0; k <= n; ++k) {
        const Expr ck = c.simplify(coeffs[k]);
        if (c.kind(ck) == NodeKind::Number) {
            ratCoeffs[k] = c.number_value(ck);
        } else {
            allRational = false;
            break;
        }
    }

    if (allRational) {
        const UPoly charPoly(keel::move(ratCoeffs));
        const keel::Array<UPoly> rawFactors = factor_over_q(charPoly, budget);
        keel::Array<keel::Pair<UPoly, keel::usize>> grouped;
        for (const UPoly &fac : rawFactors) {
            bool found = false;
            for (auto &gm : grouped) {
                if (gm.first == fac) {
                    gm.second += 1;
                    found = true;
                    break;
                }
            }
            if (!found)
                grouped.emplace_back(fac, 1);
        }

        keel::usize totalDeg = 0;
        bool supportedFactors = true;
        for (const auto &gm : grouped) {
            const keel::i32 d = gm.first.deg();
            if (d != 1 && d != 2) {
                supportedFactors = false;
                break;
            }
            totalDeg += keel::as<keel::usize>(d) * gm.second;
        }

        if (supportedFactors && totalDeg == n) {
            const Expr two = c.number(keel::i64{2});
            const Expr four = c.number(keel::i64{4});
            for (const auto &gm : grouped) {
                const UPoly &fac = gm.first;
                const keel::usize mult = gm.second;
                if (fac.deg() == 1) {
                    // Monic linear factor: lambda + c0 = 0 => r = -c0
                    const Expr r = c.number(-fac.coeff(0));
                    const Expr expRx = c.simplify(c.func("exp", c.mul({r, x})));
                    for (keel::usize j = 0; j < mult; ++j) {
                        const Expr xj =
                            (j == 0)
                                ? c.one()
                                : c.pow(x, c.number(keel::as<keel::i64>(j)));
                        basisOut.push_back(c.simplify(c.mul({xj, expRx})));
                    }
                } else if (fac.deg() == 2) {
                    // Monic quadratic factor: lambda^2 + p*lambda + q = 0
                    const Rational pRat = fac.coeff(1);
                    const Rational qRat = fac.coeff(0);
                    const Rational discRat =
                        pRat * pRat - Rational(keel::i64{4}) * qRat;
                    const Expr pExpr = c.number(pRat);
                    const Expr qExpr = c.number(qRat);
                    if (discRat.signum() < 0) {
                        const Expr alpha =
                            c.number(-pRat / Rational(keel::i64{2}));
                        const Expr negDisc = c.number(-discRat);
                        const keel::Array<Expr> wRoots = solve_symbolic(
                            c,
                            c.add({c.mul({four, c.pow(x, two)}),
                                   c.neg(negDisc)}),
                            x, budget);
                        const Expr omega =
                            wRoots.empty()
                                ? c.simplify(c.div(
                                      c.pow(negDisc,
                                            c.number(Rational(keel::i64{1},
                                                              BigInt(2)))),
                                      two))
                                : wRoots.back();
                        const Expr env =
                            c.simplify(c.func("exp", c.mul({alpha, x})));
                        const Expr cosWx = c.func("cos", c.mul({omega, x}));
                        const Expr sinWx = c.func("sin", c.mul({omega, x}));
                        for (keel::usize j = 0; j < mult; ++j) {
                            const Expr xj =
                                (j == 0)
                                    ? c.one()
                                    : c.pow(x, c.number(
                                                   keel::as<keel::i64>(j)));
                            basisOut.push_back(
                                c.simplify(c.mul({xj, env, cosWx})));
                            basisOut.push_back(
                                c.simplify(c.mul({xj, env, sinWx})));
                        }
                    } else {
                        const Expr rSym = c.symbol("_ode_n_r");
                        const Expr quadEq = c.add(
                            {c.pow(rSym, two), c.mul({pExpr, rSym}), qExpr});
                        const keel::Array<Expr> roots =
                            solve_symbolic(c, quadEq, rSym, budget);
                        if (roots.size() < 2) {
                            basisOut.clear();
                            break;
                        }
                        const Expr e1 =
                            c.simplify(c.func("exp", c.mul({roots[0], x})));
                        const Expr e2 =
                            c.simplify(c.func("exp", c.mul({roots[1], x})));
                        for (keel::usize j = 0; j < mult; ++j) {
                            const Expr xj =
                                (j == 0)
                                    ? c.one()
                                    : c.pow(x, c.number(
                                                   keel::as<keel::i64>(j)));
                            basisOut.push_back(c.simplify(c.mul({xj, e1})));
                            basisOut.push_back(c.simplify(c.mul({xj, e2})));
                        }
                    }
                }
            }
            if (basisOut.size() == n)
                return true;
        }
    }

    // Symbolic / general fallback via solveSymbolic on P(r) = 0
    basisOut.clear();
    const Expr rSym = c.symbol("_ode_n_sym_r");
    keel::Array<Expr> charTerms;
    for (keel::usize k = 0; k <= n; ++k) {
        const Expr rk =
            (k == 0) ? c.one()
                     : c.pow(rSym, c.number(keel::as<keel::i64>(k)));
        charTerms.push_back(c.mul({coeffs[k], rk}));
    }
    const Expr charEq = c.add(charTerms);
    const keel::Array<Expr> roots = solve_symbolic(c, charEq, rSym, budget);
    if (roots.empty())
        return false;

    // Determine algebraic multiplicity of each root by checking derivatives of charEq
    for (const Expr &r : roots) {
        keel::usize mult = 0;
        Expr drvEq = charEq;
        for (keel::usize m = 0; m < n; ++m) {
            if (m > 0)
                drvEq = c.diff(drvEq, rSym);
            if (isZeroSimp(c, c.subs(drvEq, rSym, r)))
                mult += 1;
            else
                break;
        }
        if (mult == 0)
            mult = 1;
        const Expr expRx = c.simplify(c.func("exp", c.mul({r, x})));
        for (keel::usize j = 0; j < mult && basisOut.size() < n; ++j) {
            const Expr xj =
                (j == 0) ? c.one()
                         : c.pow(x, c.number(keel::as<keel::i64>(j)));
            basisOut.push_back(c.simplify(c.mul({xj, expRx})));
        }
    }

    return basisOut.size() == n;
}

SymMatrix buildCompanionMatrix(Ctx &c, keel::ArrayRef<Expr> coeffs)
{
    const keel::usize n = coeffs.size() - 1;
    const Expr aN = coeffs[n];
    SymMatrix A = SymMatrix::zeros(c, n, n);
    for (keel::usize i = 0; i + 1 < n; ++i)
        A.at(i, i + 1) = c.one();
    for (keel::usize j = 0; j < n; ++j)
        A.at(n - 1, j) = c.simplify(c.neg(c.div(coeffs[j], aN)));
    return A;
}

} // namespace

OdeResult dsolve_n_linear(Ctx &c, keel::ArrayRef<Expr> coeffs, Expr f,
                        Expr x, Budget *budget)
{
    OdeResult out;
    if (coeffs.size() < 2 || f.is_null() || x.is_null()) {
        out.reason.assign("invalid N-th order ODE arguments");
        return out;
    }
    const keel::usize n = coeffs.size() - 1;
    for (const Expr &ck : coeffs) {
        if (ck.is_null() || mentionsSym(c, ck, x)) {
            out.reason.assign("coefficients must be non-null constants in x");
            return out;
        }
    }
    if (isZeroSimp(c, coeffs[n])) {
        out.reason.assign("leading coefficient coeffs[N] must be non-zero");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    if (n == 2) {
        OdeResult r2 =
            dsolve2_linear(c, coeffs[2], coeffs[1], coeffs[0], f, x, budget);
        if (r2.is_proved())
            return r2;
    }

    keel::Array<Expr> basis;
    if (buildHomogeneousBasisN(c, coeffs, x, budget, basis) &&
        basis.size() == n) {
        keel::Array<Expr> yhTerms;
        for (keel::usize i = 0; i < n; ++i) {
            const Expr Ci = c.symbol(keel::format("C{}", i + 1));
            yhTerms.push_back(c.mul({Ci, basis[i]}));
        }
        const Expr yh = c.simplify(c.add(yhTerms));

        if (isZeroSimp(c, f)) {
            if (verifyOdeN(c, yh, coeffs, f, x)) {
                out.status = OdeResult::Status::Proved;
                out.y = yh;
                return out;
            }
        } else {
            Expr yp;
            bool foundYp =
                tryUndeterminedCoeffsN(c, coeffs, f, x, budget, yp) &&
                verifyOdeN(c, yp, coeffs, f, x);

            // Fallback: Variation of Parameters via companion system
            if (!foundYp) {
                const SymMatrix A = buildCompanionMatrix(c, coeffs);
                keel::Array<Expr> fVec(n, c.zero());
                fVec[n - 1] = c.simplify(c.div(f, coeffs[n]));
                const OdeSystemResult sysRes =
                    dsolve_system1_linear(c, A, fVec, x, budget);
                if (sysRes.is_proved() && !sysRes.y.empty()) {
                    Expr candYp = sysRes.y[0];
                    for (keel::usize i = 0; i < n; ++i) {
                        candYp = c.subs(
                            candYp, c.symbol(keel::format("C{}", i + 1)),
                            c.zero());
                    }
                    candYp = c.simplify(candYp);
                    if (verifyOdeN(c, candYp, coeffs, f, x)) {
                        yp = candYp;
                        foundYp = true;
                    }
                }
            }

            if (foundYp) {
                const Expr yTotal = c.simplify(c.add({yh, yp}));
                if (verifyOdeN(c, yTotal, coeffs, f, x)) {
                    out.status = OdeResult::Status::Proved;
                    out.y = yTotal;
                    return out;
                }
            }
        }
    }

    // Full companion-matrix fallback
    {
        const SymMatrix A = buildCompanionMatrix(c, coeffs);
        keel::Array<Expr> fVec(n, c.zero());
        fVec[n - 1] = c.simplify(c.div(f, coeffs[n]));
        const OdeSystemResult sysRes =
            dsolve_system1_linear(c, A, fVec, x, budget);
        if (sysRes.is_proved() && !sysRes.y.empty() &&
            verifyOdeN(c, sysRes.y[0], coeffs, f, x)) {
            out.status = OdeResult::Status::Proved;
            out.y = sysRes.y[0];
            return out;
        }
    }

    out.reason.assign("N-th order constant-coefficient ODE could not be solved or certified");
    return out;
}

OdeResult dsolve_n_linear_ivp(Ctx &c, keel::ArrayRef<Expr> coeffs, Expr f,
                           Expr x, Expr x0, keel::ArrayRef<Expr> initVals,
                           Budget *budget)
{
    OdeResult out;
    if (coeffs.size() < 2 || x0.is_null() ||
        initVals.size() != coeffs.size() - 1) {
        out.reason.assign("invalid N-th order IVP arguments");
        return out;
    }
    const keel::usize n = coeffs.size() - 1;
    for (const Expr &iv : initVals) {
        if (iv.is_null()) {
            out.reason.assign("null initial condition value");
            return out;
        }
    }

    OdeResult gen = dsolve_n_linear(c, coeffs, f, x, budget);
    if (!gen.is_proved())
        return gen;

    keel::Array<Expr> cSyms(n);
    for (keel::usize j = 0; j < n; ++j)
        cSyms[j] = c.symbol(keel::format("C{}", j + 1));

    SymMatrix M = SymMatrix::zeros(c, n, n);
    SymMatrix rhs = SymMatrix::zeros(c, n, 1);

    Expr curDrv = gen.y;
    for (keel::usize k = 0; k < n; ++k) {
        if (k > 0)
            curDrv = c.diff(curDrv, x);
        const Expr drvAt0 = c.simplify(c.subs(curDrv, x, x0));
        Expr constPart = drvAt0;
        for (keel::usize j = 0; j < n; ++j) {
            M.at(k, j) = c.simplify(c.diff(drvAt0, cSyms[j]));
            constPart = c.subs(constPart, cSyms[j], c.zero());
        }
        constPart = c.simplify(constPart);
        rhs.at(k, 0) = c.simplify(c.add({initVals[k], c.neg(constPart)}));
    }

    const SymMatrix sol = detail::mat_or_empty(linsolve(c, M, rhs, budget));
    if (sol.empty()) {
        out.reason.assign("singular Wronskian at initial point x0");
        return out;
    }

    Expr yIVP = gen.y;
    for (keel::usize j = 0; j < n; ++j)
        yIVP = c.subs(yIVP, cSyms[j], sol.at(j, 0));
    yIVP = c.simplify(yIVP);

    if (!verifyOdeN(c, yIVP, coeffs, f, x)) {
        out.reason.assign("N-th order IVP solution failed ODE certificate");
        return out;
    }

    Expr checkDrv = yIVP;
    for (keel::usize k = 0; k < n; ++k) {
        if (k > 0)
            checkDrv = c.diff(checkDrv, x);
        const Expr at0 = c.subs(checkDrv, x, x0);
        if (!isZeroSimp(c, c.add({at0, c.neg(initVals[k])}))) {
            out.reason.assign("N-th order IVP solution failed initial condition");
            return out;
        }
    }

    out.status = OdeResult::Status::Proved;
    out.y = yIVP;
    return out;
}

namespace {

bool verifyOdeSystem1Linear(Ctx &c, keel::ArrayRef<Expr> ySol,
                            const SymMatrix &A, keel::ArrayRef<Expr> f,
                            Expr x, Budget *budget)
{
    const keel::usize n = A.rows();
    if (ySol.size() != n || (!f.empty() && f.size() != n))
        return false;
    for (keel::usize i = 0; i < n; ++i) {
        if (!checkOdeBudget(c, budget) || ySol[i].is_null())
            return false;
        const Expr dyi = c.diff(ySol[i], x);
        if (dyi.is_null())
            return false;
        keel::Array<Expr> rhsTerms;
        for (keel::usize j = 0; j < n; ++j) {
            if (!c.is_zero(A.at(i, j)) && !c.is_zero(ySol[j]))
                rhsTerms.push_back(c.mul({A.at(i, j), ySol[j]}));
        }
        if (!f.empty() && !f[i].is_null() && !c.is_zero(f[i]))
            rhsTerms.push_back(f[i]);
        const Expr rhs = rhsTerms.empty() ? c.zero() : c.add(rhsTerms);
        const Expr residual = c.add({dyi, c.neg(rhs)});
        if (!isZeroSimp(c, residual)) {
            const Expr ratRes = simplify_rational_expr(c, c.simplify(residual));
            if (ratRes.is_null() || !c.is_zero(ratRes))
                return false;
        }
    }
    return true;
}

} // namespace

OdeSystemResult dsolve_system1_linear(Ctx &c, const SymMatrix &A,
                                    keel::ArrayRef<Expr> f, Expr x,
                                    Budget *budget)
{
    OdeSystemResult out;
    if (!A.is_square() || A.empty() || x.is_null() ||
        c.kind(x) != NodeKind::Symbol) {
        out.reason.assign("invalid matrix or independent variable");
        return out;
    }
    const keel::usize n = A.rows();
    if (!f.empty() && f.size() != n) {
        out.reason.assign("forcing vector dimension mismatch");
        return out;
    }
    for (keel::usize r = 0; r < n; ++r) {
        for (keel::usize col = 0; col < n; ++col) {
            if (A.at(r, col).is_null() || mentionsSym(c, A.at(r, col), x)) {
                out.reason.assign("matrix A must have x-independent constant entries");
                return out;
            }
        }
    }

    const SymMatrix Phi = detail::mat_or_empty(matrix_exp(c, A, x, budget));
    if (Phi.empty()) {
        out.reason.assign("could not construct fundamental matrix exp(A*x)");
        return out;
    }

    keel::Array<Expr> cVec(n);
    for (keel::usize i = 0; i < n; ++i)
        cVec[i] = c.symbol(keel::format("C{}", i + 1));

    const SymMatrix yHomMat = Phi.mul(c, SymMatrix::column(cVec));
    keel::Array<Expr> ySol(n, c.zero());
    for (keel::usize i = 0; i < n; ++i)
        ySol[i] = simplify(c, yHomMat.at(i, 0), budget);

    bool hasForcing = false;
    for (const Expr &fi : f) {
        if (fi.is_null()) {
            out.reason.assign("null entry in forcing vector");
            return out;
        }
        if (!c.is_zero(fi))
            hasForcing = true;
    }

    if (hasForcing) {
        // Variation of Parameters with Phi(x)^(-1) = exp(-A*x) = Phi(-x):
        // y_p(x) = Phi(x) * int Phi(-x) * f(x) dx
        const SymMatrix PhiInv = Phi.subs(c, x, c.neg(x));
        const SymMatrix integrandMat = PhiInv.mul(c, SymMatrix::column(f));
        SymMatrix intVec(n, 1, c.zero());
        for (keel::usize i = 0; i < n; ++i) {
            const Expr term = simplify(c, integrandMat.at(i, 0), budget);
            if (c.is_zero(term))
                continue;
            const auto ant = integrate(c, term, x, budget);
            if (!ant.is_proved()) {
                out.reason.assign("could not integrate Variation of Parameters term");
                return out;
            }
            intVec.at(i, 0) = ant.antideriv;
        }
        const SymMatrix ypMat = Phi.mul(c, intVec);
        for (keel::usize i = 0; i < n; ++i) {
            ySol[i] = simplify(c, c.add({ySol[i], ypMat.at(i, 0)}), budget);
        }
    }

    if (!verifyOdeSystem1Linear(c, ySol, A, f, x, budget)) {
        out.reason.assign("system ODE solution failed certificate verification");
        return out;
    }

    out.status = OdeSystemResult::Status::Proved;
    out.y = keel::move(ySol);
    out.fundamental = Phi;
    return out;
}

OdeSystemResult dsolve_system1_linear(Ctx &c, const SymMatrix &A, Expr x,
                                    Budget *budget)
{
    return dsolve_system1_linear(c, A, {}, x, budget);
}

OdeSystemResult dsolve_system1_linear_ivp(Ctx &c, const SymMatrix &A,
                                       keel::ArrayRef<Expr> f, Expr x,
                                       Expr x0, keel::ArrayRef<Expr> y0,
                                       Budget *budget)
{
    OdeSystemResult out;
    if (!A.is_square() || A.empty() || x.is_null() || x0.is_null() ||
        y0.size() != A.rows()) {
        out.reason.assign("invalid IVP arguments");
        return out;
    }
    const keel::usize n = A.rows();
    for (const Expr &yi0 : y0) {
        if (yi0.is_null()) {
            out.reason.assign("null initial value");
            return out;
        }
    }

    OdeSystemResult gen = dsolve_system1_linear(c, A, f, x, budget);
    if (!gen.is_proved())
        return gen;

    // Extract particular solution y_p(x) by setting C1 = ... = Cn = 0
    keel::Array<Expr> yp(n);
    for (keel::usize i = 0; i < n; ++i) {
        Expr e = gen.y[i];
        for (keel::usize j = 0; j < n; ++j)
            e = c.subs(e, c.symbol(keel::format("C{}", j + 1)), c.zero());
        yp[i] = simplify(c, e, budget);
    }

    // At x = x0: Phi(x0) * C + y_p(x0) = y0
    // Since Phi(x)^(-1) = Phi(-x), C = Phi(-x0) * (y0 - y_p(x0)) and
    // Phi(x) * C = Phi(x - x0) * (y0 - y_p(x0)).
    SymMatrix delta0(n, 1, c.zero());
    for (keel::usize i = 0; i < n; ++i) {
        const Expr ypAt0 = c.subs(yp[i], x, x0);
        delta0.at(i, 0) = simplify(c, c.add({y0[i], c.neg(ypAt0)}), budget);
    }

    const Expr shiftedX = c.add({x, c.neg(x0)});
    const SymMatrix PhiShifted = gen.fundamental.subs(c, x, shiftedX);
    const SymMatrix yHomIVP = PhiShifted.mul(c, delta0);

    keel::Array<Expr> yIVP(n);
    for (keel::usize i = 0; i < n; ++i) {
        yIVP[i] = simplify(c, c.add({yHomIVP.at(i, 0), yp[i]}), budget);
    }

    if (!verifyOdeSystem1Linear(c, yIVP, A, f, x, budget)) {
        out.reason.assign("IVP system solution failed ODE certificate");
        return out;
    }
    for (keel::usize i = 0; i < n; ++i) {
        const Expr atX0 = c.subs(yIVP[i], x, x0);
        if (!isZeroSimp(c, c.add({atX0, c.neg(y0[i])}))) {
            out.reason.assign("IVP system solution failed initial condition at x0");
            return out;
        }
    }

    out.status = OdeSystemResult::Status::Proved;
    out.y = keel::move(yIVP);
    out.fundamental = keel::move(gen.fundamental);
    return out;
}

OdeSystemResult dsolve_system1_linear_ivp(Ctx &c, const SymMatrix &A, Expr x,
                                       Expr x0, keel::ArrayRef<Expr> y0,
                                       Budget *budget)
{
    return dsolve_system1_linear_ivp(c, A, {}, x, x0, y0, budget);
}

// ============================================================================
// 2nd-Order Nonlinear ODE Solver with Order Reduction
// ============================================================================

namespace {

bool verifyOde2Nonlinear(Ctx &c, Expr yCand, Expr rhs, Expr x, Expr y, Expr dy)
{
    if (yCand.is_null())
        return false;
    const Expr d1 = c.diff(yCand, x);
    if (d1.is_null())
        return false;
    const Expr d2 = c.diff(d1, x);
    if (d2.is_null())
        return false;
    Expr rhsSub = c.subs(rhs, y, yCand);
    rhsSub = c.subs(rhsSub, dy, d1);
    const Expr res = c.add({d2, c.neg(rhsSub)});
    return isZeroSimp(c, res);
}

} // namespace

OdeResult dsolve2_nonlinear(Ctx &c, Expr rhs, Expr x, Expr y, Expr dy,
                           Budget *budget)
{
    OdeResult out;
    if (rhs.is_null() || x.is_null() || y.is_null() || dy.is_null() ||
        c.kind(x) != NodeKind::Symbol || c.kind(y) != NodeKind::Symbol ||
        c.kind(dy) != NodeKind::Symbol) {
        out.reason.assign("invalid input arguments");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr C2 = c.symbol("C2");

    // Case 1: Dependent variable y missing (`y'' = F(x, y')`).
    // Substitute p(x) = y'(x) -> p'(x) = F(x, p), then y(x) = int p(x) dx + C2.
    if (!mentionsSym(c, rhs, y)) {
        const OdeResult pSol = dsolve1(c, rhs, x, dy, budget);
        if (pSol.is_proved()) {
            const RationalIntegral intP = integrate(c, pSol.y, x, budget);
            if (intP.is_proved()) {
                const Expr yCand = c.simplify(c.add({intP.antideriv, C2}));
                if (verifyOde2Nonlinear(c, yCand, rhs, x, y, dy)) {
                    out.status = OdeResult::Status::Proved;
                    out.y = yCand;
                    return out;
                }
            }
        }
    }

    // Case 2: Independent variable x missing / autonomous (`y'' = F(y, y')`).
    // Substitute y' = p(y), y'' = p * dp/dy -> dp/dy = F(y, p) / p,
    // then solve separable dy/dx = p(y) -> int (1 / p(y)) dy = x + C2.
    if (!mentionsSym(c, rhs, x)) {
        const Expr dpDyRhs = c.simplify(c.div(rhs, dy));
        const OdeResult pSol = dsolve1(c, dpDyRhs, y, dy, budget);
        if (pSol.is_proved() && !isZeroSimp(c, pSol.y)) {
            // Try both pSol.y as-is and with C1 replaced by 0 if symbolic C1
            // blocks rational integration, though general solution keeps C1.
            const Expr invP = c.pow(pSol.y, c.number(keel::i64{-1}));
            const RationalIntegral intY = integrate(c, invP, y, budget);
            if (intY.is_proved()) {
                const Expr impEq =
                    c.add({intY.antideriv, c.neg(c.add({x, C2}))});
                const keel::Array<Expr> ySols =
                    solve_symbolic(c, impEq, y, budget);
                for (const Expr &cand : ySols) {
                    const Expr simpCand = c.simplify(cand);
                    if (verifyOde2Nonlinear(c, simpCand, rhs, x, y, dy)) {
                        out.status = OdeResult::Status::Proved;
                        out.y = simpCand;
                        return out;
                    }
                }
            }
        }
    }

    out.reason.assign("2nd-order nonlinear ODE outside supported reduction classes or uncertified");
    return out;
}

OdeResult dsolve2_nonlinear_ivp(Ctx &c, Expr rhs, Expr x, Expr y, Expr dy,
                              Expr x0, Expr y0, Expr dy0, Budget *budget)
{
    OdeResult out;
    if (rhs.is_null() || x.is_null() || y.is_null() || dy.is_null() ||
        x0.is_null() || y0.is_null() || dy0.is_null()) {
        out.reason.assign("invalid IVP input arguments");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    auto verifyIVP2 = [&](Expr yCand) -> bool {
        if (!verifyOde2Nonlinear(c, yCand, rhs, x, y, dy))
            return false;
        const Expr atX0 = c.subs(yCand, x, x0);
        const Expr dyExpr = c.diff(yCand, x);
        if (atX0.is_null() || dyExpr.is_null())
            return false;
        const Expr dyAtX0 = c.subs(dyExpr, x, x0);
        if (dyAtX0.is_null())
            return false;
        return isZeroSimp(c, c.add({atX0, c.neg(y0)})) &&
               isZeroSimp(c, c.add({dyAtX0, c.neg(dy0)}));
    };

    // Stage-wise IVP reduction 1: Missing y (`y'' = F(x, y')`)
    // Solve p'(x) = F(x, p), p(x0) = dy0 first, then y(x) = y0 + int_{x0}^x p(t) dt.
    if (!mentionsSym(c, rhs, y)) {
        const OdeResult pIVP = dsolve1_ivp(c, rhs, x, dy, x0, dy0, budget);
        if (pIVP.is_proved()) {
            const RationalIntegral intP = integrate(c, pIVP.y, x, budget);
            if (intP.is_proved()) {
                const Expr F0 = c.subs(intP.antideriv, x, x0);
                if (!F0.is_null()) {
                    const Expr yCand =
                        c.simplify(c.add({y0, intP.antideriv, c.neg(F0)}));
                    if (verifyIVP2(yCand)) {
                        out.status = OdeResult::Status::Proved;
                        out.y = yCand;
                        return out;
                    }
                }
            }
        }
    }

    // Stage-wise IVP reduction 2: Autonomous / missing x (`y'' = F(y, y')`)
    // Solve dp/dy = F(y, p)/p with p(y0) = dy0 first, then dy/dx = p(y) with y(x0) = y0.
    if (!mentionsSym(c, rhs, x)) {
        if (isZeroSimp(c, dy0) &&
            isZeroSimp(c, c.subs(c.subs(rhs, y, y0), dy, dy0))) {
            // Equilibrium solution y(x) == y0
            if (verifyIVP2(y0)) {
                out.status = OdeResult::Status::Proved;
                out.y = y0;
                return out;
            }
        }
        const Expr dpDyRhs = c.simplify(c.div(rhs, dy));
        const OdeResult pIVP = dsolve1_ivp(c, dpDyRhs, y, dy, y0, dy0, budget);
        if (pIVP.is_proved()) {
            const OdeResult yIVP =
                dsolve1_ivp(c, pIVP.y, x, y, x0, y0, budget);
            if (yIVP.is_proved() && verifyIVP2(yIVP.y)) {
                out.status = OdeResult::Status::Proved;
                out.y = yIVP.y;
                return out;
            }
        }
    }

    // Fallback: solve general 2-parameter family and substitute C1, C2
    const OdeResult gen = dsolve2_nonlinear(c, rhs, x, y, dy, budget);
    if (gen.is_proved()) {
        const Expr C1 = c.symbol("C1");
        const Expr C2 = c.symbol("C2");
        const Expr dGen = c.diff(gen.y, x);
        if (!dGen.is_null()) {
            const Expr eq1 = c.add({c.subs(gen.y, x, x0), c.neg(y0)});
            const Expr eq2 = c.add({c.subs(dGen, x, x0), c.neg(dy0)});
            const auto pairs = solve_system_2(c, eq1, eq2, C1, C2, budget);
            for (const auto &pr : pairs) {
                Expr yCand = c.subs(gen.y, C1, pr.first);
                yCand = c.simplify(c.subs(yCand, C2, pr.second));
                if (verifyIVP2(yCand)) {
                    out.status = OdeResult::Status::Proved;
                    out.y = yCand;
                    return out;
                }
            }
        }
    }

    out.reason.assign("unable to solve or certify 2nd-order nonlinear IVP");
    return out;
}

// ============================================================================
// 2nd-Order Variable-Coefficient Special-Function ODE Solver & Series Solver
// ============================================================================

namespace {

bool hasLeadingNegativeCoeff(const Ctx &c, Expr e)
{
    if (e.is_null())
        return false;
    if (c.kind(e) == NodeKind::Number)
        return c.number_value(e).signum() < 0;
    if (c.kind(e) == NodeKind::Mul && c.child_count(e) > 0 &&
        c.kind(c.child(e, 0)) == NodeKind::Number)
        return c.number_value(c.child(e, 0)).signum() < 0;
    return c.is_assumed_negative(e);
}

Expr pickPreferredParamRoot(const Ctx &c, keel::ArrayRef<Expr> roots)
{
    if (roots.empty())
        return Expr{};
    // 1. Prefer non-negative integer
    for (const Expr &r : roots) {
        if (c.kind(r) == NodeKind::Number &&
            c.number_value(r).den() == BigInt(1) &&
            c.number_value(r).signum() >= 0)
            return r;
    }
    // 2. Prefer non-negative rational
    for (const Expr &r : roots) {
        if (c.kind(r) == NodeKind::Number && c.number_value(r).signum() >= 0)
            return r;
    }
    // 3. Prefer shorter / positive symbolic expression without leading '-'
    Expr best;
    for (const Expr &r : roots) {
        if (hasLeadingNegativeCoeff(c, r))
            continue;
        if (best.is_null() || c.expr_cost(r) < c.expr_cost(best))
            best = r;
    }
    return best.is_null() ? roots.front() : best;
}

Expr principalSqrtExpr(Ctx &c, Expr val, Budget *budget)
{
    const Expr sVal = c.simplify(val);
    if (isZeroSimp(c, sVal))
        return c.zero();
    const Expr sSym = c.symbol("_ode_sp_s");
    const Expr eq =
        c.add({c.pow(sSym, c.number(keel::i64{2})), c.neg(sVal)});
    const keel::Array<Expr> roots = solve_symbolic(c, eq, sSym, budget);
    const Expr picked = pickPreferredParamRoot(c, roots);
    if (!picked.is_null())
        return c.simplify(picked);
    return c.simplify(
        c.pow(sVal, c.number(Rational(keel::i64{1}, BigInt(2)))));
}

bool exactInt64CubeRoot(keel::i64 v, keel::i64 &out)
{
    if (v < 0)
        return false;
    if (v == 0 || v == 1) {
        out = v;
        return true;
    }
    keel::i64 lo = 1;
    keel::i64 hi = 2000000;
    while (lo <= hi) {
        const keel::i64 mid = lo + (hi - lo) / 2;
        const keel::i64 sq = mid * mid;
        if (mid > 0 && sq > v / mid) {
            hi = mid - 1;
        } else {
            const keel::i64 cb = sq * mid;
            if (cb == v) {
                out = mid;
                return true;
            }
            if (cb < v)
                lo = mid + 1;
            else
                hi = mid - 1;
        }
    }
    return false;
}

Expr realCubeRootExpr(Ctx &c, Expr val)
{
    const Expr sVal = c.simplify(val);
    if (isZeroSimp(c, sVal))
        return c.zero();
    const Expr oneThird = c.number(Rational(keel::i64{1}, BigInt(3)));
    if (c.kind(sVal) == NodeKind::Number) {
        const Rational r = c.number_value(sVal);
        const keel::i32 sgn = r.signum() < 0 ? -1 : 1;
        const Rational absR = r.abs();
        keel::i64 numInt = 0;
        keel::i64 denInt = 0;
        keel::i64 numRt = 0;
        keel::i64 denRt = 0;
        if (detail::fits_i64_into(absR.num(), numInt) && detail::fits_i64_into(absR.den(), denInt) &&
            exactInt64CubeRoot(numInt, numRt) &&
            exactInt64CubeRoot(denInt, denRt) && denRt > 0) {
            return c.number(Rational(sgn * numRt, BigInt(denRt)));
        }
        const Expr posPow = c.pow(c.number(absR), oneThird);
        return sgn < 0 ? c.neg(posPow) : posPow;
    }
    if (hasLeadingNegativeCoeff(c, sVal))
        return c.neg(realCubeRootExpr(c, c.neg(sVal)));
    return c.simplify(c.pow(sVal, oneThird));
}

bool tryLiouvilleSecondSolution(Ctx &c, Expr a, Expr b, Expr d, Expr y1, Expr x,
                                Budget *budget, Expr &y2Out)
{
    if (y1.is_null() || isZeroSimp(c, y1))
        return false;
    const Expr P = c.simplify(c.div(b, a));
    const RationalIntegral intP = integrate(c, P, x, budget);
    if (!intP.is_proved())
        return false;
    const Expr W = expOfIntegral(c, c.neg(intP.antideriv));
    const Expr integrand =
        c.simplify(c.div(W, c.pow(y1, c.number(keel::i64{2}))));
    const RationalIntegral intW = integrate(c, integrand, x, budget);
    if (!intW.is_proved())
        return false;
    const Expr cand = c.simplify(c.mul({y1, intW.antideriv}));
    if (!cand.is_null() && !isZeroSimp(c, cand) &&
        verifyOde2(c, cand, a, b, d, c.zero(), x)) {
        y2Out = cand;
        return true;
    }
    return false;
}

bool attachParticularAndCertify(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                                Expr y1, Expr y2, Budget *budget,
                                OdeResult &out)
{
    const Expr C1 = c.symbol("C1");
    const Expr C2 = c.symbol("C2");
    const Expr yh = y2.is_null()
                        ? c.simplify(c.mul({C1, y1}))
                        : c.simplify(c.add({c.mul({C1, y1}), c.mul({C2, y2})}));
    if (isZeroSimp(c, f)) {
        if (verifyOde2(c, yh, a, b, d, c.zero(), x)) {
            out.status = OdeResult::Status::Proved;
            out.y = yh;
            return true;
        }
        return false;
    }

    Expr yp;
    bool foundYp = tryUndeterminedCoeffs(c, a, b, d, f, x, budget, yp) &&
                   verifyOde2(c, yp, a, b, d, f, x);
    if (!foundYp && !y2.is_null()) {
        const Expr dy1 = c.diff(y1, x);
        const Expr dy2 = c.diff(y2, x);
        const Expr W =
            c.simplify(c.add({c.mul({y1, dy2}), c.neg(c.mul({dy1, y2}))}));
        if (!isZeroSimp(c, W)) {
            const Expr aW = c.simplify(c.mul({a, W}));
            const Expr int1 = c.simplify(c.neg(c.div(c.mul({y2, f}), aW)));
            const Expr int2 = c.simplify(c.div(c.mul({y1, f}), aW));
            const RationalIntegral u1 = integrate(c, int1, x, budget);
            const RationalIntegral u2 = integrate(c, int2, x, budget);
            if (u1.is_proved() && u2.is_proved()) {
                yp = c.simplify(
                    c.add({c.mul({u1.antideriv, y1}), c.mul({u2.antideriv, y2})}));
                foundYp = verifyOde2(c, yp, a, b, d, f, x);
            }
        }
    }
    if (!foundYp)
        return false;

    const Expr yTotal = c.simplify(c.add({yh, yp}));
    if (verifyOde2(c, yTotal, a, b, d, f, x)) {
        out.status = OdeResult::Status::Proved;
        out.y = yTotal;
        return true;
    }
    return false;
}

} // namespace

OdeResult dsolve2_special(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                         Budget *budget)
{
    OdeResult out;
    if (a.is_null() || b.is_null() || d.is_null() || f.is_null() || x.is_null()) {
        out.reason.assign("null input expression");
        return out;
    }
    if (isZeroSimp(c, a)) {
        out.reason.assign("leading coefficient a(x) must be non-zero");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr two = c.number(keel::i64{2});
    const Expr P = c.simplify(c.div(b, a));
    const Expr Q = c.simplify(c.div(d, a));
    const Expr fNorm = c.simplify(c.div(f, a));

    // 0. Constant-coefficient reduction after dividing by a(x)
    if (!mentionsSym(c, P, x) && !mentionsSym(c, Q, x)) {
        return dsolve2_linear(c, c.one(), P, Q, fNorm, x, budget);
    }

    // 1. Airy and shifted/scaled Airy ODE:
    //    y'' + (q1*x + q0)*y = fNorm  (with P == 0 and q1 != 0 constant in x)
    if (isZeroSimp(c, P)) {
        const Expr q1 = c.simplify(c.diff(Q, x));
        if (!q1.is_null() && !isZeroSimp(c, q1) && !mentionsSym(c, q1, x)) {
            const Expr q0 = c.simplify(c.add({Q, c.neg(c.mul({q1, x}))}));
            if (!q0.is_null() && !mentionsSym(c, q0, x)) {
                const Expr k = c.simplify(c.neg(q1));
                const Expr alpha = realCubeRootExpr(c, k);
                const Expr shift = c.simplify(c.add({x, c.div(q0, q1)}));
                const Expr z = c.simplify(c.mul({alpha, shift}));
                const Expr y1 = c.func("airyAi", z);
                const Expr y2 = c.func("airyBi", z);
                if (attachParticularAndCertify(c, a, b, d, f, x, y1, y2, budget,
                                               out))
                    return out;
            }
        }
    }

    // 2. Bessel, Modified Bessel, Lommel/Spherical Bessel, and Euler-Cauchy ODEs:
    //    x*P(x) = p0 (constant in x) and x^2*Q(x) = A*x^2 + C (A, C constants in x)
    {
        const Expr p0 = c.simplify(c.mul({x, P}));
        if (!p0.is_null() && !mentionsSym(c, p0, x)) {
            const Expr x2 = c.pow(x, two);
            const Expr Q2 = c.expand(c.simplify(c.mul({x2, Q})));
            if (!Q2.is_null()) {
                if (!mentionsSym(c, Q2, x)) {
                    const Expr fEC = c.simplify(c.mul({x2, fNorm}));
                    return dsolve2_euler_cauchy(c, c.one(), p0, Q2, fEC, x,
                                              budget);
                }
                const Expr C = c.simplify(c.subs(Q2, x, c.zero()));
                if (!C.is_null() && !mentionsSym(c, C, x)) {
                    const Expr A =
                        c.simplify(c.div(c.add({Q2, c.neg(C)}), x2));
                    if (!A.is_null() && !isZeroSimp(c, A) &&
                        !mentionsSym(c, A, x)) {
                        const Expr beta = c.simplify(
                            c.div(c.add({c.one(), c.neg(p0)}), two));
                        const Expr nuSq =
                            c.simplify(c.add({c.pow(beta, two), c.neg(C)}));
                        const Expr nu = principalSqrtExpr(c, nuSq, budget);
                        const Expr xBeta = c.pow(x, beta);
                        Expr y1, y2;
                        if (hasLeadingNegativeCoeff(c, A)) {
                            const Expr omega =
                                principalSqrtExpr(c, c.neg(A), budget);
                            const Expr z = c.simplify(c.mul({omega, x}));
                            y1 = c.simplify(
                                c.mul({xBeta, c.func("besseli", nu, z)}));
                            y2 = c.simplify(
                                c.mul({xBeta, c.func("besselk", nu, z)}));
                        } else {
                            const Expr omega = principalSqrtExpr(c, A, budget);
                            const Expr z = c.simplify(c.mul({omega, x}));
                            y1 = c.simplify(
                                c.mul({xBeta, c.func("besselj", nu, z)}));
                            y2 = c.simplify(
                                c.mul({xBeta, c.func("bessely", nu, z)}));
                        }
                        if (attachParticularAndCertify(c, a, b, d, f, x, y1, y2,
                                                       budget, out))
                            return out;
                    }
                }
            }
        }
    }

    // 3. Legendre and Chebyshev 1st & 2nd kind ODEs:
    //    (1 - x^2)*y'' + beta1*x*y' + D1*y = 0
    {
        const Expr omx2 = c.add({c.one(), c.neg(c.pow(x, two))});
        const Expr B1 = c.simplify(c.mul({omx2, P}));
        const Expr D1 = c.simplify(c.mul({omx2, Q}));
        const Expr beta1 = c.simplify(c.div(B1, x));
        if (!beta1.is_null() && !D1.is_null() && !mentionsSym(c, beta1, x) &&
            !mentionsSym(c, D1, x) && c.kind(beta1) == NodeKind::Number) {
            const Rational bVal = c.number_value(beta1);
            if (bVal == Rational(keel::i64{-2})) {
                // Legendre's ODE: (1 - x^2)*y'' - 2*x*y' + n*(n + 1)*y = 0
                const Expr nSym = c.symbol("_ode_leg_n");
                const Expr eq =
                    c.add({c.pow(nSym, two), nSym, c.neg(D1)});
                const keel::Array<Expr> roots =
                    solve_symbolic(c, eq, nSym, budget);
                const Expr nRoot = pickPreferredParamRoot(c, roots);
                if (!nRoot.is_null()) {
                    const Expr y1 =
                        c.simplify(c.func("legendreP", nRoot, x));
                    Expr y2;
                    if (c.kind(nRoot) == NodeKind::Number &&
                        c.number_value(nRoot).den() == BigInt(1) &&
                        c.number_value(nRoot).signum() >= 0) {
                        if (c.is_zero(nRoot)) {
                            y2 = c.func("atanh", x);
                        } else {
                            // Q_n(x) = P_n(x) * atanh(x) + q(x)
                            // where (1 - x^2)*q'' - 2*x*q' + n*(n+1)*q = -2*P_n'(x)
                            Expr qPoly;
                            const Expr rhsQ = c.simplify(
                                c.neg(c.mul({two, c.diff(y1, x)})));
                            if (tryUndeterminedCoeffs(
                                    c, omx2,
                                    c.mul({c.number(keel::i64{-2}), x}), D1,
                                    rhsQ, x, budget, qPoly)) {
                                const Expr cand2 = c.simplify(c.add(
                                    {c.mul({y1, c.func("atanh", x)}), qPoly}));
                                if (verifyOde2(c, cand2, a, b, d, c.zero(), x))
                                    y2 = cand2;
                            }
                        }
                    }
                    if (attachParticularAndCertify(c, a, b, d, f, x, y1, y2,
                                                   budget, out))
                        return out;
                }
            } else if (bVal == Rational(keel::i64{-1})) {
                // Chebyshev 1st kind ODE: (1 - x^2)*y'' - x*y' + n^2*y = 0
                Expr y1, y2;
                if (isZeroSimp(c, D1)) {
                    y1 = c.one();
                    y2 = c.func("asin", x);
                } else {
                    const Expr nRoot = principalSqrtExpr(c, D1, budget);
                    y1 = c.simplify(c.func("chebyshevT", nRoot, x));
                    const Expr sqrtOmx2 = c.pow(
                        omx2, c.number(Rational(keel::i64{1}, BigInt(2))));
                    const Expr nm1 =
                        c.add({nRoot, c.number(keel::i64{-1})});
                    y2 = c.simplify(
                        c.mul({sqrtOmx2, c.func("chebyshevU", nm1, x)}));
                }
                if (attachParticularAndCertify(c, a, b, d, f, x, y1, y2, budget,
                                               out))
                    return out;
            } else if (bVal == Rational(keel::i64{-3})) {
                // Chebyshev 2nd kind ODE: (1 - x^2)*y'' - 3*x*y' + n*(n + 2)*y = 0
                const Expr nSym = c.symbol("_ode_cheb2_n");
                const Expr eq = c.add(
                    {c.pow(nSym, two), c.mul({two, nSym}), c.neg(D1)});
                const keel::Array<Expr> roots =
                    solve_symbolic(c, eq, nSym, budget);
                const Expr nRoot = pickPreferredParamRoot(c, roots);
                if (!nRoot.is_null()) {
                    const Expr y1 =
                        c.simplify(c.func("chebyshevU", nRoot, x));
                    const Expr invSqrtOmx2 = c.pow(
                        omx2, c.number(Rational(keel::i64{-1}, BigInt(2))));
                    const Expr np1 = c.add({nRoot, c.one()});
                    const Expr y2 = c.simplify(
                        c.mul({invSqrtOmx2, c.func("chebyshevT", np1, x)}));
                    if (attachParticularAndCertify(c, a, b, d, f, x, y1, y2,
                                                   budget, out))
                        return out;
                }
            }
        }
    }

    // 4. Hermite's ODE: y'' - 2*x*y' + 2*n*y = 0
    {
        const Expr pOverX = c.simplify(c.div(P, x));
        if (!pOverX.is_null() && !mentionsSym(c, pOverX, x) &&
            !mentionsSym(c, Q, x) && c.kind(pOverX) == NodeKind::Number &&
            c.number_value(pOverX) == Rational(keel::i64{-2})) {
            const Expr nOrder = c.simplify(c.div(Q, two));
            const Expr y1 = c.simplify(c.func("hermiteH", nOrder, x));
            Expr y2;
            if (c.kind(nOrder) == NodeKind::Number &&
                c.number_value(nOrder).den() == BigInt(1) &&
                c.number_value(nOrder).signum() >= 0) {
                if (c.is_zero(nOrder)) {
                    y2 = c.func("erfi", x);
                } else {
                    // y2 = y1 * sqrt(pi)/2 * erfi(x) + exp(x^2) * q(x)
                    // where q'' + 2*x*q' + (Q + 2)*q = -2*y1'
                    Expr qPoly;
                    const Expr rhsQ =
                        c.simplify(c.neg(c.mul({two, c.diff(y1, x)})));
                    if (tryUndeterminedCoeffs(c, c.one(), c.mul({two, x}),
                                              c.add({Q, two}), rhsQ, x, budget,
                                              qPoly)) {
                        const Expr sqrtPiHalf = c.mul(
                            {c.number(Rational(keel::i64{1}, BigInt(2))),
                             c.pow(c.symbol("pi"),
                                   c.number(Rational(keel::i64{1},
                                                     BigInt(2))))});
                        const Expr cand2 = c.simplify(c.add(
                            {c.mul({y1, sqrtPiHalf, c.func("erfi", x)}),
                             c.mul({c.func("exp", c.pow(x, two)), qPoly})}));
                        if (verifyOde2(c, cand2, a, b, d, c.zero(), x))
                            y2 = cand2;
                    }
                }
            }
            if (attachParticularAndCertify(c, a, b, d, f, x, y1, y2, budget,
                                           out))
                return out;
        }
    }

    // 5. Laguerre's ODE: x*y'' + (1 - x)*y' + n*y = 0
    {
        const Expr xP = c.simplify(c.mul({x, P}));
        const Expr xQ = c.simplify(c.mul({x, Q}));
        const Expr oneMinusX = c.add({c.one(), c.neg(x)});
        if (!xP.is_null() && !xQ.is_null() &&
            isZeroSimp(c, c.add({xP, c.neg(oneMinusX)})) &&
            !mentionsSym(c, xQ, x)) {
            const Expr nOrder = xQ;
            const Expr y1 = c.simplify(c.func("laguerreL", nOrder, x));
            Expr y2;
            if (c.kind(nOrder) == NodeKind::Number &&
                c.number_value(nOrder).den() == BigInt(1) &&
                c.number_value(nOrder).signum() >= 0) {
                if (c.is_zero(nOrder)) {
                    y2 = c.func("Ei", x);
                } else {
                    // y2 = y1 * Ei(x) + exp(x) * q(x)
                    // where x*q'' + (x + 1)*q' + (n + 1)*q = -2*y1'
                    Expr qPoly;
                    const Expr rhsQ =
                        c.simplify(c.neg(c.mul({two, c.diff(y1, x)})));
                    if (tryUndeterminedCoeffs(
                            c, x, c.add({x, c.one()}),
                            c.add({nOrder, c.one()}), rhsQ, x, budget, qPoly)) {
                        const Expr cand2 = c.simplify(c.add(
                            {c.mul({y1, c.func("Ei", x)}),
                             c.mul({c.func("exp", x), qPoly})}));
                        if (verifyOde2(c, cand2, a, b, d, c.zero(), x))
                            y2 = cand2;
                    }
                }
            }
            if (attachParticularAndCertify(c, a, b, d, f, x, y1, y2, budget,
                                           out))
                return out;
        }
    }

    // 5b. Kummer's confluent hypergeometric ODE:
    //     x*y'' + (bK - lambda*x)*y' - lambda*aK*y = 0
    {
        const Expr xP = c.expand(c.simplify(c.mul({x, P})));
        const Expr xQ = c.simplify(c.mul({x, Q}));
        if (!xP.is_null() && !xQ.is_null() && !mentionsSym(c, xQ, x)) {
            const Expr dpDx = c.simplify(c.diff(xP, x));
            if (!dpDx.is_null() && !isZeroSimp(c, dpDx) &&
                !mentionsSym(c, dpDx, x)) {
                const Expr lambda = c.simplify(c.neg(dpDx));
                const Expr bK =
                    c.simplify(c.add({xP, c.mul({lambda, x})}));
                if (!bK.is_null() && !mentionsSym(c, bK, x)) {
                    const Expr aK =
                        c.simplify(c.neg(c.div(xQ, lambda)));
                    const Expr z = c.simplify(c.mul({lambda, x}));
                    const bool bIsInt =
                        c.kind(bK) == NodeKind::Number &&
                        c.number_value(bK).den() == BigInt(1);
                    const bool bIsNonPosInt =
                        bIsInt && c.number_value(bK).signum() <= 0;
                    Expr y1, y2;
                    if (!bIsNonPosInt) {
                        y1 = c.simplify(c.func("hypergeom1F1", {aK, bK, z}));
                    }
                    if (!bIsInt) {
                        const Expr a2 = c.simplify(
                            c.add({aK, c.neg(bK), c.one()}));
                        const Expr b2 = c.simplify(
                            c.add({c.number(keel::i64{2}), c.neg(bK)}));
                        const Expr xPow = c.pow(
                            x, c.simplify(c.add({c.one(), c.neg(bK)})));
                        y2 = c.simplify(c.mul(
                            {xPow, c.func("hypergeom1F1", {a2, b2, z})}));
                    } else if (!y1.is_null()) {
                        tryLiouvilleSecondSolution(c, a, b, d, y1, x, budget,
                                                   y2);
                    }
                    if (y1.is_null() && !y2.is_null()) {
                        y1 = y2;
                        y2 = Expr();
                    }
                    if (!y1.is_null() &&
                        attachParticularAndCertify(c, a, b, d, f, x, y1, y2,
                                                   budget, out))
                        return out;
                }
            }
        }
    }

    // 5c. Gauss's hypergeometric ODE:
    //     x*(1 - x)*y'' + (cG - (aG + bG + 1)*x)*y' - aG*bG*y = 0
    {
        const Expr x1mx = c.mul({x, c.add({c.one(), c.neg(x)})});
        const Expr BG = c.expand(c.simplify(c.mul({x1mx, P})));
        const Expr DG = c.simplify(c.mul({x1mx, Q}));
        if (!BG.is_null() && !DG.is_null() && !mentionsSym(c, DG, x)) {
            const Expr dBdx = c.simplify(c.diff(BG, x));
            if (!dBdx.is_null() && !mentionsSym(c, dBdx, x)) {
                const Expr cG = c.simplify(c.subs(BG, x, c.zero()));
                if (!cG.is_null() && !mentionsSym(c, cG, x)) {
                    const Expr apb = c.simplify(
                        c.add({c.neg(dBdx), c.number(keel::i64{-1})}));
                    const Expr abProd = c.simplify(c.neg(DG));
                    const Expr tSym = c.symbol("_ode_hg_t");
                    const Expr eq = c.add({
                        c.pow(tSym, two),
                        c.neg(c.mul({apb, tSym})),
                        abProd});
                    const keel::Array<Expr> roots =
                        solve_symbolic(c, eq, tSym, budget);
                    if (!roots.empty()) {
                        Expr aG = roots[0];
                        Expr bG = roots.size() >= 2 ? roots[1] : roots[0];
                        if (c.kind(aG) == NodeKind::Number &&
                            c.kind(bG) == NodeKind::Number &&
                            c.number_value(bG) < c.number_value(aG)) {
                            keel::swap(aG, bG);
                        }
                        const bool cIsInt =
                            c.kind(cG) == NodeKind::Number &&
                            c.number_value(cG).den() == BigInt(1);
                        const bool cIsNonPosInt =
                            cIsInt && c.number_value(cG).signum() <= 0;
                        Expr y1, y2;
                        if (!cIsNonPosInt) {
                            y1 = c.simplify(
                                c.func("hypergeom2F1", {aG, bG, cG, x}));
                        }
                        if (!cIsInt) {
                            const Expr a2 = c.simplify(
                                c.add({aG, c.neg(cG), c.one()}));
                            const Expr b2 = c.simplify(
                                c.add({bG, c.neg(cG), c.one()}));
                            const Expr c2 = c.simplify(
                                c.add({c.number(keel::i64{2}), c.neg(cG)}));
                            const Expr xPow = c.pow(
                                x, c.simplify(c.add({c.one(), c.neg(cG)})));
                            y2 = c.simplify(c.mul({
                                xPow,
                                c.func("hypergeom2F1", {a2, b2, c2, x})}));
                        } else if (!y1.is_null()) {
                            tryLiouvilleSecondSolution(c, a, b, d, y1, x,
                                                       budget, y2);
                        }
                        if (y1.is_null() && !y2.is_null()) {
                            y1 = y2;
                            y2 = Expr();
                        }
                        if (!y1.is_null() &&
                            attachParticularAndCertify(c, a, b, d, f, x, y1, y2,
                                                       budget, out))
                            return out;
                    }
                }
            }
        }
    }

    // 6. General variable-coefficient 2nd-order linear ODE admitting a low-degree
    //    polynomial homogeneous solution y1(x) + Liouville reduction of order:
    {
        keel::Array<Expr> polyBasis;
        keel::Array<Expr> polyImages;
        keel::Array<Expr> rowAtoms;
        for (keel::i32 deg = 0; deg <= 4; ++deg) {
            const Expr phi =
                (deg == 0) ? c.one()
                           : c.pow(x, c.number(keel::as<keel::i64>(deg)));
            const Expr d1 = c.diff(phi, x);
            const Expr d2 = c.diff(d1, x);
            const Expr img = c.simplify(
                c.add({c.mul({a, d2}), c.mul({b, d1}), c.mul({d, phi})}));
            if (isZeroSimp(c, img)) {
                Expr y2;
                tryLiouvilleSecondSolution(c, a, b, d, phi, x, budget, y2);
                if (attachParticularAndCertify(c, a, b, d, f, x, phi, y2,
                                               budget, out))
                    return out;
            }
            polyBasis.push_back(phi);
            polyImages.push_back(img);
            keel::Array<keel::Pair<Expr, Expr>> terms;
            splitIntoBasisTerms(c, img, x, terms);
            for (const auto &kv : terms)
                addUniqueAtom(c, rowAtoms, kv.second);
        }
        if (!rowAtoms.empty() && rowAtoms.size() <= 12) {
            SymMatrix M =
                SymMatrix::zeros(c, rowAtoms.size(), polyBasis.size());
            for (keel::usize j = 0; j < polyBasis.size(); ++j) {
                keel::Array<keel::Pair<Expr, Expr>> terms;
                splitIntoBasisTerms(c, polyImages[j], x, terms);
                for (const auto &kv : terms) {
                    for (keel::usize r = 0; r < rowAtoms.size(); ++r) {
                        if (rowAtoms[r] == kv.second) {
                            M.at(r, j) =
                                c.simplify(c.add({M.at(r, j), kv.first}));
                            break;
                        }
                    }
                }
            }
            const keel::Array<SymMatrix> ns = nullspace(c, M, budget);
            if (!ns.empty()) {
                auto buildVecPoly = [&](const SymMatrix &v) {
                    keel::Array<Expr> terms;
                    for (keel::usize j = 0; j < polyBasis.size(); ++j) {
                        if (!c.is_zero(v.at(j, 0)))
                            terms.push_back(
                                c.mul({v.at(j, 0), polyBasis[j]}));
                    }
                    return terms.empty() ? c.zero() : c.simplify(c.add(terms));
                };
                const Expr y1 = buildVecPoly(ns[0]);
                Expr y2;
                if (ns.size() >= 2)
                    y2 = buildVecPoly(ns[1]);
                else
                    tryLiouvilleSecondSolution(c, a, b, d, y1, x, budget, y2);
                if (!isZeroSimp(c, y1) &&
                    attachParticularAndCertify(c, a, b, d, f, x, y1, y2, budget,
                                               out))
                    return out;
            }
        }
    }

    out.reason.assign("2nd-order variable-coefficient ODE outside supported special-function families");
    return out;
}

OdeResult dsolve2_special_ivp(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                            Expr x0, Expr y0, Expr dy0, Budget *budget)
{
    OdeResult gen = dsolve2_special(c, a, b, d, f, x, budget);
    if (!gen.is_proved())
        return gen;

    const Expr C1 = c.symbol("C1");
    const Expr C2 = c.symbol("C2");
    const Expr dyGen = c.diff(gen.y, x);

    const Expr yAt0 = c.simplify(c.subs(gen.y, x, x0));
    const Expr dyAt0 = c.simplify(c.subs(dyGen, x, x0));

    if (!mentionsSym(c, gen.y, C2)) {
        // 1-parameter polynomial family (e.g. orthogonal polynomial solution)
        const keel::Array<Expr> c1Sols =
            solve_symbolic(c, c.add({yAt0, c.neg(y0)}), C1, budget);
        for (const Expr &c1Val : c1Sols) {
            const Expr yIVP = c.simplify(c.subs(gen.y, C1, c1Val));
            const Expr dyIVP = c.diff(yIVP, x);
            if (verifyOde2(c, yIVP, a, b, d, f, x) &&
                isZeroSimp(c, c.add({c.subs(yIVP, x, x0), c.neg(y0)})) &&
                isZeroSimp(c, c.add({c.subs(dyIVP, x, x0), c.neg(dy0)}))) {
                OdeResult out;
                out.status = OdeResult::Status::Proved;
                out.y = yIVP;
                return out;
            }
        }
        OdeResult fail;
        fail.reason.assign("initial conditions incompatible with 1-parameter branch");
        return fail;
    }

    const Expr m00 = c.simplify(c.diff(yAt0, C1));
    const Expr m01 = c.simplify(c.diff(yAt0, C2));
    const Expr const0 =
        c.simplify(c.subs(c.subs(yAt0, C1, c.zero()), C2, c.zero()));

    const Expr m10 = c.simplify(c.diff(dyAt0, C1));
    const Expr m11 = c.simplify(c.diff(dyAt0, C2));
    const Expr const1 =
        c.simplify(c.subs(c.subs(dyAt0, C1, c.zero()), C2, c.zero()));

    const SymMatrix M(2, 2, {m00, m01, m10, m11});
    const SymMatrix rhs(2, 1,
                        {c.simplify(c.add({y0, c.neg(const0)})),
                         c.simplify(c.add({dy0, c.neg(const1)}))});
    const SymMatrix sol = detail::mat_or_empty(linsolve(c, M, rhs, budget));
    if (sol.empty()) {
        OdeResult fail;
        fail.reason.assign("singular Wronskian at initial point x0");
        return fail;
    }

    const Expr yIVP = c.simplify(
        c.subs(c.subs(gen.y, C1, sol.at(0, 0)), C2, sol.at(1, 0)));
    const Expr dyIVP = c.diff(yIVP, x);
    if (verifyOde2(c, yIVP, a, b, d, f, x) &&
        isZeroSimp(c, c.add({c.subs(yIVP, x, x0), c.neg(y0)})) &&
        isZeroSimp(c, c.add({c.subs(dyIVP, x, x0), c.neg(dy0)}))) {
        OdeResult out;
        out.status = OdeResult::Status::Proved;
        out.y = yIVP;
        return out;
    }

    OdeResult fail;
    fail.reason.assign("special-function IVP solution failed verification");
    return fail;
}

namespace {

bool extractTaylorJetCoeffs(Ctx &c, Expr exprInX, Expr x, Expr x0, keel::i32 maxDeg,
                            Budget *budget, keel::Array<Expr> &coeffsOut)
{
    coeffsOut.assign(maxDeg + 1, c.zero());
    const Expr tSym = c.symbol("_ode_jet_t");
    const Expr shifted = c.subs(exprInX, x, c.add({x0, tSym}));
    const Expr polyT = detail::expr_or_null(taylor(c, shifted, tSym, c.zero(), maxDeg, budget));
    if (polyT.is_null())
        return false;
    const Expr expd = c.expand(polyT);

    auto processTerm = [&](Expr term) -> bool {
        if (c.is_zero(term))
            return true;
        if (!mentionsSym(c, term, tSym)) {
            coeffsOut[0] = c.simplify(c.add({coeffsOut[0], term}));
            return true;
        }
        if (term == tSym) {
            if (maxDeg >= 1)
                coeffsOut[1] = c.simplify(c.add({coeffsOut[1], c.one()}));
            return true;
        }
        keel::i64 kPow = 0;
        if (c.kind(term) == NodeKind::Pow && c.child(term, 0) == tSym &&
            c.kind(c.child(term, 1)) == NodeKind::Number &&
            detail::fits_i64_into(c.number_value(c.child(term, 1)), kPow)) {
            const keel::i64 k = kPow;
            if (k < 0)
                return false;
            if (k <= maxDeg) {
                const auto idx = keel::as<keel::usize>(k);
                coeffsOut[idx] = c.simplify(c.add({coeffsOut[idx], c.one()}));
            }
            return true;
        }
        if (c.kind(term) == NodeKind::Mul) {
            keel::i64 degT = 0;
            keel::Array<Expr> coefParts;
            for (keel::usize i = 0; i < c.child_count(term); ++i) {
                const Expr f = c.child(term, i);
                keel::i64 kf = 0;
                if (!mentionsSym(c, f, tSym)) {
                    coefParts.push_back(f);
                } else if (f == tSym) {
                    degT += 1;
                } else if (c.kind(f) == NodeKind::Pow &&
                           c.child(f, 0) == tSym &&
                           c.kind(c.child(f, 1)) == NodeKind::Number &&
                           detail::fits_i64_into(c.number_value(c.child(f, 1)), kf)) {
                    const keel::i64 k = kf;
                    if (k < 0)
                        return false;
                    degT += k;
                } else {
                    return false;
                }
            }
            if (degT <= maxDeg) {
                const auto idx = keel::as<keel::usize>(degT);
                const Expr coef =
                    coefParts.empty() ? c.one() : c.mul(coefParts);
                coeffsOut[idx] = c.simplify(c.add({coeffsOut[idx], coef}));
            }
            return true;
        }
        return false;
    };

    if (c.kind(expd) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(expd); ++i)
            if (!processTerm(c.child(expd, i)))
                return false;
    } else {
        if (!processTerm(expd))
            return false;
    }
    return true;
}

} // namespace

OdeResult dsolve_series_ivp(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x,
                          Expr x0, Expr y0, Expr dy0, keel::i32 order,
                          Budget *budget)
{
    OdeResult out;
    if (a.is_null() || b.is_null() || d.is_null() || f.is_null() || x.is_null() ||
        x0.is_null() || y0.is_null() || dy0.is_null() || order < 2) {
        out.reason.assign("invalid series IVP input arguments or order < 2");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr aAt0 = c.simplify(c.subs(a, x, x0));
    if (aAt0.is_null() || isZeroSimp(c, aAt0)) {
        out.reason.assign("x0 is a singular point (a(x0) == 0); use dsolveSeries for Frobenius branches");
        return out;
    }

    const keel::i32 jetOrder = order - 2;
    keel::Array<Expr> pCoeffs;
    keel::Array<Expr> qCoeffs;
    keel::Array<Expr> rCoeffs;
    if (!extractTaylorJetCoeffs(c, c.div(b, a), x, x0, jetOrder, budget,
                                pCoeffs) ||
        !extractTaylorJetCoeffs(c, c.div(d, a), x, x0, jetOrder, budget,
                                qCoeffs) ||
        !extractTaylorJetCoeffs(c, c.div(f, a), x, x0, jetOrder, budget,
                                rCoeffs)) {
        out.reason.assign("unable to expand ODE coefficients in Taylor series around x0");
        return out;
    }

    keel::Array<Expr> cCoeffs(order + 1, c.zero());
    cCoeffs[0] = y0;
    cCoeffs[1] = dy0;

    for (keel::i32 n = 0; n <= jetOrder; ++n) {
        if (!checkOdeBudget(c, budget)) {
            out.reason.assign("budget exhausted");
            return out;
        }
        keel::Array<Expr> sumTerms;
        for (keel::i32 k = 0; k <= n; ++k) {
            const auto nkIdx = keel::as<keel::usize>(n - k);
            const auto kIdx = keel::as<keel::usize>(k);
            const auto kp1Idx = keel::as<keel::usize>(k + 1);
            if (!c.is_zero(pCoeffs[nkIdx]) && !c.is_zero(cCoeffs[kp1Idx])) {
                sumTerms.push_back(c.mul(
                    {pCoeffs[nkIdx], c.number(keel::as<keel::i64>(k + 1)),
                     cCoeffs[kp1Idx]}));
            }
            if (!c.is_zero(qCoeffs[nkIdx]) && !c.is_zero(cCoeffs[kIdx])) {
                sumTerms.push_back(c.mul({qCoeffs[nkIdx], cCoeffs[kIdx]}));
            }
        }
        const Expr sumVal =
            sumTerms.empty() ? c.zero() : c.simplify(c.add(sumTerms));
        const Expr numer =
            c.simplify(c.add({rCoeffs[keel::as<keel::usize>(n)],
                              c.neg(sumVal)}));
        const Expr denom =
            c.number(keel::as<keel::i64>((n + 2) * (n + 1)));
        cCoeffs[keel::as<keel::usize>(n + 2)] =
            c.simplify(c.div(numer, denom));
    }

    const Expr dx = c.add({x, c.neg(x0)});
    keel::Array<Expr> yTerms;
    for (keel::i32 k = 0; k <= order; ++k) {
        const Expr ck = cCoeffs[keel::as<keel::usize>(k)];
        if (c.is_zero(ck))
            continue;
        const Expr dxPow =
            (k == 0) ? c.one()
                     : c.pow(dx, c.number(keel::as<keel::i64>(k)));
        yTerms.push_back(c.mul({ck, dxPow}));
    }
    const Expr yPoly = yTerms.empty() ? c.zero() : c.add(yTerms);

    // Certificate: Taylor jet of residual a*y'' + b*y' + d*y - f at x0 up to order - 2 == 0,
    // plus initial conditions y(x0) == y0 and y'(x0) == dy0.
    const Expr dyPoly = c.diff(yPoly, x);
    const Expr d2yPoly = c.diff(dyPoly, x);
    const Expr res = c.add({c.mul({a, d2yPoly}), c.mul({b, dyPoly}),
                            c.mul({d, yPoly}), c.neg(f)});
    const Expr resJet = detail::expr_or_null(taylor(c, res, x, x0, jetOrder, budget));
    if (!resJet.is_null() && isZeroSimp(c, resJet) &&
        isZeroSimp(c, c.add({c.subs(yPoly, x, x0), c.neg(y0)})) &&
        isZeroSimp(c, c.add({c.subs(dyPoly, x, x0), c.neg(dy0)}))) {
        out.status = OdeResult::Status::Proved;
        out.y = yPoly;
        return out;
    }

    out.reason.assign("Taylor series solution failed residual jet certificate");
    return out;
}

OdeResult dsolve_series(Ctx &c, Expr a, Expr b, Expr d, Expr f, Expr x, Expr x0,
                       keel::i32 order, Budget *budget)
{
    OdeResult out;
    if (a.is_null() || b.is_null() || d.is_null() || f.is_null() || x.is_null() ||
        x0.is_null() || order < 2) {
        out.reason.assign("invalid series ODE input arguments or order < 2");
        return out;
    }

    const Expr C1 = c.symbol("C1");
    const Expr C2 = c.symbol("C2");
    const Expr aAt0 = c.simplify(c.subs(a, x, x0));
    if (!aAt0.is_null() && !isZeroSimp(c, aAt0)) {
        // Ordinary point x0: general Taylor series with y(x0) = C1, y'(x0) = C2
        return dsolve_series_ivp(c, a, b, d, f, x, x0, C1, C2, order, budget);
    }

    // Regular singular point x0 (Frobenius method for homogeneous ODE f == 0):
    if (!isZeroSimp(c, f)) {
        out.reason.assign("Frobenius series at singular point requires homogeneous ODE (f == 0)");
        return out;
    }

    const Expr dx = c.add({x, c.neg(x0)});
    const Expr P1 = c.simplify(c.mul({dx, c.div(b, a)}));
    const Expr Q2 =
        c.simplify(c.mul({c.pow(dx, c.number(keel::i64{2})), c.div(d, a)}));

    keel::Array<Expr> pCoeffs;
    keel::Array<Expr> qCoeffs;
    if (!extractTaylorJetCoeffs(c, P1, x, x0, order, budget, pCoeffs) ||
        !extractTaylorJetCoeffs(c, Q2, x, x0, order, budget, qCoeffs)) {
        out.reason.assign("x0 is an irregular singular point (P1 or Q2 not analytic)");
        return out;
    }

    const Expr rSym = c.symbol("_ode_frob_r");
    const Expr two = c.number(keel::i64{2});
    auto evalIndicial = [&](Expr s) -> Expr {
        return c.simplify(c.add({c.mul({s, c.add({s, c.number(keel::i64{-1})})}),
                                 c.mul({pCoeffs[0], s}), qCoeffs[0]}));
    };

    const Expr indEq = evalIndicial(rSym);
    keel::Array<Expr> roots = solve_symbolic(c, indEq, rSym, budget);
    if (roots.empty()) {
        out.reason.assign("unable to solve Frobenius indicial equation");
        return out;
    }

    // Sort rational roots in descending order so the larger root r1 comes first
    keel::sort(roots.begin(), roots.end(), [&](Expr lhs, Expr rhs) {
        if (c.kind(lhs) == NodeKind::Number && c.kind(rhs) == NodeKind::Number)
            return c.number_value(rhs) < c.number_value(lhs);
        return c.compare(lhs, rhs) < 0;
    });

    keel::Array<Expr> uniqueRoots;
    for (const Expr &rt : roots) {
        bool dup = false;
        for (const Expr &ex : uniqueRoots) {
            if (isZeroSimp(c, c.add({rt, c.neg(ex)}))) {
                dup = true;
                break;
            }
        }
        if (!dup)
            uniqueRoots.push_back(rt);
    }

    keel::Array<Expr> branches;
    for (const Expr &rRoot : uniqueRoots) {
        keel::Array<Expr> cCoeffs(order + 1, c.zero());
        cCoeffs[0] = c.one();
        bool validBranch = true;
        for (keel::i32 n = 1; n <= order; ++n) {
            const Expr rn =
                c.add({rRoot, c.number(keel::as<keel::i64>(n))});
            const Expr indVal = evalIndicial(rn);
            if (indVal.is_null() || isZeroSimp(c, indVal)) {
                validBranch = false;
                break;
            }
            keel::Array<Expr> sumTerms;
            for (keel::i32 k = 0; k < n; ++k) {
                const auto nkIdx = keel::as<keel::usize>(n - k);
                const auto kIdx = keel::as<keel::usize>(k);
                if (c.is_zero(cCoeffs[kIdx]))
                    continue;
                const Expr rk =
                    c.add({rRoot, c.number(keel::as<keel::i64>(k))});
                const Expr factor = c.simplify(
                    c.add({c.mul({rk, pCoeffs[nkIdx]}), qCoeffs[nkIdx]}));
                if (!c.is_zero(factor))
                    sumTerms.push_back(c.mul({factor, cCoeffs[kIdx]}));
            }
            const Expr sumVal =
                sumTerms.empty() ? c.zero() : c.simplify(c.add(sumTerms));
            cCoeffs[keel::as<keel::usize>(n)] =
                c.simplify(c.neg(c.div(sumVal, indVal)));
        }
        if (!validBranch)
            continue;

        keel::Array<Expr> sTerms;
        for (keel::i32 k = 0; k <= order; ++k) {
            const Expr ck = cCoeffs[keel::as<keel::usize>(k)];
            if (c.is_zero(ck))
                continue;
            const Expr dxPow =
                (k == 0) ? c.one()
                         : c.pow(dx, c.number(keel::as<keel::i64>(k)));
            sTerms.push_back(c.mul({ck, dxPow}));
        }
        const Expr sPoly = sTerms.empty() ? c.zero() : c.add(sTerms);

        // Certify normalized Frobenius operator on S(x):
        //   (x-x0)^2 * S'' + (2*r + P1) * (x-x0) * S' + (r*(r-1) + r*P1 + Q2) * S == O((x-x0)^(order+1))
        const Expr dS = c.diff(sPoly, x);
        const Expr d2S = c.diff(dS, x);
        const Expr frobRes = c.add(
            {c.mul({c.pow(dx, two), d2S}),
             c.mul({c.add({c.mul({two, rRoot}), P1}), dx, dS}),
             c.mul({c.add({c.mul({rRoot, c.add({rRoot, c.number(keel::i64{-1})})}),
                           c.mul({rRoot, P1}), Q2}),
                    sPoly})});
        const Expr frobJet = detail::expr_or_null(taylor(c, frobRes, x, x0, order, budget));
        if (!frobJet.is_null() && isZeroSimp(c, frobJet)) {
            branches.push_back(c.mul({c.pow(dx, rRoot), sPoly}));
        }
    }

    if (branches.empty()) {
        out.reason.assign("Frobenius series branches failed recurrence or jet certificate");
        return out;
    }

    out.status = OdeResult::Status::Proved;
    if (branches.size() == 1) {
        out.y = c.mul({C1, branches[0]});
    } else {
        out.y = c.add({c.mul({C1, branches[0]}), c.mul({C2, branches[1]})});
    }
    return out;
}

// ---------------------------------------------------------------------------
// Partial Differential Equations (Item 75: pdsolve)
// ---------------------------------------------------------------------------

namespace {

bool verifyPde1(Ctx &c, Expr uSol, Expr a, Expr b, Expr rhs,
                Expr x, Expr y, Expr u)
{
    if (uSol.is_null())
        return false;
    const Expr ux = c.diff(uSol, x);
    const Expr uy = c.diff(uSol, y);
    if (ux.is_null() || uy.is_null())
        return false;
    const Expr aSub = u.is_null() ? a : c.subs(a, u, uSol);
    const Expr bSub = u.is_null() ? b : c.subs(b, u, uSol);
    const Expr rhsSub = u.is_null() ? rhs : c.subs(rhs, u, uSol);
    const Expr res = c.add({c.mul({aSub, ux}), c.mul({bSub, uy}), c.neg(rhsSub)});
    return isZeroSimp(c, res);
}

struct CharCurveCandidate
{
    Expr inv;   // I_1(x, y)
    Expr yOfX;  // y(x, xiSym)
    Expr xOfY;  // x(y, xiSym)
};

// Apply trig product-to-sum identities on a product with sin/cos(n*pi*x/L)
// so Fourier projection integrals evaluate directly and fast even for symbolic L.
Expr applyTrigProductToSum(Ctx &c, Expr e)
{
    const Expr expd = c.expand(e);
    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));

    auto rewriteMul = [&](Expr term) -> Expr {
        if (c.kind(term) != NodeKind::Mul)
            return term;
        keel::Array<Expr> other;
        keel::Array<keel::Pair<keel::StringRef, Expr>> trigFactors;
        for (keel::usize i = 0; i < c.child_count(term); ++i) {
            const Expr f = c.child(term, i);
            if (c.kind(f) == NodeKind::Func && c.child_count(f) == 1 &&
                (c.func_name(f) == "sin" || c.func_name(f) == "cos")) {
                trigFactors.emplace_back(keel::StringRef(c.func_name(f)), c.child(f, 0));
            } else if (c.kind(f) == NodeKind::Pow &&
                       c.kind(c.child(f, 0)) == NodeKind::Func &&
                       c.child_count(c.child(f, 0)) == 1 &&
                       (c.func_name(c.child(f, 0)) == "sin" ||
                        c.func_name(c.child(f, 0)) == "cos") &&
                       c.kind(c.child(f, 1)) == NodeKind::Number &&
                       c.number_value(c.child(f, 1)) == Rational(2)) {
                const Expr fn = c.child(f, 0);
                trigFactors.emplace_back(keel::StringRef(c.func_name(fn)), c.child(fn, 0));
                trigFactors.emplace_back(keel::StringRef(c.func_name(fn)), c.child(fn, 0));
            } else {
                other.push_back(f);
            }
        }
        if (trigFactors.size() != 2)
            return term;
        const keel::StringRef fn1 = trigFactors[0].first;
        const keel::StringRef fn2 = trigFactors[1].first;
        const Expr A = trigFactors[0].second;
        const Expr B = trigFactors[1].second;
        const Expr diffAB = c.simplify(c.add({A, c.neg(B)}));
        const Expr sumAB = c.simplify(c.add({A, B}));
        Expr comb;
        if (fn1 == "sin" && fn2 == "sin") {
            comb = c.mul({half, c.add({c.func("cos", diffAB),
                                       c.neg(c.func("cos", sumAB))})});
        } else if (fn1 == "cos" && fn2 == "cos") {
            comb = c.mul({half, c.add({c.func("cos", diffAB),
                                       c.func("cos", sumAB)})});
        } else if (fn1 == "sin" && fn2 == "cos") {
            comb = c.mul({half, c.add({c.func("sin", diffAB),
                                       c.func("sin", sumAB)})});
        } else {
            comb = c.mul({half, c.add({c.func("sin", sumAB),
                                       c.neg(c.func("sin", diffAB))})});
        }
        other.push_back(comb);
        return c.expand(c.mul(other));
    };

    if (c.kind(expd) == NodeKind::Add) {
        keel::Array<Expr> terms;
        for (keel::usize i = 0; i < c.child_count(expd); ++i)
            terms.push_back(rewriteMul(c.child(expd, i)));
        return c.add(terms);
    }
    return rewriteMul(expd);
}

Expr definiteIntegralOn0L(Ctx &c, Expr integrand, Expr x, Expr L, Budget *budget)
{
    const Expr rewritten = applyTrigProductToSum(c, integrand);
    const RationalIntegral ir = integrate(c, rewritten, x, budget);
    if (ir.is_proved() && !ir.antideriv.is_null()) {
        const Expr atL = c.simplify(c.subs(ir.antideriv, x, L));
        const Expr at0 = c.simplify(c.subs(ir.antideriv, x, c.zero()));
        if (!atL.is_null() && !at0.is_null())
            return c.simplify(c.add({atL, c.neg(at0)}));
    }
    const DefiniteIntegral defIr =
        definite_integrate(c, rewritten, x, c.zero(), L, budget);
    if (defIr.is_proved() && !defIr.value.is_null())
        return c.simplify(defIr.value);
    return {};
}

} // namespace

PdeResult pdsolve1_quasilinear(Ctx &c, Expr a, Expr b, Expr rhs,
                              Expr x, Expr y, Expr u, Budget *budget)
{
    PdeResult out;
    if (a.is_null() || b.is_null() || rhs.is_null() || x.is_null() || y.is_null()) {
        out.reason.assign("invalid 1st-order PDE arguments");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr uVar = u.is_null() ? c.symbol("_pde_u") : u;
    const Expr C1 = c.symbol("C1");
    const Expr xiSym = c.symbol("_pde_xi");

    if (!mentionsSym(c, a, uVar) && !mentionsSym(c, b, uVar)) {
        if (isZeroSimp(c, a) && !isZeroSimp(c, b)) {
            const Expr charInv = x;
            const OdeResult odeY =
                dsolve1(c, c.simplify(c.div(rhs, b)), y, uVar, budget);
            if (odeY.is_proved()) {
                const Expr uCand =
                    c.simplify(c.subs(odeY.y, C1, c.func("F", charInv)));
                if (verifyPde1(c, uCand, a, b, rhs, x, y, uVar)) {
                    out.status = PdeResult::Status::Proved;
                    out.u = uCand;
                    out.char_invariant = charInv;
                    return out;
                }
            }
        }
        if (isZeroSimp(c, b) && !isZeroSimp(c, a)) {
            const Expr charInv = y;
            const OdeResult odeX =
                dsolve1(c, c.simplify(c.div(rhs, a)), x, uVar, budget);
            if (odeX.is_proved()) {
                const Expr uCand =
                    c.simplify(c.subs(odeX.y, C1, c.func("F", charInv)));
                if (verifyPde1(c, uCand, a, b, rhs, x, y, uVar)) {
                    out.status = PdeResult::Status::Proved;
                    out.u = uCand;
                    out.char_invariant = charInv;
                    return out;
                }
            }
        }

        if (!isZeroSimp(c, a) && !isZeroSimp(c, b)) {
            keel::Array<CharCurveCandidate> candidates;

            // 1. Constant-coefficient principal part: b*x - a*y = xi
            if (!mentionsSym(c, a, x) && !mentionsSym(c, a, y) &&
                !mentionsSym(c, b, x) && !mentionsSym(c, b, y)) {
                CharCurveCandidate cc;
                cc.inv = c.simplify(c.add({c.mul({b, x}), c.neg(c.mul({a, y}))}));
                cc.yOfX = c.simplify(c.div(c.add({c.mul({b, x}), c.neg(xiSym)}), a));
                cc.xOfY = c.simplify(c.div(c.add({xiSym, c.mul({a, y})}), b));
                candidates.push_back(cc);
            }

            // 2. General characteristic ODE dy/dx = b(x, y) / a(x, y)
            const OdeResult charOdeY =
                dsolve1(c, c.simplify(c.div(b, a)), x, y, budget);
            if (charOdeY.is_proved()) {
                const keel::Array<Expr> invSols = solve_symbolic(
                    c, c.add({y, c.neg(charOdeY.y)}), C1, budget);
                for (const Expr &inv : invSols) {
                    CharCurveCandidate cc;
                    cc.inv = c.simplify(inv);
                    cc.yOfX = c.simplify(c.subs(charOdeY.y, C1, xiSym));
                    const keel::Array<Expr> xSols = solve_symbolic(
                        c, c.add({y, c.neg(cc.yOfX)}), x, budget);
                    if (!xSols.empty())
                        cc.xOfY = c.simplify(xSols[0]);
                    candidates.push_back(cc);
                }
            }

            // 3. Characteristic ODE dx/dy = a(x, y) / b(x, y)
            const OdeResult charOdeX =
                dsolve1(c, c.simplify(c.div(a, b)), y, x, budget);
            if (charOdeX.is_proved()) {
                const keel::Array<Expr> invSols = solve_symbolic(
                    c, c.add({x, c.neg(charOdeX.y)}), C1, budget);
                for (const Expr &inv : invSols) {
                    CharCurveCandidate cc;
                    cc.inv = c.simplify(inv);
                    cc.xOfY = c.simplify(c.subs(charOdeX.y, C1, xiSym));
                    const keel::Array<Expr> ySols = solve_symbolic(
                        c, c.add({x, c.neg(cc.xOfY)}), y, budget);
                    if (!ySols.empty())
                        cc.yOfX = c.simplify(ySols[0]);
                    candidates.push_back(cc);
                }
            }

            // 4. Exact 1-form b(x,y) dx - a(x,y) dy = 0 when ∂b/∂y + ∂a/∂x == 0
            if (isZeroSimp(c, c.add({c.diff(b, y), c.diff(a, x)}))) {
                const RationalIntegral intB = integrate(c, b, x, budget);
                if (intB.is_proved()) {
                    const Expr remY = c.simplify(
                        c.add({c.neg(a), c.neg(c.diff(intB.antideriv, y))}));
                    if (!mentionsSym(c, remY, x)) {
                        const RationalIntegral intRem = integrate(c, remY, y, budget);
                        if (intRem.is_proved()) {
                            CharCurveCandidate cc;
                            cc.inv = c.simplify(c.add(
                                {intB.antideriv, intRem.antideriv}));
                            const keel::Array<Expr> ySols = solve_symbolic(
                                c, c.add({cc.inv, c.neg(xiSym)}), y, budget);
                            if (!ySols.empty())
                                cc.yOfX = c.simplify(ySols[0]);
                            const keel::Array<Expr> xSols = solve_symbolic(
                                c, c.add({cc.inv, c.neg(xiSym)}), x, budget);
                            if (!xSols.empty())
                                cc.xOfY = c.simplify(xSols[0]);
                            candidates.push_back(cc);
                        }
                    }
                }
            }

            for (const auto &cc : candidates) {
                if (cc.inv.is_null())
                    continue;
                // Check characteristic invariant identity a*d(inv)/dx + b*d(inv)/dy == 0
                if (!isZeroSimp(c, c.add({c.mul({a, c.diff(cc.inv, x)}),
                                          c.mul({b, c.diff(cc.inv, y)})}))) {
                    continue;
                }
                if (isZeroSimp(c, rhs)) {
                    const Expr uCand = c.func("F", cc.inv);
                    if (verifyPde1(c, uCand, a, b, rhs, x, y, uVar)) {
                        out.status = PdeResult::Status::Proved;
                        out.u = uCand;
                        out.char_invariant = cc.inv;
                        return out;
                    }
                }
                if (!cc.yOfX.is_null()) {
                    const Expr odeRhsX =
                        c.simplify(c.subs(c.div(rhs, a), y, cc.yOfX));
                    const OdeResult odeU = dsolve1(c, odeRhsX, x, uVar, budget);
                    if (odeU.is_proved()) {
                        const Expr withF =
                            c.subs(odeU.y, C1, c.func("F", xiSym));
                        const Expr uCand =
                            c.simplify(c.subs(withF, xiSym, cc.inv));
                        if (verifyPde1(c, uCand, a, b, rhs, x, y, uVar)) {
                            out.status = PdeResult::Status::Proved;
                            out.u = uCand;
                            out.char_invariant = cc.inv;
                            return out;
                        }
                    }
                }
                if (!cc.xOfY.is_null()) {
                    const Expr odeRhsY =
                        c.simplify(c.subs(c.div(rhs, b), x, cc.xOfY));
                    const OdeResult odeU = dsolve1(c, odeRhsY, y, uVar, budget);
                    if (odeU.is_proved()) {
                        const Expr withF =
                            c.subs(odeU.y, C1, c.func("F", xiSym));
                        const Expr uCand =
                            c.simplify(c.subs(withF, xiSym, cc.inv));
                        if (verifyPde1(c, uCand, a, b, rhs, x, y, uVar)) {
                            out.status = PdeResult::Status::Proved;
                            out.u = uCand;
                            out.char_invariant = cc.inv;
                            return out;
                        }
                    }
                }
            }
        }
    }

    out.reason.assign("unable to construct certified explicit general solution for 1st-order PDE");
    return out;
}

PdeResult pdsolve1_cauchy(Ctx &c, Expr a, Expr b, Expr rhs,
                         Expr x, Expr y, Expr u,
                         Expr s, Expr x0S, Expr y0S, Expr u0S,
                         Budget *budget)
{
    PdeResult out;
    if (a.is_null() || b.is_null() || rhs.is_null() || x.is_null() || y.is_null() ||
        s.is_null() || x0S.is_null() || y0S.is_null() || u0S.is_null()) {
        out.reason.assign("invalid 1st-order PDE Cauchy arguments");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr uVar = u.is_null() ? c.symbol("_pde_u") : u;
    const Expr xiSym = c.symbol("_pde_xi");

    auto verifyCauchy = [&](Expr uCand, Expr invCand) -> bool {
        if (!verifyPde1(c, uCand, a, b, rhs, x, y, uVar))
            return false;
        const Expr onCurve =
            c.simplify(c.subs(c.subs(uCand, x, x0S), y, y0S));
        if (!isZeroSimp(c, c.add({onCurve, c.neg(u0S)})))
            return false;
        out.status = PdeResult::Status::Proved;
        out.u = uCand;
        out.char_invariant = invCand;
        return true;
    };

    // Path 1: Specialize general solution from pdsolve1Quasilinear
    const PdeResult gen = pdsolve1_quasilinear(c, a, b, rhs, x, y, uVar, budget);
    if (gen.is_proved() && !gen.char_invariant.is_null()) {
        const Expr fNode = c.func("F", gen.char_invariant);
        const Expr fValSym = c.symbol("_pde_F_val");
        const Expr uWithFVal = c.subs(gen.u, fNode, fValSym);
        const Expr uOnCurve =
            c.simplify(c.subs(c.subs(uWithFVal, x, x0S), y, y0S));
        const Expr invOnCurve =
            c.simplify(c.subs(c.subs(gen.char_invariant, x, x0S), y, y0S));

        const keel::Array<Expr> fValSols = solve_symbolic(
            c, c.add({uOnCurve, c.neg(u0S)}), fValSym, budget);
        const keel::Array<Expr> sOfXiSols = solve_symbolic(
            c, c.add({invOnCurve, c.neg(xiSym)}), s, budget);

        for (const Expr &fValS : fValSols) {
            for (const Expr &sXi : sOfXiSols) {
                const Expr fAtXi = c.subs(fValS, s, sXi);
                const Expr fAtInv = c.subs(fAtXi, xiSym, gen.char_invariant);
                const Expr uCand =
                    c.simplify(c.subs(uWithFVal, fValSym, fAtInv));
                if (verifyCauchy(uCand, gen.char_invariant))
                    return out;
            }
        }
    }

    // Path 2: Parametric Lagrange-Charpit characteristics
    //   dx/dtau = a(x, y, u),  dy/dtau = b(x, y, u),  du/dtau = rhs(x, y, u)
    //   x(0) = x0(s),          y(0) = y0(s),          u(0) = u0(s)
    const Expr tau = c.symbol("_pde_tau");
    Expr xTau;
    Expr yTau;
    Expr uTau;
    Expr curA = a;
    Expr curB = b;
    Expr curRhs = rhs;

    for (keel::i32 pass = 0; pass < 3; ++pass) {
        if (xTau.is_null() && !mentionsSym(c, curA, y) && !mentionsSym(c, curA, uVar)) {
            const OdeResult rX =
                dsolve1_ivp(c, curA, tau, x, c.zero(), x0S, budget);
            if (rX.is_proved()) {
                xTau = rX.y;
                curB = c.simplify(c.subs(curB, x, xTau));
                curRhs = c.simplify(c.subs(curRhs, x, xTau));
            }
        }
        if (yTau.is_null() && !mentionsSym(c, curB, x) && !mentionsSym(c, curB, uVar)) {
            const OdeResult rY =
                dsolve1_ivp(c, curB, tau, y, c.zero(), y0S, budget);
            if (rY.is_proved()) {
                yTau = rY.y;
                curA = c.simplify(c.subs(curA, y, yTau));
                curRhs = c.simplify(c.subs(curRhs, y, yTau));
            }
        }
        if (uTau.is_null() && !mentionsSym(c, curRhs, x) && !mentionsSym(c, curRhs, y)) {
            const OdeResult rU =
                dsolve1_ivp(c, curRhs, tau, uVar, c.zero(), u0S, budget);
            if (rU.is_proved()) {
                uTau = rU.y;
                curA = c.simplify(c.subs(curA, uVar, uTau));
                curB = c.simplify(c.subs(curB, uVar, uTau));
            }
        }
    }

    if (!xTau.is_null() && !yTau.is_null() && !uTau.is_null()) {
        const Expr eqX = c.simplify(c.add({xTau, c.neg(x)}));
        const Expr eqY = c.simplify(c.add({yTau, c.neg(y)}));

        // Try eliminating tau from eqY first, then solving eqX for s
        const keel::Array<Expr> tauFromY = solve_symbolic(c, eqY, tau, budget);
        for (const Expr &tVal : tauFromY) {
            const Expr eqXSub = c.simplify(c.subs(eqX, tau, tVal));
            const keel::Array<Expr> sSols = solve_symbolic(c, eqXSub, s, budget);
            for (const Expr &sVal : sSols) {
                const Expr tauFinal = c.simplify(c.subs(tVal, s, sVal));
                const Expr uCand =
                    c.simplify(c.subs(c.subs(uTau, tau, tauFinal), s, sVal));
                if (verifyCauchy(uCand, sVal))
                    return out;
            }
        }

        // Try eliminating tau from eqX first, then solving eqY for s
        const keel::Array<Expr> tauFromX = solve_symbolic(c, eqX, tau, budget);
        for (const Expr &tVal : tauFromX) {
            const Expr eqYSub = c.simplify(c.subs(eqY, tau, tVal));
            const keel::Array<Expr> sSols = solve_symbolic(c, eqYSub, s, budget);
            for (const Expr &sVal : sSols) {
                const Expr tauFinal = c.simplify(c.subs(tVal, s, sVal));
                const Expr uCand =
                    c.simplify(c.subs(c.subs(uTau, tau, tauFinal), s, sVal));
                if (verifyCauchy(uCand, sVal))
                    return out;
            }
        }

        // Try eliminating s from eqX first, then solving eqY for tau
        const keel::Array<Expr> sFromX = solve_symbolic(c, eqX, s, budget);
        for (const Expr &sVal : sFromX) {
            const Expr eqYSub = c.simplify(c.subs(eqY, s, sVal));
            const keel::Array<Expr> tauSols = solve_symbolic(c, eqYSub, tau, budget);
            for (const Expr &tVal : tauSols) {
                const Expr sFinal = c.simplify(c.subs(sVal, tau, tVal));
                const Expr uCand =
                    c.simplify(c.subs(c.subs(uTau, tau, tVal), s, sFinal));
                if (verifyCauchy(uCand, sFinal))
                    return out;
            }
        }
    }

    out.reason.assign("unable to invert characteristic surface or certify Cauchy solution");
    return out;
}

PdeResult pdsolve_wave_dalembert(Ctx &c, Expr cWave, Expr x, Expr t,
                               Expr phi, Expr psi, Expr forcing,
                               Budget *budget)
{
    PdeResult out;
    if (cWave.is_null() || isZeroSimp(c, cWave) || x.is_null() || t.is_null()) {
        out.reason.assign("invalid wave speed or variables in pdsolveWaveDalembert");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr two = c.number(keel::i64{2});
    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
    const Expr c2 = c.pow(cWave, two);
    const Expr xMinusCt = c.add({x, c.neg(c.mul({cWave, t}))});
    const Expr xPlusCt = c.add({x, c.mul({cWave, t})});
    const Expr fExpr = forcing.is_null() ? c.zero() : forcing;

    // General homogeneous wave solution when phi, psi, and forcing are omitted
    if (phi.is_null() && psi.is_null() && isZeroSimp(c, fExpr)) {
        const Expr uGen =
            c.add({c.func("F1", xMinusCt), c.func("F2", xPlusCt)});
        const Expr utt = c.diff(c.diff(uGen, t), t);
        const Expr uxx = c.diff(c.diff(uGen, x), x);
        if (isZeroSimp(c, c.add({utt, c.neg(c.mul({c2, uxx}))}))) {
            out.status = PdeResult::Status::Proved;
            out.u = uGen;
            out.char_invariant = xMinusCt;
            return out;
        }
    }

    const Expr phiExpr = phi.is_null() ? c.zero() : phi;
    const Expr psiExpr = psi.is_null() ? c.zero() : psi;

    // 1. Travelling wave average: 1/2 * (phi(x - c*t) + phi(x + c*t))
    const Expr uPhi = c.mul(
        {half, c.add({c.subs(phiExpr, x, xMinusCt),
                      c.subs(phiExpr, x, xPlusCt)})});

    // 2. Initial velocity integral: 1/(2*c) * int_{x - c*t}^{x + c*t} psi(s) ds
    Expr uPsi = c.zero();
    if (!isZeroSimp(c, psiExpr)) {
        const Expr sSym = c.symbol("_pde_wave_s");
        const Expr psiS = c.subs(psiExpr, x, sSym);
        const RationalIntegral intPsi = integrate(c, psiS, sSym, budget);
        if (!intPsi.is_proved() || intPsi.antideriv.is_null()) {
            out.reason.assign("unable to integrate initial velocity psi(x)");
            return out;
        }
        const Expr diffAntideriv =
            c.add({c.subs(intPsi.antideriv, sSym, xPlusCt),
                   c.neg(c.subs(intPsi.antideriv, sSym, xMinusCt))});
        uPsi = c.div(diffAntideriv, c.mul({two, cWave}));
    }

    // 3. Duhamel forcing integral:
    //    1/(2*c) * int_0^t (int_{x - c*(t - tau)}^{x + c*(t - tau)} f(s, tau) ds) dtau
    Expr uForce = c.zero();
    if (!isZeroSimp(c, fExpr)) {
        const Expr sSym = c.symbol("_pde_wave_s");
        const Expr tauSym = c.symbol("_pde_wave_tau");
        const Expr fSTau = c.subs(c.subs(fExpr, x, sSym), t, tauSym);
        const RationalIntegral intS = integrate(c, fSTau, sSym, budget);
        if (!intS.is_proved() || intS.antideriv.is_null()) {
            out.reason.assign("unable to integrate wave forcing f(x, t) over space");
            return out;
        }
        const Expr dt = c.add({t, c.neg(tauSym)});
        const Expr upperS = c.add({x, c.mul({cWave, dt})});
        const Expr lowerS = c.add({x, c.neg(c.mul({cWave, dt}))});
        const Expr innerIntegral = c.simplify(
            c.add({c.subs(intS.antideriv, sSym, upperS),
                   c.neg(c.subs(intS.antideriv, sSym, lowerS))}));
        const RationalIntegral intTau = integrate(c, innerIntegral, tauSym, budget);
        if (!intTau.is_proved() || intTau.antideriv.is_null()) {
            out.reason.assign("unable to integrate Duhamel wave term over time");
            return out;
        }
        const Expr outerDiff =
            c.add({c.subs(intTau.antideriv, tauSym, t),
                   c.neg(c.subs(intTau.antideriv, tauSym, c.zero()))});
        uForce = c.div(outerDiff, c.mul({two, cWave}));
    }

    const Expr uCand = c.simplify(c.add({uPhi, uPsi, uForce}));
    const Expr ut = c.diff(uCand, t);
    const Expr utt = c.diff(ut, t);
    const Expr uxx = c.diff(c.diff(uCand, x), x);

    const Expr pdeRes = c.add({utt, c.neg(c.mul({c2, uxx})), c.neg(fExpr)});
    const Expr ic0Res = c.add({c.subs(uCand, t, c.zero()), c.neg(phiExpr)});
    const Expr ic1Res = c.add({c.subs(ut, t, c.zero()), c.neg(psiExpr)});

    if (isZeroSimp(c, pdeRes) && isZeroSimp(c, ic0Res) && isZeroSimp(c, ic1Res)) {
        out.status = PdeResult::Status::Proved;
        out.u = uCand;
        out.char_invariant = xMinusCt;
        return out;
    }

    out.reason.assign("d'Alembert solution failed wave PDE or initial condition certificate");
    return out;
}

PdeResult pdsolve_heat_1d(Ctx &c, Expr alpha, Expr L, Expr initU,
                        Expr x, Expr t, PdeBoundaryKind bc, keel::i32 maxModes,
                        Budget *budget)
{
    PdeResult out;
    if (alpha.is_null() || L.is_null() || isZeroSimp(c, L) || initU.is_null() ||
        x.is_null() || t.is_null() || maxModes < 1) {
        out.reason.assign("invalid arguments in pdsolveHeat1D");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr piSym = c.symbol("pi");
    const Expr two = c.number(keel::i64{2});
    const Expr twoOverL = c.div(two, L);
    keel::Array<Expr> modeTerms;

    if (bc == PdeBoundaryKind::Neumann) {
        const Expr int0 = definiteIntegralOn0L(c, initU, x, L, budget);
        if (int0.is_null()) {
            out.reason.assign("unable to compute 0th Fourier cosine coefficient on [0, L]");
            return out;
        }
        const Expr a0Half = c.simplify(c.div(int0, L));
        if (!c.is_zero(a0Half))
            modeTerms.push_back(a0Half);
    }

    for (keel::i32 n = 1; n <= maxModes; ++n) {
        if (!checkOdeBudget(c, budget)) {
            out.reason.assign("budget exhausted");
            return out;
        }
        const Expr nExpr = c.number(keel::as<keel::i64>(n));
        const Expr kN = c.div(c.mul({nExpr, piSym}), L);
        const Expr argX = c.mul({kN, x});
        const Expr basisN = (bc == PdeBoundaryKind::Dirichlet)
                                ? c.func("sin", argX)
                                : c.func("cos", argX);
        const Expr intN =
            definiteIntegralOn0L(c, c.mul({initU, basisN}), x, L, budget);
        if (intN.is_null()) {
            out.reason.assign("unable to compute Fourier mode coefficient on [0, L]");
            return out;
        }
        const Expr aN = c.simplify(c.mul({twoOverL, intN}));
        if (isZeroSimp(c, aN))
            continue;
        const Expr decay =
            c.func("exp", c.neg(c.mul({alpha, c.pow(kN, two), t})));
        modeTerms.push_back(c.mul({aN, decay, basisN}));
    }

    const Expr uCand =
        modeTerms.empty() ? c.zero() : c.simplify(c.add(modeTerms));
    const Expr ut = c.diff(uCand, t);
    const Expr ux = c.diff(uCand, x);
    const Expr uxx = c.diff(ux, x);
    const Expr pdeRes = c.add({ut, c.neg(c.mul({alpha, uxx}))});

    const bool bcOk =
        (bc == PdeBoundaryKind::Dirichlet)
            ? (isZeroSimp(c, c.subs(uCand, x, c.zero())) &&
               isZeroSimp(c, c.subs(uCand, x, L)))
            : (isZeroSimp(c, c.subs(ux, x, c.zero())) &&
               isZeroSimp(c, c.subs(ux, x, L)));

    if (isZeroSimp(c, pdeRes) && bcOk) {
        out.status = PdeResult::Status::Proved;
        out.u = uCand;
        return out;
    }

    out.reason.assign("1D heat Fourier solution failed PDE or boundary condition certificate");
    return out;
}

PdeResult pdsolve_wave_1d(Ctx &c, Expr cWave, Expr L, Expr initU, Expr initUt,
                        Expr x, Expr t, PdeBoundaryKind bc, keel::i32 maxModes,
                        Budget *budget)
{
    PdeResult out;
    if (cWave.is_null() || isZeroSimp(c, cWave) || L.is_null() ||
        isZeroSimp(c, L) || x.is_null() || t.is_null() || maxModes < 1) {
        out.reason.assign("invalid arguments in pdsolveWave1D");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr fExpr = initU.is_null() ? c.zero() : initU;
    const Expr gExpr = initUt.is_null() ? c.zero() : initUt;
    const Expr piSym = c.symbol("pi");
    const Expr two = c.number(keel::i64{2});
    const Expr twoOverL = c.div(two, L);
    keel::Array<Expr> modeTerms;

    if (bc == PdeBoundaryKind::Neumann) {
        if (!isZeroSimp(c, fExpr)) {
            const Expr intF0 = definiteIntegralOn0L(c, fExpr, x, L, budget);
            if (intF0.is_null()) {
                out.reason.assign("unable to compute 0th cosine displacement mode");
                return out;
            }
            const Expr a0Half = c.simplify(c.div(intF0, L));
            if (!c.is_zero(a0Half))
                modeTerms.push_back(a0Half);
        }
        if (!isZeroSimp(c, gExpr)) {
            const Expr intG0 = definiteIntegralOn0L(c, gExpr, x, L, budget);
            if (intG0.is_null()) {
                out.reason.assign("unable to compute 0th cosine velocity mode");
                return out;
            }
            const Expr b0Half = c.simplify(c.div(intG0, L));
            if (!c.is_zero(b0Half))
                modeTerms.push_back(c.mul({b0Half, t}));
        }
    }

    for (keel::i32 n = 1; n <= maxModes; ++n) {
        if (!checkOdeBudget(c, budget)) {
            out.reason.assign("budget exhausted");
            return out;
        }
        const Expr nExpr = c.number(keel::as<keel::i64>(n));
        const Expr kN = c.div(c.mul({nExpr, piSym}), L);
        const Expr omegaN = c.mul({cWave, kN});
        const Expr argX = c.mul({kN, x});
        const Expr argT = c.mul({omegaN, t});
        const Expr basisN = (bc == PdeBoundaryKind::Dirichlet)
                                ? c.func("sin", argX)
                                : c.func("cos", argX);

        Expr aN = c.zero();
        if (!isZeroSimp(c, fExpr)) {
            const Expr intF =
                definiteIntegralOn0L(c, c.mul({fExpr, basisN}), x, L, budget);
            if (intF.is_null()) {
                out.reason.assign("unable to compute Fourier displacement mode on [0, L]");
                return out;
            }
            aN = c.simplify(c.mul({twoOverL, intF}));
        }

        Expr bN = c.zero();
        if (!isZeroSimp(c, gExpr)) {
            const Expr intG =
                definiteIntegralOn0L(c, c.mul({gExpr, basisN}), x, L, budget);
            if (intG.is_null()) {
                out.reason.assign("unable to compute Fourier velocity mode on [0, L]");
                return out;
            }
            bN = c.simplify(c.div(c.mul({twoOverL, intG}), omegaN));
        }

        keel::Array<Expr> timeParts;
        if (!isZeroSimp(c, aN))
            timeParts.push_back(c.mul({aN, c.func("cos", argT)}));
        if (!isZeroSimp(c, bN))
            timeParts.push_back(c.mul({bN, c.func("sin", argT)}));
        if (!timeParts.empty()) {
            const Expr timeFactor =
                timeParts.size() == 1 ? timeParts[0] : c.add(timeParts);
            modeTerms.push_back(c.mul({timeFactor, basisN}));
        }
    }

    const Expr uCand =
        modeTerms.empty() ? c.zero() : c.simplify(c.add(modeTerms));
    const Expr utt = c.diff(c.diff(uCand, t), t);
    const Expr ux = c.diff(uCand, x);
    const Expr uxx = c.diff(ux, x);
    const Expr c2 = c.pow(cWave, two);
    const Expr pdeRes = c.add({utt, c.neg(c.mul({c2, uxx}))});

    const bool bcOk =
        (bc == PdeBoundaryKind::Dirichlet)
            ? (isZeroSimp(c, c.subs(uCand, x, c.zero())) &&
               isZeroSimp(c, c.subs(uCand, x, L)))
            : (isZeroSimp(c, c.subs(ux, x, c.zero())) &&
               isZeroSimp(c, c.subs(ux, x, L)));

    if (isZeroSimp(c, pdeRes) && bcOk) {
        out.status = PdeResult::Status::Proved;
        out.u = uCand;
        return out;
    }

    out.reason.assign("1D wave Fourier solution failed PDE or boundary condition certificate");
    return out;
}

PdeResult pdsolve_laplace_2d_rect(Ctx &c, Expr a, Expr b, Expr topProfile,
                               Expr x, Expr y, keel::i32 maxModes, Budget *budget)
{
    PdeResult out;
    if (a.is_null() || isZeroSimp(c, a) || b.is_null() || isZeroSimp(c, b) ||
        topProfile.is_null() || x.is_null() || y.is_null() || maxModes < 1) {
        out.reason.assign("invalid arguments in pdsolveLaplace2DRect");
        return out;
    }
    if (!checkOdeBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    const Expr piSym = c.symbol("pi");
    const Expr two = c.number(keel::i64{2});
    const Expr twoOverA = c.div(two, a);
    keel::Array<Expr> modeTerms;

    for (keel::i32 n = 1; n <= maxModes; ++n) {
        if (!checkOdeBudget(c, budget)) {
            out.reason.assign("budget exhausted");
            return out;
        }
        const Expr nExpr = c.number(keel::as<keel::i64>(n));
        const Expr kN = c.div(c.mul({nExpr, piSym}), a);
        const Expr basisX = c.func("sin", c.mul({kN, x}));
        const Expr intN =
            definiteIntegralOn0L(c, c.mul({topProfile, basisX}), x, a, budget);
        if (intN.is_null()) {
            out.reason.assign("unable to compute Laplace Fourier mode on [0, a]");
            return out;
        }
        const Expr aN = c.simplify(c.mul({twoOverA, intN}));
        if (isZeroSimp(c, aN))
            continue;
        const Expr sinhY = c.func("sinh", c.mul({kN, y}));
        const Expr sinhB = c.func("sinh", c.mul({kN, b}));
        modeTerms.push_back(c.mul({aN, c.div(sinhY, sinhB), basisX}));
    }

    const Expr uCand =
        modeTerms.empty() ? c.zero() : c.simplify(c.add(modeTerms));
    const Expr uxx = c.diff(c.diff(uCand, x), x);
    const Expr uyy = c.diff(c.diff(uCand, y), y);
    const Expr lapRes = c.add({uxx, uyy});

    if (isZeroSimp(c, lapRes) &&
        isZeroSimp(c, c.subs(uCand, x, c.zero())) &&
        isZeroSimp(c, c.subs(uCand, x, a)) &&
        isZeroSimp(c, c.subs(uCand, y, c.zero()))) {
        out.status = PdeResult::Status::Proved;
        out.u = uCand;
        return out;
    }

    out.reason.assign("2D Laplace Fourier solution failed harmonic or boundary certificate");
    return out;
}

} // namespace keel::cas
