#include "keel/core.h"
#include "keel/cas/core/expr.h"

#include "cas_internal.h"

namespace keel::cas {

Expr Ctx::diff(Expr e, Expr var)
{
    if (e.is_null() || var.is_null())
        return Expr();
    KEEL_CAS_ASSERT(kind(var) == NodeKind::Symbol && "diff variable must be a Symbol");
    keel::HashMap<keel::u32, Expr> memo;
    return diff_rec(e, var, memo);
}

Expr Ctx::diff_rec(Expr e, Expr var, keel::HashMap<keel::u32, Expr> &memo)
{
    if (e.is_null())
        return Expr();
    if (const Expr *cached = memo.get(id(e)))
        return *cached;

    Expr result;
    switch (kind(e)) {
    case NodeKind::Number:
        result = zero();
        break;
    case NodeKind::Symbol:
        result = (e == var) ? one() : zero();
        break;
    case NodeKind::Add: {
        keel::Array<Expr> ds;
        bool failed = false;
        for (keel::usize i = 0; i < child_count(e); ++i) {
            const Expr di = diff_rec(child(e, i), var, memo);
            if (di.is_null()) {
                failed = true;
                break;
            }
            ds.push_back(di);
        }
        if (!failed)
            result = add(ds);
        break;
    }
    case NodeKind::Mul: {
        // n-ary product rule: sum_i (d(fi) * prod_{j != i} fj).
        const keel::usize n = child_count(e);
        keel::Array<Expr> terms;
        bool failed = false;
        for (keel::usize i = 0; i < n; ++i) {
            const Expr di = diff_rec(child(e, i), var, memo);
            if (di.is_null()) {
                failed = true;
                break;
            }
            keel::Array<Expr> factors;
            factors.push_back(di);
            for (keel::usize j = 0; j < n; ++j)
                if (j != i)
                    factors.push_back(child(e, j));
            terms.push_back(mul(factors));
        }
        if (!failed)
            result = add(terms);
        break;
    }
    case NodeKind::Pow: {
        const Expr u = child(e, 0);
        const Expr v = child(e, 1);
        if (kind(v) == NodeKind::Number) {
            // d(u^c) = c * u^(c-1) * u'
            const Expr du = diff_rec(u, var, memo);
            if (du.is_null())
                break;
            if (is_zero(du)) {
                result = zero();
                break;
            }
            const Rational c = number_value(v);
            result = mul({number(c),
                          pow(u, number(c - Rational(keel::i64{1}))),
                          du});
        } else if (kind(u) == NodeKind::Number) {
            // d(a^v) = a^v * log(a) * v'
            const Expr dv = diff_rec(v, var, memo);
            if (dv.is_null())
                break;
            if (is_zero(dv)) {
                result = zero();
                break;
            }
            result = mul({e, func("log", u), dv});
        } else {
            // d(u^v) = u^v * (v' * log(u) + v * u'/u). The guards keep the
            // u^(-1) factor from being built when u is a constant (its
            // evaluation could be singular, e.g. log(0)).
            const Expr du = diff_rec(u, var, memo);
            const Expr dv = diff_rec(v, var, memo);
            if (du.is_null() || dv.is_null())
                break;
            if (is_zero(du) && is_zero(dv)) {
                result = zero();
            } else if (is_zero(du)) {
                result = mul({e, mul({dv, func("log", u)})});
            } else {
                result = mul({e,
                              add({mul({dv, func("log", u)}),
                                   mul({v, mul({du, pow(u, number(keel::i64{-1}))})})})});
            }
        }
        break;
    }
    case NodeKind::RootOf:
        result = zero();
        break;
    case NodeKind::Func: {
        const keel::StringRef name = func_name(e);
        if (child_count(e) == 2 &&
            (name == "__eq" || name == "__ne" || name == "__lt" ||
             name == "__le" || name == "__gt" || name == "__ge")) {
            const Expr dl = diff_rec(child(e, 0), var, memo);
            const Expr dr = diff_rec(child(e, 1), var, memo);
            if (!dl.is_null() && !dr.is_null())
                result = func(name, dl, dr);
            break;
        }
        if (name == "diff" && child_count(e) == 2) {
            if (child(e, 1) == var) {
                result = func("diff", {child(e, 0), var, number(keel::i64{2})});
            } else {
                const Expr df = diff_rec(child(e, 0), var, memo);
                if (df.is_null())
                    break;
                result = is_zero(df) ? zero() : func("diff", {e, var});
            }
            break;
        }
        if (name == "diff" && child_count(e) == 3) {
            if (child(e, 1) == var) {
                result = func("diff", {child(e, 0), var, add({child(e, 2), one()})});
            } else {
                const Expr df = diff_rec(child(e, 0), var, memo);
                if (df.is_null())
                    break;
                result = is_zero(df) ? zero() : func("diff", {e, var});
            }
            break;
        }
        if (child_count(e) == 4 && name == "hypergeom2F1") {
            const Expr a = child(e, 0);
            const Expr b = child(e, 1);
            const Expr cParam = child(e, 2);
            const Expr u = child(e, 3);
            const Expr da = diff_rec(a, var, memo);
            const Expr db = diff_rec(b, var, memo);
            const Expr dc = diff_rec(cParam, var, memo);
            const Expr du = diff_rec(u, var, memo);
            if (da.is_null() || db.is_null() || dc.is_null() || du.is_null())
                break;
            if (is_zero(da) && is_zero(db) && is_zero(dc)) {
                if (is_zero(du) || is_zero(a) || is_zero(b)) {
                    result = zero();
                } else if (!is_zero(cParam)) {
                    const Expr a1 = add({a, one()});
                    const Expr b1 = add({b, one()});
                    const Expr c1 = add({cParam, one()});
                    result = mul({
                        a, b, pow(cParam, number(keel::i64{-1})),
                        func("hypergeom2F1", {a1, b1, c1, u}), du});
                }
            }
            break;
        }
        if (child_count(e) == 3 && name == "hypergeom1F1") {
            const Expr a = child(e, 0);
            const Expr b = child(e, 1);
            const Expr u = child(e, 2);
            const Expr da = diff_rec(a, var, memo);
            const Expr db = diff_rec(b, var, memo);
            const Expr du = diff_rec(u, var, memo);
            if (da.is_null() || db.is_null() || du.is_null())
                break;
            if (is_zero(da) && is_zero(db)) {
                if (is_zero(du) || is_zero(a)) {
                    result = zero();
                } else if (!is_zero(b)) {
                    const Expr a1 = add({a, one()});
                    const Expr b1 = add({b, one()});
                    result = mul({
                        a, pow(b, number(keel::i64{-1})),
                        func("hypergeom1F1", {a1, b1, u}), du});
                }
            }
            break;
        }
        if (child_count(e) == 2) {
            const Expr n = child(e, 0);
            const Expr u = child(e, 1);
            const Expr dn = diff_rec(n, var, memo);
            const Expr du = diff_rec(u, var, memo);
            if (dn.is_null() || du.is_null())
                break;
            if (is_zero(dn) && is_zero(du)) {
                result = zero();
                break;
            }
            if (name == "ellipticF" || name == "ellipticEInc" ||
                name == "ellipticE") {
                const Expr half = number(Rational(keel::i64{1}, BigInt(2)));
                const Expr mHalf = number(Rational(keel::i64{-1}, BigInt(2)));
                const Expr sinPhi = func("sin", n);
                const Expr cosPhi = func("cos", n);
                const Expr radArg = add({
                    one(),
                    neg(mul({u, pow(sinPhi, number(keel::i64{2}))}))});
                const Expr fInc = func("ellipticF", n, u);
                const Expr eInc = func("ellipticEInc", n, u);
                keel::Array<Expr> totalTerms;
                if (!is_zero(dn)) {
                    const Expr dPhi =
                        (name == "ellipticF") ? pow(radArg, mHalf)
                                              : pow(radArg, half);
                    totalTerms.push_back(mul({dPhi, dn}));
                }
                if (!is_zero(du)) {
                    const Expr oneMinusM = add({one(), neg(u)});
                    Expr dM;
                    if (name == "ellipticF") {
                        const Expr t1 = mul({
                            half,
                            add({eInc, neg(mul({oneMinusM, fInc}))}),
                            pow(u, number(keel::i64{-1})),
                            pow(oneMinusM, number(keel::i64{-1}))});
                        const Expr t2 = neg(mul({
                            half, sinPhi, cosPhi,
                            pow(oneMinusM, number(keel::i64{-1})),
                            pow(radArg, mHalf)}));
                        dM = add({t1, t2});
                    } else {
                        dM = mul({
                            half,
                            add({eInc, neg(fInc)}),
                            pow(u, number(keel::i64{-1}))});
                    }
                    totalTerms.push_back(mul({dM, du}));
                }
                result = totalTerms.size() == 1 ? totalTerms[0] : add(totalTerms);
                break;
            }
            if (name == "ellipticPi") {
                const Expr half = number(Rational(keel::i64{1}, BigInt(2)));
                const Expr km = func("ellipticK", u);
                const Expr em = func("ellipticE", u);
                const Expr mMinusN = add({u, neg(n)});
                const Expr nMinus1 = add({n, number(keel::i64{-1})});
                const Expr oneMinusM = add({one(), neg(u)});
                keel::Array<Expr> totalTerms;
                if (!is_zero(dn)) {
                    const Expr numN = add({
                        em,
                        mul({mMinusN, pow(n, number(keel::i64{-1})), km}),
                        mul({add({pow(n, number(keel::i64{2})), neg(u)}),
                             pow(n, number(keel::i64{-1})), e})});
                    const Expr dN = mul({
                        half, numN,
                        pow(mMinusN, number(keel::i64{-1})),
                        pow(nMinus1, number(keel::i64{-1}))});
                    totalTerms.push_back(mul({dN, dn}));
                }
                if (!is_zero(du)) {
                    const Expr numM = add({em, neg(mul({oneMinusM, e}))});
                    const Expr dM = mul({
                        half, numM,
                        pow(mMinusN, number(keel::i64{-1})),
                        pow(oneMinusM, number(keel::i64{-1}))});
                    totalTerms.push_back(mul({dM, du}));
                }
                result = totalTerms.size() == 1 ? totalTerms[0] : add(totalTerms);
                break;
            }
            if (name == "beta") {
                const Expr nPlusU = add({n, u});
                const Expr psiSum = func("digamma", nPlusU);
                keel::Array<Expr> totalTerms;
                if (!is_zero(dn)) {
                    totalTerms.push_back(mul({
                        e, add({func("digamma", n), neg(psiSum)}), dn}));
                }
                if (!is_zero(du)) {
                    totalTerms.push_back(mul({
                        e, add({func("digamma", u), neg(psiSum)}), du}));
                }
                result = totalTerms.size() == 1 ? totalTerms[0] : add(totalTerms);
                break;
            }
            if (name == "pochhammer") {
                const Expr nPlusU = add({n, u});
                const Expr psiSum = func("digamma", nPlusU);
                keel::Array<Expr> totalTerms;
                if (!is_zero(dn)) {
                    totalTerms.push_back(mul({
                        e, add({psiSum, neg(func("digamma", n))}), dn}));
                }
                if (!is_zero(du)) {
                    totalTerms.push_back(mul({e, psiSum, du}));
                }
                result = totalTerms.size() == 1 ? totalTerms[0] : add(totalTerms);
                break;
            }
            if (!is_zero(dn))
                break;
            if (name == "igamma") {
                const Expr nm1 = add({n, number(keel::i64{-1})});
                result = neg(mul({pow(u, nm1), func("exp", neg(u)), du}));
                break;
            }
            if (name == "gammainc") {
                const Expr nm1 = add({n, number(keel::i64{-1})});
                result = mul({pow(u, nm1), func("exp", neg(u)), du});
                break;
            }
            if (name == "hypergeom0F1") {
                const Expr np1 = add({n, one()});
                result = mul({
                    pow(n, number(keel::i64{-1})),
                    func("hypergeom0F1", np1, u), du});
                break;
            }
            if (name == "legendreP") {
                if (is_zero(n)) {
                    result = zero();
                } else {
                    const Expr nm1 = add({n, number(keel::i64{-1})});
                    const Expr num = mul({
                        n,
                        add({func("legendreP", nm1, u), neg(mul({u, e}))})});
                    const Expr den =
                        add({one(), neg(pow(u, number(keel::i64{2})))});
                    result = mul({num, pow(den, number(keel::i64{-1})), du});
                }
            } else if (name == "chebyshevT") {
                if (is_zero(n)) {
                    result = zero();
                } else {
                    const Expr nm1 = add({n, number(keel::i64{-1})});
                    result = mul({n, func("chebyshevU", nm1, u), du});
                }
            } else if (name == "chebyshevU") {
                if (is_zero(n)) {
                    result = zero();
                } else {
                    const Expr np1 = add({n, one()});
                    const Expr num = add({
                        mul({u, e}),
                        neg(mul({np1, func("chebyshevT", np1, u)}))});
                    const Expr den =
                        add({one(), neg(pow(u, number(keel::i64{2})))});
                    result = mul({num, pow(den, number(keel::i64{-1})), du});
                }
            } else if (name == "hermiteH") {
                if (is_zero(n)) {
                    result = zero();
                } else {
                    const Expr nm1 = add({n, number(keel::i64{-1})});
                    result = mul({number(keel::i64{2}), n,
                                  func("hermiteH", nm1, u), du});
                }
            } else if (name == "laguerreL") {
                if (is_zero(n)) {
                    result = zero();
                } else {
                    const Expr nm1 = add({n, number(keel::i64{-1})});
                    const Expr num =
                        mul({n, add({e, neg(func("laguerreL", nm1, u))})});
                    result = mul({num, pow(u, number(keel::i64{-1})), du});
                }
            } else if (name == "besselj" || name == "bessely" ||
                       name == "besselk") {
                const Expr np1 = add({n, one()});
                const Expr nextF = func(name, np1, u);
                if (is_zero(n)) {
                    result = mul({neg(nextF), du});
                } else {
                    result = mul({
                        add({mul({n, pow(u, number(keel::i64{-1})), e}),
                             neg(nextF)}),
                        du});
                }
            } else if (name == "besseli") {
                const Expr np1 = add({n, one()});
                const Expr nextF = func(name, np1, u);
                if (is_zero(n)) {
                    result = mul({nextF, du});
                } else {
                    result = mul({
                        add({mul({n, pow(u, number(keel::i64{-1})), e}),
                             nextF}),
                        du});
                }
            } else if (name == "polylog") {
                const Expr nm1 = add({n, number(keel::i64{-1})});
                result = mul({
                    func("polylog", nm1, u),
                    pow(u, number(keel::i64{-1})),
                    du});
            } else if (name == "bernoulliB" || name == "eulerE") {
                if (is_zero(n)) {
                    result = zero();
                } else {
                    const Expr nm1 = add({n, number(keel::i64{-1})});
                    result = mul({n, func(name, nm1, u), du});
                }
            } else {
                result = Expr();
            }
            break;
        }
        if (child_count(e) != 1) {
            result = Expr();
            break;
        }
        const Expr u = child(e, 0);
        const Expr du = diff_rec(u, var, memo);
        if (du.is_null())
            break;
        if (is_zero(du)) {
            result = zero();
            break;
        }
        if (name == "sqrt")
            result = mul({number(Rational(keel::i64{1}, BigInt(2))),
                          pow(u, number(Rational(keel::i64{-1}, BigInt(2)))),
                          du});
        else if (name == "exp")
            result = mul({e, du});
        else if (name == "log")
            result = mul({du, pow(u, number(keel::i64{-1}))});
        else if (name == "sin")
            result = mul({func("cos", u), du});
        else if (name == "cos")
            result = mul({neg(func("sin", u)), du});
        else if (name == "tan")
            result = mul({du, add({one(), pow(e, number(keel::i64{2}))})});
        else if (name == "cot")
            result = neg(mul({du, add({one(), pow(e, number(keel::i64{2}))})}));
        else if (name == "sec")
            result = mul({e, func("tan", u), du});
        else if (name == "csc")
            result = neg(mul({e, func("cot", u), du}));
        else if (name == "atan")
            result = mul({du, pow(add({one(), pow(u, number(keel::i64{2}))}),
                                  number(keel::i64{-1}))});
        else if (name == "acot")
            result = neg(mul({du, pow(add({one(), pow(u, number(keel::i64{2}))}),
                                      number(keel::i64{-1}))}));
        else if (name == "asin")
            result = mul({du, pow(add({one(), neg(pow(u, number(keel::i64{2})))}),
                                  number(Rational(keel::i64{-1}, BigInt(2))))});
        else if (name == "acos")
            result = neg(mul({du, pow(add({one(), neg(pow(u, number(keel::i64{2})))}),
                                      number(Rational(keel::i64{-1}, BigInt(2))))}));
        else if (name == "sinh")
            result = mul({func("cosh", u), du});
        else if (name == "cosh")
            result = mul({func("sinh", u), du});
        else if (name == "tanh")
            result = mul({du, add({one(), neg(pow(e, number(keel::i64{2})))})});
        else if (name == "coth")
            result = mul({du, add({one(), neg(pow(e, number(keel::i64{2})))})});
        else if (name == "sech")
            result = neg(mul({e, func("tanh", u), du}));
        else if (name == "csch")
            result = neg(mul({e, func("coth", u), du}));
        else if (name == "asinh")
            result = mul({du, pow(add({one(), pow(u, number(keel::i64{2}))}),
                                  number(Rational(keel::i64{-1}, BigInt(2))))});
        else if (name == "acosh")
            result = mul({du, pow(add({number(keel::i64{-1}), pow(u, number(keel::i64{2}))}),
                                  number(Rational(keel::i64{-1}, BigInt(2))))});
        else if (name == "atanh")
            result = mul({du, pow(add({one(), neg(pow(u, number(keel::i64{2})))}),
                                  number(keel::i64{-1}))});
        else if (name == "erf")
            result = mul({number(keel::i64{2}),
                          pow(symbol("pi"),
                              number(Rational(keel::i64{-1}, BigInt(2)))),
                          func("exp", neg(pow(u, number(keel::i64{2})))),
                          du});
        else if (name == "erfc")
            result = neg(mul({number(keel::i64{2}),
                              pow(symbol("pi"),
                                  number(Rational(keel::i64{-1}, BigInt(2)))),
                              func("exp", neg(pow(u, number(keel::i64{2})))),
                              du}));
        else if (name == "erfi")
            result = mul({number(keel::i64{2}),
                          pow(symbol("pi"),
                              number(Rational(keel::i64{-1}, BigInt(2)))),
                          func("exp", pow(u, number(keel::i64{2}))),
                          du});
        else if (name == "Ei")
            result = mul({func("exp", u), pow(u, number(keel::i64{-1})), du});
        else if (name == "li")
            result = mul(
                {pow(func("log", u), number(keel::i64{-1})), du});
        else if (name == "Si")
            result = mul({func("sin", u), pow(u, number(keel::i64{-1})), du});
        else if (name == "Ci")
            result = mul({func("cos", u), pow(u, number(keel::i64{-1})), du});
        else if (name == "FresnelS")
            result = mul(
                {func("sin", mul({number(Rational(keel::i64{1}, BigInt(2))),
                                  symbol("pi"),
                                  pow(u, number(keel::i64{2}))})),
                 du});
        else if (name == "FresnelC")
            result = mul(
                {func("cos", mul({number(Rational(keel::i64{1}, BigInt(2))),
                                  symbol("pi"),
                                  pow(u, number(keel::i64{2}))})),
                 du});
        else if (name == "dilog" || name == "Li2" || name == "polylog2")
            result = neg(mul({func("log", add({one(), neg(u)})),
                              pow(u, number(keel::i64{-1})), du}));
        else if (name == "gamma")
            result = mul({e, func("digamma", u), du});
        else if (name == "factorial") {
            const Expr up1 = add({u, one()});
            result = mul({e, func("digamma", up1), du});
        } else if (name == "lgamma" || name == "loggamma")
            result = mul({func("digamma", u), du});
        else if (name == "digamma" || name == "psi")
            result = mul({func("trigamma", u), du});
        else if (name == "airyAi")
            result = mul({func("airyAiPrime", u), du});
        else if (name == "airyAiPrime")
            result = mul({u, func("airyAi", u), du});
        else if (name == "airyBi")
            result = mul({func("airyBiPrime", u), du});
        else if (name == "airyBiPrime")
            result = mul({u, func("airyBi", u), du});
        else if (name == "ellipticK") {
            const Expr half = number(Rational(keel::i64{1}, BigInt(2)));
            const Expr oneMinusU = add({one(), neg(u)});
            const Expr num = add({
                func("ellipticE", u),
                neg(mul({oneMinusU, e}))});
            result = mul({
                half, num,
                pow(u, number(keel::i64{-1})),
                pow(oneMinusU, number(keel::i64{-1})),
                du});
        } else if (name == "ellipticE") {
            const Expr half = number(Rational(keel::i64{1}, BigInt(2)));
            const Expr num = add({e, neg(func("ellipticK", u))});
            result = mul({
                half, num,
                pow(u, number(keel::i64{-1})),
                du});
        } else if (name == "F") {
            result = mul({func("dF", u), du});
        } else if (name == "dF") {
            result = mul({func("ddF", u), du});
        } else if (name == "F1") {
            result = mul({func("dF1", u), du});
        } else if (name == "dF1") {
            result = mul({func("ddF1", u), du});
        } else if (name == "F2") {
            result = mul({func("dF2", u), du});
        } else if (name == "dF2") {
            result = mul({func("ddF2", u), du});
        } else {
            KEEL_CAS_ASSERT(!"diff: unsupported function");
            result = Expr();
        }
        break;
    }
    }

    memo.try_insert(id(e), result);
    return result;
}

} // namespace keel::cas
