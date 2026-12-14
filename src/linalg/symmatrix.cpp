#include "keel/core.h"
#include "keel/algo.h"
#include "keel/math.h"
#include "stem/cas/linalg/symmatrix.h"

#include "stem/cas/core/simplify.h"
#include "stem/cas/core/symsolve.h"
#include "stem/cas/integrate/ratint.h"
#include "stem/cas/poly/upoly.h"
#include "stem/cas/poly/zassenhaus.h"
#include "stem/cas/transform/laplace.h"

#include "keel/array.h"
#include "keel/format.h"
#include "keel/string.h"

#include "cas_internal.h"

using namespace keel;

namespace stem::cas {

namespace {

bool checkLinalgBudget(const Ctx &c, Budget *budget)
{
    if (!budget)
        return true;
    return budget->step() && budget->record_arena_bytes(c.node_count() * 32);
}

void collectSymbolsAndCheckPureRat(const Ctx &c, Expr e,
                                   keel::Array<Expr> &syms, bool &pureRat)
{
    if (e.is_null()) {
        pureRat = false;
        return;
    }
    switch (c.kind(e)) {
    case NodeKind::Number:
        return;
    case NodeKind::Symbol:
        if (keel::find(syms.begin(), syms.end(), e) == syms.end())
            syms.push_back(e);
        return;
    case NodeKind::RootOf:
    case NodeKind::Func:
        pureRat = false;
        return;
    case NodeKind::Pow: {
        collectSymbolsAndCheckPureRat(c, c.child(e, 0), syms, pureRat);
        const Expr ex = c.child(e, 1);
        if (c.kind(ex) != NodeKind::Number ||
            !(c.number_value(ex).den() == BigInt(1))) {
            pureRat = false;
        }
        return;
    }
    case NodeKind::Add:
    case NodeKind::Mul:
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            collectSymbolsAndCheckPureRat(c, c.child(e, i), syms, pureRat);
        return;
    }
}

Expr upolyToExpr(Ctx &c, const UPoly &p, Expr var)
{
    if (p.is_zero())
        return c.zero();
    keel::Array<Expr> terms;
    for (keel::usize i = 0; i < p.coeffs().size(); ++i) {
        const Rational &k = p.coeff(i);
        if (k.is_zero())
            continue;
        if (i == 0) {
            terms.push_back(c.number(k));
        } else if (i == 1) {
            terms.push_back(c.mul({c.number(k), var}));
        } else {
            terms.push_back(c.mul(
                {c.number(k), c.pow(var, c.number(keel::as<keel::i64>(i)))}));
        }
    }
    return terms.empty() ? c.zero() : c.add(terms);
}

struct FormalFrac
{
    Expr num;
    Expr den;
};

FormalFrac toFormalFrac(Ctx &c, Expr e, bool splitFracPow = false)
{
    if (e.is_null())
        return {Expr(), Expr()};
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return {e, c.one()};
    case NodeKind::Func: {
        keel::Array<Expr> args;
        args.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr arg = simplify_rational_expr(c, c.child(e, i));
            if (arg.is_null())
                return {Expr(), Expr()};
            args.push_back(arg);
        }
        const Expr fn = c.func(c.func_name(e), args);
        Rational r;
        if (detail::eval_exact_into(c, fn, {}, r))
            return {c.number(r), c.one()};
        return {fn, c.one()};
    }
    case NodeKind::Pow: {
        const Expr b = c.child(e, 0);
        const Expr ex = c.child(e, 1);
        if (c.kind(ex) == NodeKind::Number) {
            const Rational &rv = c.number_value(ex);
            keel::i64 k = 0;
            if (rv.den() == BigInt(1) && detail::fits_i64_into(rv.num(), k) &&
                keel::abs(k) <= 64) {
                const FormalFrac bf = toFormalFrac(c, b, splitFracPow);
                if (bf.num.is_null() || bf.den.is_null())
                    return {Expr(), Expr()};
                if (k == 0)
                    return {c.one(), c.one()};
                if (k > 0) {
                    const Expr ek = c.number(k);
                    return {c.expand(c.pow(bf.num, ek)),
                            c.expand(c.pow(bf.den, ek))};
                }
                if (c.is_zero(bf.num))
                    return {Expr(), Expr()};
                const Expr ek = c.number(-k);
                return {c.expand(c.pow(bf.den, ek)),
                        c.expand(c.pow(bf.num, ek))};
            }
            if (splitFracPow && rv.den() > BigInt(1)) {
                BigInt kBig = rv.num() / rv.den();
                BigInt rBig = rv.num() % rv.den();
                if (rBig.signum() < 0) {
                    kBig = kBig - BigInt(1);
                    rBig = rBig + rv.den();
                }
                keel::i64 kFloor = 0;
                if (detail::fits_i64_into(kBig, kFloor) && keel::abs(kFloor) <= 16) {
                    const Expr sb = simplify_rational_expr(c, b);
                    if (sb.is_null() || c.is_zero(sb))
                        return {Expr(), Expr()};
                    const Expr rad =
                        c.pow(sb, c.number(Rational(rBig, rv.den())));
                    if (kFloor == 0)
                        return {rad, c.one()};
                    if (kFloor > 0) {
                        return {c.expand(c.mul(
                                    {rad, c.expand(c.pow(sb, c.number(kFloor)))})),
                                c.one()};
                    }
                    return {rad, c.expand(c.pow(sb, c.number(-kFloor)))};
                }
            }
            if (rv.signum() < 0) {
                const Expr sb = simplify_rational_expr(c, b);
                if (sb.is_null() || c.is_zero(sb))
                    return {Expr(), Expr()};
                return {c.one(), c.expand(c.pow(sb, c.number(-rv)))};
            }
        }
        const Expr sb = simplify_rational_expr(c, b);
        const Expr sex = simplify_rational_expr(c, ex);
        if (sb.is_null() || sex.is_null())
            return {Expr(), Expr()};
        return {c.expand(c.pow(sb, sex)), c.one()};
    }
    case NodeKind::Mul: {
        Expr numAcc = c.one();
        Expr denAcc = c.one();
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const FormalFrac cf = toFormalFrac(c, c.child(e, i), splitFracPow);
            if (cf.num.is_null() || cf.den.is_null())
                return {Expr(), Expr()};
            numAcc = c.expand(c.mul({numAcc, cf.num}));
            denAcc = c.expand(c.mul({denAcc, cf.den}));
        }
        return {numAcc, denAcc};
    }
    case NodeKind::Add: {
        Expr numAcc = c.zero();
        Expr denAcc = c.one();
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const FormalFrac cf = toFormalFrac(c, c.child(e, i), splitFracPow);
            if (cf.num.is_null() || cf.den.is_null())
                return {Expr(), Expr()};
            if (c.is_zero(cf.num))
                continue;
            if (c.is_zero(numAcc)) {
                numAcc = cf.num;
                denAcc = cf.den;
            } else if (denAcc == cf.den) {
                numAcc = c.expand(c.add({numAcc, cf.num}));
            } else {
                numAcc = c.expand(
                    c.add({c.mul({numAcc, cf.den}), c.mul({cf.num, denAcc})}));
                denAcc = c.expand(c.mul({denAcc, cf.den}));
            }
            if (c.is_zero(numAcc))
                denAcc = c.one();
        }
        return {numAcc, denAcc};
    }
    }
    return {e, c.one()};
}

bool isZeroSymbolic(Ctx &c, Expr e)
{
    if (e.is_null())
        return false;
    if (c.is_zero(e))
        return true;
    const Expr s = simplify_rational_expr(c, e);
    return !s.is_null() && c.is_zero(s);
}

// Extract the common monomial factor and leading rational coefficient from an
// expanded sum `e`, writing `e = scaleMonomOut * primOut` where `primOut` has
// no common factor across its additive terms and unit leading rational coeff.
void splitMonomialAndScale(Ctx &c, Expr e, Expr &scaleMonomOut, Expr &primOut)
{
    keel::Array<Expr> terms;
    if (c.kind(e) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            terms.push_back(c.child(e, i));
    } else {
        terms.push_back(e);
    }

    auto decomposeTerm = [&](Expr t,
                             keel::Array<keel::Pair<Expr, keel::i64>> &facs) {
        auto inspect = [&](Expr f) {
            if (c.kind(f) == NodeKind::Number)
                return;
            if (c.kind(f) == NodeKind::Pow &&
                c.kind(c.child(f, 1)) == NodeKind::Number) {
                const Rational &rv = c.number_value(c.child(f, 1));
                keel::i64 k = 0;
                if (rv.den() == BigInt(1) && detail::fits_i64_into(rv.num(), k) && k >= 1) {
                    facs.emplace_back(c.child(f, 0), k);
                    return;
                }
            }
            facs.emplace_back(f, 1);
        };
        if (c.kind(t) == NodeKind::Mul) {
            for (keel::usize i = 0; i < c.child_count(t); ++i)
                inspect(c.child(t, i));
        } else {
            inspect(t);
        }
    };

    keel::Array<keel::Pair<Expr, keel::i64>> common;
    decomposeTerm(terms[0], common);
    for (keel::usize i = 1; i < terms.size() && !common.empty(); ++i) {
        keel::Array<keel::Pair<Expr, keel::i64>> cur;
        decomposeTerm(terms[i], cur);
        keel::Array<keel::Pair<Expr, keel::i64>> nextCommon;
        for (const auto & cf : common) {
            for (const auto &tf : cur) {
                if (cf.first == tf.first) {
                    nextCommon.emplace_back(cf.first,
                                            keel::min(cf.second, tf.second));
                    break;
                }
            }
        }
        common = keel::move(nextCommon);
    }

    keel::Array<Expr> monomFacs;
    keel::Array<Expr> invMonomFacs;
    for (const auto &cf : common) {
        monomFacs.push_back(c.pow(cf.first, c.number(cf.second)));
        invMonomFacs.push_back(c.pow(cf.first, c.number(-cf.second)));
    }
    const Expr monom = monomFacs.empty() ? c.one() : c.mul(monomFacs);
    const Expr invMonom = invMonomFacs.empty() ? c.one() : c.mul(invMonomFacs);

    const Expr rawPrim =
        invMonomFacs.empty() ? e : c.expand(c.mul({e, invMonom}));

    // Normalize by the rational coefficient of the first additive term of rawPrim.
    const Expr firstTerm =
        (c.kind(rawPrim) == NodeKind::Add && c.child_count(rawPrim) > 0)
            ? c.child(rawPrim, 0)
            : rawPrim;
    Rational leadCoef(keel::i64{1});
    if (c.kind(firstTerm) == NodeKind::Number) {
        leadCoef = c.number_value(firstTerm);
    } else if (c.kind(firstTerm) == NodeKind::Mul &&
               c.child_count(firstTerm) > 0 &&
               c.kind(c.child(firstTerm, 0)) == NodeKind::Number) {
        leadCoef = c.number_value(c.child(firstTerm, 0));
    }
    if (leadCoef.is_zero())
        leadCoef = Rational(keel::i64{1});

    scaleMonomOut = c.mul({c.number(leadCoef), monom});
    primOut = (leadCoef == Rational(keel::i64{1}))
                  ? rawPrim
                  : c.expand(c.mul(
                        {c.number(Rational(keel::i64{1}) / leadCoef),
                         rawPrim}));
}

bool extractPolyCoeffsInSym(Ctx &c, Expr e, Expr var,
                            keel::Array<Expr> &coeffsOut)
{
    const Expr expd = c.expand(e);
    keel::Array<Expr> terms;
    if (c.kind(expd) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(expd); ++i)
            terms.push_back(c.child(expd, i));
    } else {
        terms.push_back(expd);
    }

    keel::i32 maxDeg = 0;
    keel::Array<keel::Pair<keel::i32, Expr>> parsed;
    parsed.reserve(terms.size());
    for (const Expr &t : terms) {
        if (c.is_zero(t))
            continue;
        keel::i32 deg = 0;
        keel::Array<Expr> rest;
        auto inspect = [&](Expr f) -> bool {
            if (f == var) {
                deg += 1;
                return true;
            }
            if (c.kind(f) == NodeKind::Pow && c.child(f, 0) == var &&
                c.kind(c.child(f, 1)) == NodeKind::Number) {
                const Rational &rv = c.number_value(c.child(f, 1));
                keel::i64 k = 0;
                if (rv.den() == BigInt(1) && detail::fits_i64_into(rv.num(), k) && k >= 0 &&
                    k <= 24) {
                    deg += keel::as<keel::i32>(k);
                    return true;
                }
                return false;
            }
            rest.push_back(f);
            return true;
        };
        if (c.kind(t) == NodeKind::Mul) {
            for (keel::usize i = 0; i < c.child_count(t); ++i) {
                if (!inspect(c.child(t, i)))
                    return false;
            }
        } else {
            if (!inspect(t))
                return false;
        }
        if (deg > 24)
            return false;
        maxDeg = keel::max(maxDeg, deg);
        parsed.emplace_back(deg, rest.empty() ? c.one() : c.mul(rest));
    }

    coeffsOut.assign(maxDeg + 1, c.zero());
    for (const auto &pr : parsed) {
        const keel::usize idx = keel::as<keel::usize>(pr.first);
        coeffsOut[idx] = c.expand(c.add({coeffsOut[idx], pr.second}));
    }
    while (!coeffsOut.empty() && c.is_zero(coeffsOut.back()))
        coeffsOut.pop_back();
    return true;
}

bool polyDivExactMulti(Ctx &c, Expr P, Expr Q, keel::ArrayRef<Expr> syms,
                       keel::usize symIdx, Expr &quotOut)
{
    if (c.is_zero(Q))
        return false;
    if (c.is_zero(P)) {
        quotOut = c.zero();
        return true;
    }
    if (P == Q) {
        quotOut = c.one();
        return true;
    }
    if (symIdx >= syms.size()) {
        if (c.kind(P) == NodeKind::Number && c.kind(Q) == NodeKind::Number) {
            quotOut = c.number(c.number_value(P) / c.number_value(Q));
            return true;
        }
        return false;
    }

    const Expr var = syms[symIdx];
    keel::Array<Expr> pCoeffs, qCoeffs;
    if (!extractPolyCoeffsInSym(c, P, var, pCoeffs) ||
        !extractPolyCoeffsInSym(c, Q, var, qCoeffs) || qCoeffs.empty())
        return false;

    if (pCoeffs.empty()) {
        quotOut = c.zero();
        return true;
    }

    const keel::i32 degP = keel::as<keel::i32>(pCoeffs.size()) - 1;
    const keel::i32 degQ = keel::as<keel::i32>(qCoeffs.size()) - 1;
    if (degP < degQ)
        return false;

    if (degQ == 0) {
        keel::Array<Expr> terms;
        for (keel::i32 k = 0; k <= degP; ++k) {
            if (c.is_zero(pCoeffs[keel::as<keel::usize>(k)]))
                continue;
            Expr qk;
            if (!polyDivExactMulti(c, pCoeffs[keel::as<keel::usize>(k)],
                                   qCoeffs[0], syms, symIdx + 1, qk))
                return false;
            const Expr vPow =
                (k == 0)
                    ? c.one()
                    : (k == 1
                           ? var
                           : c.pow(var, c.number(keel::as<keel::i64>(k))));
            terms.push_back(c.mul({qk, vPow}));
        }
        quotOut = terms.empty() ? c.zero() : c.expand(c.add(terms));
        return true;
    }

    Expr R = P;
    keel::Array<Expr> qTerms;
    for (keel::i32 step = 0; step <= degP - degQ + 1; ++step) {
        keel::Array<Expr> rCoeffs;
        if (!extractPolyCoeffsInSym(c, R, var, rCoeffs))
            return false;
        if (rCoeffs.empty()) {
            quotOut = qTerms.empty() ? c.zero() : c.expand(c.add(qTerms));
            return true;
        }
        const keel::i32 degR = keel::as<keel::i32>(rCoeffs.size()) - 1;
        if (degR < degQ)
            return false;
        Expr lcQuot;
        if (!polyDivExactMulti(c, rCoeffs[keel::as<keel::usize>(degR)],
                               qCoeffs[keel::as<keel::usize>(degQ)], syms,
                               symIdx + 1, lcQuot))
            return false;
        const keel::i32 dDiff = degR - degQ;
        const Expr vPow =
            (dDiff == 0)
                ? c.one()
                : (dDiff == 1
                       ? var
                       : c.pow(var,
                               c.number(keel::as<keel::i64>(dDiff))));
        const Expr term = c.expand(c.mul({lcQuot, vPow}));
        qTerms.push_back(term);
        R = c.expand(c.add({R, c.neg(c.mul({term, Q}))}));
    }
    return false;
}

} // namespace

Expr simplify_rational_expr(Ctx &c, Expr e)
{
    if (e.is_null())
        return Expr();
    Rational r;
    if (detail::eval_exact_into(c, e, {}, r))
        return c.number(r);

    FormalFrac f = toFormalFrac(c, e);
    if (f.num.is_null() || f.den.is_null() || c.is_zero(f.den))
        return Expr();
    if (c.is_zero(f.num))
        return c.zero();
    if (f.den == c.one())
        return f.num;
    if (f.num == f.den)
        return c.one();
    if (c.is_zero(c.expand(c.add({f.num, f.den}))))
        return c.number(keel::i64{-1});
    if (c.kind(f.den) == NodeKind::Number) {
        return c.expand(
            c.mul({c.number(Rational(keel::i64{1}) / c.number_value(f.den)),
                   f.num}));
    }

    // Cancel common monomial content and proportional cofactor sums.
    {
        Expr smNum, primNum, smDen, primDen;
        splitMonomialAndScale(c, f.num, smNum, primNum);
        splitMonomialAndScale(c, f.den, smDen, primDen);
        const Expr smRatio = c.div(smNum, smDen);
        if (primNum == primDen) {
            return smRatio;
        }
        FormalFrac smFrac = toFormalFrac(c, smRatio);
        if (!smFrac.num.is_null() && !smFrac.den.is_null()) {
            f.num = c.expand(c.mul({smFrac.num, primNum}));
            f.den = c.expand(c.mul({smFrac.den, primDen}));
            if (f.den == c.one())
                return f.num;
        }
    }

    // Univariate polynomial GCD cancellation in Q(var).
    keel::Array<Expr> syms;
    bool pureRat = true;
    collectSymbolsAndCheckPureRat(c, f.num, syms, pureRat);
    collectSymbolsAndCheckPureRat(c, f.den, syms, pureRat);
    if (pureRat && syms.size() == 1) {
        UPoly upN, upD;
        const Expr combined = c.div(f.num, f.den);
        if (!combined.is_null() && detail::to_rational_into(c, combined, syms[0], upN, upD) &&
            !upD.is_zero()) {
            const UPoly g = UPoly::gcd(upN, upD);
            if (!g.is_const()) {
                UPoly remG;
                detail::upoly_div_mod_into(upN, g, upN, remG);
                detail::upoly_div_mod_into(upD, g, upD, remG);
            }
            const Rational lcD = upD.lc();
            upN = upN * (Rational(keel::i64{1}) / lcD);
            upD.make_monic();
            const Expr rN = upolyToExpr(c, upN, syms[0]);
            if (upD.is_const())
                return rN;
            const Expr rD = upolyToExpr(c, upD, syms[0]);
            return c.div(rN, rD);
        }
    } else if (pureRat && syms.size() >= 2 && syms.size() <= 6) {
        Expr quot;
        if (polyDivExactMulti(c, f.num, f.den, syms, 0, quot))
            return quot;
        if (polyDivExactMulti(c, f.den, f.num, syms, 0, quot) &&
            !c.is_zero(quot))
            return c.pow(quot, c.number(keel::i64{-1}));
    } else if (!pureRat && c.kind(e) == NodeKind::Add) {
        const FormalFrac fRad = toFormalFrac(c, e, true);
        if (!fRad.num.is_null() && !fRad.den.is_null() &&
            !c.is_zero(fRad.den) && c.is_zero(fRad.num)) {
            return c.zero();
        }
    }

    return c.div(f.num, f.den);
}

// ============================================================================
// SymMatrix methods
// ============================================================================

SymMatrix::SymMatrix(keel::usize rows, keel::usize cols, Expr fill, Allocator* alloc)
    : m_rows(rows), m_cols(cols), m_data(rows * cols, fill, alloc)
{
}

SymMatrix::SymMatrix(keel::usize rows, keel::usize cols,
                     ArrayRef<Expr> col_major_entries, Allocator* alloc)
    : m_rows(rows), m_cols(cols), m_data(Array<Expr>::from(col_major_entries, alloc))
{
    KEEL_DEBUG_ASSERT(m_data.size() == m_rows * m_cols);
}

SymMatrix SymMatrix::from_row_major(
    keel::usize rows,
    keel::usize cols,
    ArrayRef<Expr> row_major_entries,
    Allocator* alloc
) {
    KEEL_DEBUG_ASSERT(row_major_entries.size() == rows * cols);
    SymMatrix out(rows, cols, Expr{}, alloc);
    for (keel::usize r = 0; r < rows; ++r) {
        for (keel::usize col = 0; col < cols; ++col) {
            out.at(r, col) = row_major_entries[r * cols + col];
        }
    }
    return out;
}

SymMatrix SymMatrix::zeros(Ctx &c, keel::usize rows, keel::usize cols, Allocator* alloc)
{
    return SymMatrix(rows, cols, c.zero(), alloc);
}

SymMatrix SymMatrix::eye(Ctx &c, keel::usize n, Allocator* alloc)
{
    SymMatrix m = zeros(c, n, n, alloc);
    const Expr one = c.one();
    for (keel::usize i = 0; i < n; ++i)
        m.at(i, i) = one;
    return m;
}

SymMatrix SymMatrix::diag(Ctx &c, keel::ArrayRef<Expr> d, Allocator* alloc)
{
    const keel::usize n = d.size();
    SymMatrix m = zeros(c, n, n, alloc);
    for (keel::usize i = 0; i < n; ++i)
        m.at(i, i) = d[i];
    return m;
}

SymMatrix SymMatrix::column(keel::ArrayRef<Expr> v, Allocator* alloc)
{
    return SymMatrix(v.size(), 1, v, alloc);
}

SymMatrix SymMatrix::row(keel::ArrayRef<Expr> v, Allocator* alloc)
{
    return SymMatrix(1, v.size(), v, alloc);
}

SymMatrix SymMatrix::transpose() const
{
    SymMatrix out(m_cols, m_rows);
    for (keel::usize r = 0; r < m_rows; ++r)
        for (keel::usize col = 0; col < m_cols; ++col)
            out.at(col, r) = at(r, col);
    return out;
}

Result<SymMatrix> SymMatrix::add(Ctx &c, const SymMatrix &other) const
{
    if (m_rows != other.m_rows || m_cols != other.m_cols)
        return Error{ErrorCode::InvalidArgument};
    SymMatrix out(m_rows, m_cols);
    for (keel::usize i = 0; i < m_data.size(); ++i)
        out.m_data[i] = simplify_rational_expr(c, c.add({m_data[i], other.m_data[i]}));
    return out;
}

Result<SymMatrix> SymMatrix::sub(Ctx &c, const SymMatrix &other) const
{
    if (m_rows != other.m_rows || m_cols != other.m_cols)
        return Error{ErrorCode::InvalidArgument};
    SymMatrix out(m_rows, m_cols);
    for (keel::usize i = 0; i < m_data.size(); ++i)
        out.m_data[i] =
            simplify_rational_expr(c, c.add({m_data[i], c.neg(other.m_data[i])}));
    return out;
}

Result<SymMatrix> SymMatrix::mul(Ctx &c, const SymMatrix &other) const
{
    if (m_cols != other.m_rows)
        return Error{ErrorCode::InvalidArgument};
    SymMatrix out(m_rows, other.m_cols, c.zero());
    for (keel::usize j = 0; j < other.m_cols; ++j) {
        for (keel::usize i = 0; i < m_rows; ++i) {
            keel::Array<Expr> terms;
            for (keel::usize k = 0; k < m_cols; ++k) {
                const Expr a = at(i, k);
                const Expr b = other.at(k, j);
                if (!c.is_zero(a) && !c.is_zero(b))
                    terms.push_back(c.mul({a, b}));
            }
            out.at(i, j) = terms.empty()
                               ? c.zero()
                               : simplify_rational_expr(c, c.add(terms));
        }
    }
    return out;
}

SymMatrix SymMatrix::scale(Ctx &c, Expr scalar) const
{
    SymMatrix out(m_rows, m_cols);
    for (keel::usize i = 0; i < m_data.size(); ++i)
        out.m_data[i] = simplify_rational_expr(c, c.mul({scalar, m_data[i]}));
    return out;
}

SymMatrix SymMatrix::expand(Ctx &c) const
{
    SymMatrix out(m_rows, m_cols);
    for (keel::usize i = 0; i < m_data.size(); ++i)
        out.m_data[i] = simplify_rational_expr(c, m_data[i]);
    return out;
}

SymMatrix SymMatrix::diff(Ctx &c, Expr var) const
{
    SymMatrix out(m_rows, m_cols);
    for (keel::usize i = 0; i < m_data.size(); ++i)
        out.m_data[i] = simplify_rational_expr(c, c.diff(m_data[i], var));
    return out;
}

SymMatrix SymMatrix::subs(Ctx &c, Expr from, Expr to) const
{
    SymMatrix out(m_rows, m_cols);
    for (keel::usize i = 0; i < m_data.size(); ++i)
        out.m_data[i] = simplify_rational_expr(c, c.subs(m_data[i], from, to));
    return out;
}

Result<Expr> SymMatrix::trace(Ctx &c) const
{
    if (!is_square())
        return Error{ErrorCode::InvalidArgument};
    if (m_rows == 0)
        return c.zero();
    keel::Array<Expr> diagTerms;
    diagTerms.reserve(m_rows);
    for (keel::usize i = 0; i < m_rows; ++i)
        diagTerms.push_back(at(i, i));
    return simplify_rational_expr(c, c.add(diagTerms));
}

keel::String SymMatrix::to_string(const Ctx &c, Allocator* alloc) const
{
    keel::String out = keel::String::from("[", alloc);
    for (keel::usize r = 0; r < m_rows; ++r) {
        if (r > 0)
            out.append("; ");
        for (keel::usize col = 0; col < m_cols; ++col) {
            if (col > 0)
                out.append(", ");
            out.append(c.to_string(at(r, col)));
        }
    }
    out.push_back(']');
    return out;
}

// ============================================================================
// Multivariable Calculus: jacobian, gradient, hessian
// ============================================================================

SymMatrix jacobian(Ctx &c, keel::ArrayRef<Expr> funcs,
                   keel::ArrayRef<Expr> vars)
{
    SymMatrix J(funcs.size(), vars.size());
    for (keel::usize i = 0; i < funcs.size(); ++i) {
        for (keel::usize j = 0; j < vars.size(); ++j) {
            J.at(i, j) = simplify_rational_expr(c, c.diff(funcs[i], vars[j]));
        }
    }
    return J;
}

SymMatrix gradient(Ctx &c, Expr f, keel::ArrayRef<Expr> vars)
{
    SymMatrix g(vars.size(), 1);
    for (keel::usize i = 0; i < vars.size(); ++i)
        g.at(i, 0) = simplify_rational_expr(c, c.diff(f, vars[i]));
    return g;
}

SymMatrix hessian(Ctx &c, Expr f, keel::ArrayRef<Expr> vars)
{
    const keel::usize n = vars.size();
    SymMatrix H(n, n);
    keel::Array<Expr> df(n);
    for (keel::usize i = 0; i < n; ++i)
        df[i] = c.diff(f, vars[i]);

    for (keel::usize i = 0; i < n; ++i) {
        for (keel::usize j = i; j < n; ++j) {
            const Expr d2 = simplify_rational_expr(c, c.diff(df[i], vars[j]));
            H.at(i, j) = d2;
            H.at(j, i) = d2;
        }
    }
    return H;
}

Expr divergence(Ctx &c, keel::ArrayRef<Expr> F,
                keel::ArrayRef<Expr> vars)
{
    if (F.empty() || F.size() != vars.size())
        return Expr{};
    keel::Array<Expr> terms;
    terms.reserve(F.size());
    for (keel::usize i = 0; i < F.size(); ++i) {
        if (F[i].is_null() || vars[i].is_null() ||
            c.kind(vars[i]) != NodeKind::Symbol) {
            return Expr{};
        }
        const Expr dFi = c.diff(F[i], vars[i]);
        if (dFi.is_null())
            return Expr{};
        terms.push_back(dFi);
    }
    return c.simplify(simplify_rational_expr(c, c.add(terms)));
}

SymMatrix curl(Ctx &c, keel::ArrayRef<Expr> F,
               keel::ArrayRef<Expr> vars)
{
    if (F.size() != 3 || vars.size() != 3)
        return SymMatrix{};
    for (keel::usize i = 0; i < 3; ++i) {
        if (F[i].is_null() || vars[i].is_null() ||
            c.kind(vars[i]) != NodeKind::Symbol) {
            return SymMatrix{};
        }
    }
    const Expr dF2y = c.diff(F[2], vars[1]);
    const Expr dF1z = c.diff(F[1], vars[2]);
    const Expr dF0z = c.diff(F[0], vars[2]);
    const Expr dF2x = c.diff(F[2], vars[0]);
    const Expr dF1x = c.diff(F[1], vars[0]);
    const Expr dF0y = c.diff(F[0], vars[1]);
    if (dF2y.is_null() || dF1z.is_null() || dF0z.is_null() || dF2x.is_null() ||
        dF1x.is_null() || dF0y.is_null()) {
        return SymMatrix{};
    }
    SymMatrix out(3, 1);
    out.at(0, 0) =
        c.simplify(simplify_rational_expr(c, c.add({dF2y, c.neg(dF1z)})));
    out.at(1, 0) =
        c.simplify(simplify_rational_expr(c, c.add({dF0z, c.neg(dF2x)})));
    out.at(2, 0) =
        c.simplify(simplify_rational_expr(c, c.add({dF1x, c.neg(dF0y)})));
    return out;
}

Expr laplacian(Ctx &c, Expr f, keel::ArrayRef<Expr> vars)
{
    if (f.is_null() || vars.empty())
        return Expr{};
    keel::Array<Expr> terms;
    terms.reserve(vars.size());
    for (const Expr &v : vars) {
        if (v.is_null() || c.kind(v) != NodeKind::Symbol)
            return Expr{};
        const Expr d1 = c.diff(f, v);
        if (d1.is_null())
            return Expr{};
        const Expr d2 = c.diff(d1, v);
        if (d2.is_null())
            return Expr{};
        terms.push_back(d2);
    }
    return c.simplify(simplify_rational_expr(c, c.add(terms)));
}

SymMatrix wronskian_matrix(Ctx &c, keel::ArrayRef<Expr> funcs, Expr var)
{
    if (funcs.empty() || var.is_null() || c.kind(var) != NodeKind::Symbol)
        return SymMatrix{};
    const keel::usize n = funcs.size();
    SymMatrix W(n, n);
    for (keel::usize j = 0; j < n; ++j) {
        if (funcs[j].is_null())
            return SymMatrix{};
        Expr cur = funcs[j];
        W.at(0, j) = cur;
        for (keel::usize i = 1; i < n; ++i) {
            cur = c.diff(cur, var);
            if (cur.is_null())
                return SymMatrix{};
            W.at(i, j) = c.simplify(cur);
        }
    }
    return W;
}

Expr wronskian(Ctx &c, keel::ArrayRef<Expr> funcs, Expr var,
               Budget *budget)
{
    const SymMatrix W = wronskian_matrix(c, funcs, var);
    if (W.empty())
        return Expr{};
    const Expr d = detail::expr_or_null(det(c, W, budget));
    if (d.is_null())
        return Expr{};
    return simplify(c, d, budget);
}

namespace {

bool mentionsVarLinalg(const Ctx &c, Expr e, Expr var)
{
    if (e.is_null())
        return false;
    if (e == var)
        return true;
    for (keel::usize i = 0; i < c.child_count(e); ++i) {
        if (mentionsVarLinalg(c, c.child(e, i), var))
            return true;
    }
    return false;
}

bool isZeroLinalg(Ctx &c, Expr e)
{
    if (e.is_null())
        return false;
    if (c.is_zero(e))
        return true;
    const Expr r = simplify_rational_expr(c, e);
    if (!r.is_null() && c.is_zero(r))
        return true;
    const Expr s = c.simplify(e);
    if (c.is_zero(s))
        return true;
    const Expr sr = simplify_rational_expr(c, s);
    return !sr.is_null() && c.is_zero(sr);
}

} // namespace

PotentialResult scalar_potential(Ctx &c, keel::ArrayRef<Expr> F,
                                keel::ArrayRef<Expr> vars,
                                Budget *budget)
{
    PotentialResult out;
    if (F.empty() || F.size() != vars.size()) {
        out.reason.assign("invalid vector field or variable dimensions");
        return out;
    }
    const keel::usize n = F.size();
    for (keel::usize i = 0; i < n; ++i) {
        if (F[i].is_null() || vars[i].is_null() ||
            c.kind(vars[i]) != NodeKind::Symbol) {
            out.reason.assign("invalid component or variable symbol");
            return out;
        }
    }
    if (!checkLinalgBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    // 1. Check conservative / curl-free integrability conditions:
    //    dF_i / dx_j == dF_j / dx_i for all 0 <= i < j < n.
    for (keel::usize i = 0; i < n; ++i) {
        for (keel::usize j = i + 1; j < n; ++j) {
            const Expr dFi = c.diff(F[i], vars[j]);
            const Expr dFj = c.diff(F[j], vars[i]);
            if (dFi.is_null() || dFj.is_null() ||
                !isZeroLinalg(c, c.add({dFi, c.neg(dFj)}))) {
                out.reason.assign("vector field is not conservative (dF_i/dx_j != dF_j/dx_i)");
                return out;
            }
        }
    }

    // 2. Sequential line integration along coordinate axes.
    Expr phi = c.zero();
    for (keel::usize i = 0; i < n; ++i) {
        if (!checkLinalgBudget(c, budget)) {
            out.reason.assign("budget exhausted");
            return out;
        }
        const Expr dPhi = c.diff(phi, vars[i]);
        if (dPhi.is_null()) {
            out.reason.assign("differentiation failed during potential reconstruction");
            return out;
        }
        Expr rem = simplify(c, c.add({F[i], c.neg(dPhi)}), budget);
        for (keel::usize k = 0; k < i; ++k) {
            if (mentionsVarLinalg(c, rem, vars[k])) {
                const Expr ratRem = simplify_rational_expr(c, rem);
                if (!ratRem.is_null())
                    rem = ratRem;
            }
            if (mentionsVarLinalg(c, rem, vars[k])) {
                out.reason.assign("residual depends on previously integrated variable");
                return out;
            }
        }
        if (c.is_zero(rem))
            continue;
        const RationalIntegral intRem = integrate(c, rem, vars[i], budget);
        if (!intRem.is_proved()) {
            out.reason = keel::format("unable to integrate component: {}", intRem.reason);
            return out;
        }
        phi = simplify(c, c.add({phi, intRem.antideriv}), budget);
    }

    // 3. Proof-carrying certificate: verify gradient(phi) == F componentwise.
    for (keel::usize i = 0; i < n; ++i) {
        const Expr dPhi = c.diff(phi, vars[i]);
        if (dPhi.is_null() || !isZeroLinalg(c, c.add({dPhi, c.neg(F[i])}))) {
            out.reason.assign("scalar potential failed gradient certificate");
            return out;
        }
    }

    out.status = CasStatus::Proved;
    out.phi = phi;
    return out;
}

// ============================================================================
// Faddeev-LeVerrier: charpoly, adjugate, det, inv
// ============================================================================

namespace {

// Faddeev-LeVerrier recurrence for an n x n matrix A:
//   p(lambda) = detail::expr_or_null(det(lambda * I - A)) = sum_{j=0}^n coeffs[j] * lambda^j,
//   where coeffs[n] = 1, coeffs[0] = (-1)^n * detail::expr_or_null(det(A)),
//   and adj(A) = (-1)^(n-1) * B_n satisfies A * adj(A) = detail::expr_or_null(det(A)) * I.
bool faddeevLeVerrier(Ctx &c, const SymMatrix &A, Budget *budget,
                      keel::Array<Expr> &coeffs, SymMatrix &adjOut)
{
    if (!A.is_square())
        return false;
    const keel::usize n = A.rows();
    coeffs.assign(n + 1, c.zero());
    coeffs[n] = c.one();
    if (n == 0) {
        adjOut = SymMatrix(0, 0);
        return true;
    }

    const SymMatrix I = SymMatrix::eye(c, n);
    SymMatrix B = SymMatrix::zeros(c, n, n);
    for (keel::usize k = 1; k <= n; ++k) {
        if (!checkLinalgBudget(c, budget))
            return false;
        if (k == 1) {
            B = I;
        } else {
            const SymMatrix AB = detail::mat_or_empty(A.mul(c, B));
            B = detail::mat_or_empty(AB.add(c, I.scale(c, coeffs[n - k + 1])));
        }
        const SymMatrix AB = detail::mat_or_empty(A.mul(c, B));
        const Expr tr = detail::expr_or_null(AB.trace(c));
        if (tr.is_null())
            return false;
        const Expr ck = simplify_rational_expr(
            c, c.mul({c.number(Rational(keel::i64{-1}, BigInt(k))), tr}));
        if (ck.is_null())
            return false;
        coeffs[n - k] = ck;
        if (k == n) {
            adjOut = ((n - 1) % 2 == 0) ? B : B.scale(c, c.number(keel::i64{-1}));
        }
    }
    return true;
}

} // namespace

Result<Expr> charpoly(Ctx &c, const SymMatrix &A, Expr lambda, Budget *budget)
{
    if (!A.is_square() || lambda.is_null())
        return Error{ErrorCode::InvalidArgument};
    keel::Array<Expr> coeffs;
    SymMatrix adj;
    if (!faddeevLeVerrier(c, A, budget, coeffs, adj))
        return (budget && !budget->is_ok()) ? budget->to_error() : Error{ErrorCode::InvalidArgument};

    keel::Array<Expr> terms;
    for (keel::usize j = 0; j < coeffs.size(); ++j) {
        if (c.is_zero(coeffs[j]))
            continue;
        if (j == 0) {
            terms.push_back(coeffs[j]);
        } else if (j == 1) {
            terms.push_back(c.mul({coeffs[j], lambda}));
        } else {
            terms.push_back(c.mul(
                {coeffs[j], c.pow(lambda, c.number(keel::as<keel::i64>(j)))}));
        }
    }
    return terms.empty() ? c.zero() : simplify_rational_expr(c, c.add(terms));
}

Result<SymMatrix> adjugate(Ctx &c, const SymMatrix &A, Budget *budget)
{
    if (!A.is_square()) return Error{ErrorCode::InvalidArgument};
    keel::Array<Expr> coeffs;
    SymMatrix adj;
    if (!faddeevLeVerrier(c, A, budget, coeffs, adj))
        return (budget && !budget->is_ok()) ? budget->to_error() : Error{ErrorCode::InvalidArgument};
    return adj;
}

Result<Expr> det(Ctx &c, const SymMatrix &A, Budget *budget)
{
    if (!A.is_square())
        return Error{ErrorCode::InvalidArgument};
    const keel::usize n = A.rows();
    if (n == 0)
        return c.one();
    if (n == 1)
        return simplify_rational_expr(c, A.at(0, 0));
    if (n == 2) {
        return simplify_rational_expr(
            c, c.add({c.mul({A.at(0, 0), A.at(1, 1)}),
                      c.neg(c.mul({A.at(0, 1), A.at(1, 0)}))}));
    }
    keel::Array<Expr> coeffs;
    SymMatrix adj;
    if (!faddeevLeVerrier(c, A, budget, coeffs, adj))
        return (budget && !budget->is_ok()) ? budget->to_error() : Error{ErrorCode::Cancelled};
    // coeffs[0] = (-1)^n * detail::expr_or_null(det(A))
    return (n % 2 == 0)
               ? coeffs[0]
               : simplify_rational_expr(c, c.neg(coeffs[0]));
}

Result<SymMatrix> inv(Ctx &c, const SymMatrix &A, Budget *budget)
{
    if (!A.is_square() || A.empty())
        return Error{ErrorCode::InvalidArgument};
    const keel::usize n = A.rows();
    keel::Array<Expr> coeffs;
    SymMatrix adj;
    if (!faddeevLeVerrier(c, A, budget, coeffs, adj))
        return (budget && !budget->is_ok()) ? budget->to_error() : Error{ErrorCode::Cancelled};

    const Expr detA =
        (n % 2 == 0) ? coeffs[0] : simplify_rational_expr(c, c.neg(coeffs[0]));
    if (detA.is_null() || isZeroSymbolic(c, detA))
        return Error{ErrorCode::Singular};

    const Expr invDet = c.pow(detA, c.number(keel::i64{-1}));
    return adj.scale(c, invDet);
}

// ============================================================================
// Exact Symbolic Linear System Solver: detail::mat_or_empty(linsolve(A, B))
// ============================================================================

Result<SymMatrix> linsolve(Ctx &c, const SymMatrix &A, const SymMatrix &B,
                   Budget *budget)
{
    SymMatrix res_mat = [&]() -> SymMatrix {
    if (A.empty() || B.empty() || A.rows() != B.rows())
        return SymMatrix();
    const keel::usize m = A.rows();
    const keel::usize n = A.cols();
    const keel::usize rhsCols = B.cols();
    if (m < n)
        return SymMatrix(); // underdetermined

    // Fast division-free path for square systems (m == n):
    // Compute adj(A) and detail::expr_or_null(det(A)) via Faddeev-LeVerrier, multiply Y = adj(A) * B
    // in the polynomial ring first, and divide by detail::expr_or_null(det(A)) once at the end.
    if (m == n) {
        keel::Array<Expr> coeffs;
        SymMatrix adj;
        if (faddeevLeVerrier(c, A, budget, coeffs, adj)) {
            const Expr detA =
                (n % 2 == 0) ? coeffs[0]
                             : simplify_rational_expr(c, c.neg(coeffs[0]));
            if (detA.is_null() || isZeroSymbolic(c, detA))
                return SymMatrix(); // singular matrix
            const SymMatrix Y = detail::mat_or_empty(adj.mul(c, B));
            const Expr invDet = c.pow(detA, c.number(keel::i64{-1}));
            return Y.scale(c, invDet);
        }
        if (budget && !budget->is_ok())
            return SymMatrix();
    }

    // Copy A and B into working matrices with rational-normalized entries.
    SymMatrix M = A.expand(c);
    SymMatrix R = B.expand(c);

    // Forward Gaussian elimination with partial pivot selection (preferring
    // constant / low-cost non-zero pivots to keep intermediate expressions small).
    for (keel::usize col = 0; col < n; ++col) {
        if (!checkLinalgBudget(c, budget))
            return SymMatrix();

        keel::usize pivotRow = m;
        keel::usize bestCost = keel::as<keel::usize>(-1);
        for (keel::usize r = col; r < m; ++r) {
            const Expr cand = M.at(r, col);
            if (!isZeroSymbolic(c, cand)) {
                const keel::usize cost = c.expr_cost(cand);
                if (cost < bestCost) {
                    bestCost = cost;
                    pivotRow = r;
                }
            }
        }
        if (pivotRow == m)
            return SymMatrix(); // rank < n (singular / underdetermined)

        if (pivotRow != col) {
            for (keel::usize j = col; j < n; ++j)
                keel::swap(M.at(col, j), M.at(pivotRow, j));
            for (keel::usize j = 0; j < rhsCols; ++j)
                keel::swap(R.at(col, j), R.at(pivotRow, j));
        }

        const Expr pivot = M.at(col, col);
        const Expr invPivot = c.pow(pivot, c.number(keel::i64{-1}));

        for (keel::usize r = col + 1; r < m; ++r) {
            if (!checkLinalgBudget(c, budget))
                return SymMatrix();
            const Expr entry = M.at(r, col);
            if (isZeroSymbolic(c, entry)) {
                M.at(r, col) = c.zero();
                continue;
            }
            const Expr factor =
                simplify_rational_expr(c, c.mul({entry, invPivot}));
            M.at(r, col) = c.zero();
            for (keel::usize j = col + 1; j < n; ++j) {
                M.at(r, j) = simplify_rational_expr(
                    c, c.add({M.at(r, j), c.neg(c.mul({factor, M.at(col, j)}))}));
            }
            for (keel::usize j = 0; j < rhsCols; ++j) {
                R.at(r, j) = simplify_rational_expr(
                    c, c.add({R.at(r, j), c.neg(c.mul({factor, R.at(col, j)}))}));
            }
        }
    }

    // For overdetermined systems (m > n), verify consistency of residual rows.
    for (keel::usize r = n; r < m; ++r) {
        for (keel::usize j = 0; j < rhsCols; ++j) {
            if (!isZeroSymbolic(c, R.at(r, j)))
                return SymMatrix(); // inconsistent system
        }
    }

    // Back-substitution for the n x rhsCols solution X.
    SymMatrix X(n, rhsCols, c.zero());
    for (keel::usize idx = n; idx > 0; --idx) {
        if (!checkLinalgBudget(c, budget))
            return SymMatrix();
        const keel::usize i = idx - 1;
        const Expr invDiag = c.pow(M.at(i, i), c.number(keel::i64{-1}));
        for (keel::usize j = 0; j < rhsCols; ++j) {
            keel::Array<Expr> sumTerms;
            sumTerms.push_back(R.at(i, j));
            for (keel::usize k = i + 1; k < n; ++k) {
                if (!c.is_zero(M.at(i, k)) && !c.is_zero(X.at(k, j))) {
                    sumTerms.push_back(c.neg(c.mul({M.at(i, k), X.at(k, j)})));
                }
            }
            const Expr rhsVal = simplify_rational_expr(c, c.add(sumTerms));
            X.at(i, j) = simplify_rational_expr(c, c.mul({rhsVal, invDiag}));
        }
    }

    return X;
    }();
    if (res_mat.empty()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        if (A.empty() || B.empty() || A.rows() != B.rows()) return Error{ErrorCode::InvalidArgument};
        return Error{ErrorCode::Singular};
    }
    return res_mat;
}

namespace {

bool isZeroLinalg(Ctx &c, Expr e, Budget *budget)
{
    if (e.is_null())
        return false;
    if (c.is_zero(e))
        return true;
    const Expr expd = c.expand(e);
    if (!expd.is_null() && c.is_zero(expd))
        return true;
    const Expr r = simplify_rational_expr(c, expd.is_null() ? e : expd);
    if (!r.is_null() && c.is_zero(r))
        return true;
    const Expr s = simplify(c, r.is_null() ? e : r, budget);
    if (!s.is_null() && c.is_zero(s))
        return true;
    const Expr sr = simplify_rational_expr(c, s);
    return !sr.is_null() && c.is_zero(sr);
}

Expr normLinalg(Ctx &c, Expr e, Budget *budget)
{
    if (e.is_null())
        return c.zero();
    if (c.is_zero(e) || c.kind(e) == NodeKind::Number)
        return e;
    const Expr expd = c.expand(e);
    if (!expd.is_null() && c.is_zero(expd))
        return c.zero();
    Expr r = simplify_rational_expr(c, expd.is_null() ? e : expd);
    if (r.is_null())
        r = expd.is_null() ? e : expd;
    if (c.is_zero(r) || c.kind(r) == NodeKind::Number)
        return r;
    const Expr s = simplify(c, r, budget);
    if (!s.is_null()) {
        if (c.is_zero(s))
            return c.zero();
        const Expr sr = simplify_rational_expr(c, s);
        if (!sr.is_null() && c.is_zero(sr))
            return c.zero();
        return s;
    }
    return r;
}

// Compute Reduced Row Echelon Form (RREF) of an m x cols matrix M, pivoting on
// the first `pivotColLimit` columns. Populates `pivotCols` with the column index
// of each pivot row.
bool computeRREF(Ctx &c, SymMatrix &M, keel::usize pivotColLimit,
                 keel::Array<keel::usize> &pivotCols, Budget *budget)
{
    const keel::usize m = M.rows();
    const keel::usize cols = M.cols();
    pivotCols.clear();

    for (keel::usize r = 0; r < m; ++r)
        for (keel::usize j = 0; j < cols; ++j)
            M.at(r, j) = normLinalg(c, M.at(r, j), budget);

    keel::usize curRow = 0;
    for (keel::usize col = 0; col < pivotColLimit && curRow < m; ++col) {
        if (!checkLinalgBudget(c, budget))
            return false;

        keel::usize pivotRow = m;
        keel::usize bestCost = keel::as<keel::usize>(-1);
        for (keel::usize r = curRow; r < m; ++r) {
            const Expr cand = M.at(r, col);
            if (!isZeroLinalg(c, cand, budget)) {
                const keel::usize cost = c.expr_cost(cand);
                if (cost < bestCost) {
                    bestCost = cost;
                    pivotRow = r;
                }
            } else {
                M.at(r, col) = c.zero();
            }
        }
        if (pivotRow == m)
            continue;

        if (pivotRow != curRow) {
            for (keel::usize j = 0; j < cols; ++j)
                keel::swap(M.at(curRow, j), M.at(pivotRow, j));
        }

        const Expr pivot = M.at(curRow, col);
        const Expr invPivot = c.pow(pivot, c.number(keel::i64{-1}));

        // Eliminate column `col` in all other rows r != curRow using
        // cross-multiplied numerator (pivot * M(r, j) - M(r, col) * M(curRow, j))
        // first so conjugate radical products cancel to 0 before dividing by pivot.
        for (keel::usize r = 0; r < m; ++r) {
            if (r == curRow)
                continue;
            if (!checkLinalgBudget(c, budget))
                return false;
            const Expr entry = M.at(r, col);
            if (isZeroLinalg(c, entry, budget)) {
                M.at(r, col) = c.zero();
                continue;
            }
            M.at(r, col) = c.zero();
            for (keel::usize j = col + 1; j < cols; ++j) {
                const Expr crossNum = c.expand(
                    c.add({c.mul({pivot, M.at(r, j)}),
                           c.neg(c.mul({entry, M.at(curRow, j)}))}));
                if (isZeroLinalg(c, crossNum, budget)) {
                    M.at(r, j) = c.zero();
                } else {
                    M.at(r, j) =
                        normLinalg(c, c.mul({crossNum, invPivot}), budget);
                }
            }
        }

        // Normalize the pivot row so M(curRow, col) == 1.
        M.at(curRow, col) = c.one();
        for (keel::usize j = col + 1; j < cols; ++j) {
            if (!c.is_zero(M.at(curRow, j))) {
                M.at(curRow, j) =
                    normLinalg(c, c.mul({M.at(curRow, j), invPivot}), budget);
            }
        }

        pivotCols.push_back(col);
        ++curRow;
    }
    return true;
}

// Find one particular solution x to a (possibly rank-deficient) linear system
// A * x = b using RREF on the augmented matrix [A | b], setting free variables to 0.
SymMatrix linsolveParticular(Ctx &c, const SymMatrix &A, const SymMatrix &b,
                             Budget *budget)
{
    if (A.empty() || b.empty() || A.rows() != b.rows() || b.cols() != 1)
        return SymMatrix();
    const keel::usize m = A.rows();
    const keel::usize n = A.cols();

    SymMatrix aug(m, n + 1, c.zero());
    for (keel::usize r = 0; r < m; ++r) {
        for (keel::usize j = 0; j < n; ++j)
            aug.at(r, j) = A.at(r, j);
        aug.at(r, n) = b.at(r, 0);
    }

    keel::Array<keel::usize> pivotCols;
    if (!computeRREF(c, aug, n, pivotCols, budget))
        return SymMatrix();

    // Check consistency on non-pivot rows
    for (keel::usize r = pivotCols.size(); r < m; ++r) {
        if (!isZeroLinalg(c, aug.at(r, n), budget))
            return SymMatrix();
    }

    SymMatrix x = SymMatrix::zeros(c, n, 1);
    for (keel::usize k = 0; k < pivotCols.size(); ++k)
        x.at(pivotCols[k], 0) = aug.at(k, n);
    return x;
}

bool isTriangularMatrix(Ctx &c, const SymMatrix &A, Budget *budget)
{
    const keel::usize n = A.rows();
    bool upper = true;
    bool lower = true;
    for (keel::usize r = 0; r < n; ++r) {
        for (keel::usize col = 0; col < n; ++col) {
            if (r > col && !isZeroLinalg(c, A.at(r, col), budget))
                upper = false;
            if (r < col && !isZeroLinalg(c, A.at(r, col), budget))
                lower = false;
        }
    }
    return upper || lower;
}

bool verifyMatrixExp(Ctx &c, const SymMatrix &A, const SymMatrix &Phi, Expr t,
                     Budget *budget)
{
    const keel::usize n = A.rows();
    if (Phi.rows() != n || Phi.cols() != n)
        return false;
    const SymMatrix dPhi = Phi.diff(c, t);
    const SymMatrix APhi = detail::mat_or_empty(A.mul(c, Phi));
    const SymMatrix Phi0 = Phi.subs(c, t, c.zero());
    for (keel::usize r = 0; r < n; ++r) {
        for (keel::usize col = 0; col < n; ++col) {
            if (!checkLinalgBudget(c, budget))
                return false;
            const Expr diffEntry =
                c.add({dPhi.at(r, col), c.neg(APhi.at(r, col))});
            if (!isZeroLinalg(c, diffEntry, budget))
                return false;
            const Expr want0 = (r == col) ? c.one() : c.zero();
            if (!isZeroLinalg(c, c.add({Phi0.at(r, col), c.neg(want0)}),
                              budget)) {
                return false;
            }
        }
    }
    return true;
}

} // namespace

keel::Array<SymMatrix> nullspace(Ctx &c, const SymMatrix &A, Budget *budget)
{
    if (A.empty())
        return {};
    const keel::usize n = A.cols();
    SymMatrix M = A;
    keel::Array<keel::usize> pivotCols;
    if (!computeRREF(c, M, n, pivotCols, budget))
        return {};

    keel::Array<bool> isPivot(n, false);
    for (keel::usize pc : pivotCols)
        isPivot[pc] = true;

    keel::Array<SymMatrix> basis;
    for (keel::usize freeCol = 0; freeCol < n; ++freeCol) {
        if (isPivot[freeCol])
            continue;
        SymMatrix v = SymMatrix::zeros(c, n, 1);
        v.at(freeCol, 0) = c.one();
        for (keel::usize k = 0; k < pivotCols.size(); ++k) {
            const Expr coef = M.at(k, freeCol);
            if (!c.is_zero(coef))
                v.at(pivotCols[k], 0) = normLinalg(c, c.neg(coef), budget);
        }
        basis.push_back(keel::move(v));
    }
    return basis;
}

keel::Array<EigenPair> eigenvectors(Ctx &c, const SymMatrix &A, Budget *budget)
{
    if (!A.is_square() || A.empty())
        return {};
    const keel::usize n = A.rows();
    if (!checkLinalgBudget(c, budget))
        return {};

    keel::Array<keel::Pair<Expr, keel::usize>> distinctLams;
    auto addEigenvalue = [&](Expr lam, keel::usize mult) {
        lam = normLinalg(c, lam, budget);
        for (auto &kv : distinctLams) {
            if (isZeroLinalg(c, c.add({kv.first, c.neg(lam)}), budget)) {
                kv.second += mult;
                return;
            }
        }
        distinctLams.push_back({lam, mult});
    };

    if (n == 1) {
        addEigenvalue(A.at(0, 0), 1);
    } else if (isTriangularMatrix(c, A, budget)) {
        for (keel::usize i = 0; i < n; ++i)
            addEigenvalue(A.at(i, i), 1);
    } else {
        const Expr lamSym = c.symbol("_numkit_eigen_lambda");
        const Expr cp = detail::expr_or_null(charpoly(c, A, lamSym, budget));
        if (cp.is_null())
            return {};

        UPoly up, upDen;
        if (detail::to_rational_into(c, cp, lamSym, up, upDen) && !up.is_zero() &&
            upDen.is_const()) {
            const keel::Array<UPoly> factors = factor_over_q(up, budget);
            if (budget && !budget->is_ok())
                return {};
            keel::Array<keel::Pair<UPoly, keel::usize>> grouped;
            for (UPoly f : factors) {
                f.make_monic();
                bool found = false;
                for (auto &kv : grouped) {
                    if (kv.first == f) {
                        ++kv.second;
                        found = true;
                        break;
                    }
                }
                if (!found)
                    grouped.push_back({f, 1});
            }

            const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
            for (const auto &fe : grouped) {
                const UPoly &P = fe.first;
                const keel::usize mult = fe.second;
                if (P.deg() == 1) {
                    addEigenvalue(c.number(-P.coeff(0)), mult);
                } else if (P.deg() == 2) {
                    const Rational b = P.coeff(1);
                    const Rational c0 = P.coeff(0);
                    const Rational disc = b * b - Rational(keel::i64{4}) * c0;
                    if (disc.signum() > 0) {
                        const Expr sqrtDisc =
                            simplify(c, c.pow(c.number(disc), half), budget);
                        const Expr negHalfB =
                            c.number(-b / Rational(keel::i64{2}));
                        const Expr halfSqrt = c.mul({half, sqrtDisc});
                        addEigenvalue(c.add({negHalfB, c.neg(halfSqrt)}), mult);
                        addEigenvalue(c.add({negHalfB, halfSqrt}), mult);
                    }
                } else if (P.deg() >= 3) {
                    const Expr fExpr = upolyToExpr(c, P, lamSym);
                    const keel::Array<Expr> roots =
                        solve_symbolic(c, fExpr, lamSym, budget);
                    for (const Expr &r : roots)
                        addEigenvalue(r, mult);
                }
            }
        } else {
            const keel::Array<Expr> roots =
                solve_symbolic(c, cp, lamSym, budget);
            for (const Expr &r : roots) {
                // Determine algebraic multiplicity by derivative vanishing order
                keel::usize mult = 0;
                Expr deriv = cp;
                for (keel::usize k = 0; k < n; ++k) {
                    const Expr val = c.subs(deriv, lamSym, r);
                    if (isZeroLinalg(c, val, budget)) {
                        ++mult;
                        deriv = c.diff(deriv, lamSym);
                    } else {
                        break;
                    }
                }
                addEigenvalue(r, mult == 0 ? 1 : mult);
            }
        }
    }

    // Sort eigenvalues deterministically (by numeric value when evaluable, else by string)
    keel::sort(distinctLams.begin(), distinctLams.end(),
              [&](const keel::Pair<Expr, keel::usize> &a,
                  const keel::Pair<Expr, keel::usize> &b) {
                  keel::f64 va = 0.0, vb = 0.0;
                  const bool okA = detail::eval_f64_into(c, a.first, {}, va);
                  const bool okB = detail::eval_f64_into(c, b.first, {}, vb);
                  if (okA && okB && va != vb)
                      return va < vb;
                  return c.to_string(a.first) < c.to_string(b.first);
              });

    const SymMatrix I = SymMatrix::eye(c, n);
    keel::Array<EigenPair> out;
    out.reserve(distinctLams.size());
    for (const auto &lm : distinctLams) {
        if (!checkLinalgBudget(c, budget))
            return {};
        const SymMatrix shifted = detail::mat_or_empty(A.sub(c, I.scale(c, lm.first)));
        EigenPair ep;
        ep.lambda = lm.first;
        ep.multiplicity = lm.second;
        ep.vectors = nullspace(c, shifted, budget);
        out.push_back(keel::move(ep));
    }
    return out;
}

keel::Array<Expr> eigenvalues(Ctx &c, const SymMatrix &A, Budget *budget)
{
    const keel::Array<EigenPair> pairs = eigenvectors(c, A, budget);
    keel::Array<Expr> out;
    for (const auto &ep : pairs) {
        for (keel::usize k = 0; k < ep.multiplicity; ++k)
            out.push_back(ep.lambda);
    }
    return out;
}

Result<SymMatrix> matrix_exp(Ctx &c, const SymMatrix &A, Expr t, Budget *budget)
{
    SymMatrix res_mat = [&]() -> SymMatrix {
    if (!A.is_square() || A.empty() || t.is_null() ||
        c.kind(t) != NodeKind::Symbol) {
        return SymMatrix();
    }
    const keel::usize n = A.rows();
    if (!checkLinalgBudget(c, budget))
        return SymMatrix();

    if (n == 1) {
        SymMatrix out(1, 1);
        out.at(0, 0) = simplify(c, c.func("exp", c.mul({A.at(0, 0), t})), budget);
        if (verifyMatrixExp(c, A, out, t, budget))
            return out;
        return SymMatrix();
    }

    // Path 1: Laplace resolvent inversion Phi(t) = L^{-1}{(s*I - A)^(-1)}(t).
    // Handles all constant matrices over Q (distinct real, repeated/defective
    // Jordan blocks, complex-conjugate pairs alpha +- i*w -> exp*cos/sin, and
    // quadratic real radicals).
    {
        const Expr s = c.symbol("_numkit_mat_exp_s");
        const SymMatrix sI = SymMatrix::eye(c, n).scale(c, s);
        const SymMatrix resolvent =
            detail::mat_or_empty(inv(c, detail::mat_or_empty(sI.sub(c, A)), budget));
        if (!resolvent.empty()) {
            SymMatrix Phi(n, n, c.zero());
            bool allOk = true;
            for (keel::usize r = 0; r < n && allOk; ++r) {
                for (keel::usize col = 0; col < n && allOk; ++col) {
                    const LaplaceResult lr =
                        ilaplace(c, resolvent.at(r, col), s, t, budget);
                    if (!lr.is_proved()) {
                        allOk = false;
                        break;
                    }
                    Phi.at(r, col) = lr.expr;
                }
            }
            if (allOk && verifyMatrixExp(c, A, Phi, t, budget))
                return Phi;
        }
    }

    // Path 2: Direct Putzer / Cayley-Hamilton closed form for 2x2 symbolic matrices.
    if (n == 2) {
        const SymMatrix I = SymMatrix::eye(c, 2);
        const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
        const Expr alpha =
            normLinalg(c, c.mul({half, detail::expr_or_null(A.trace(c))}), budget);
        const Expr detA = detail::expr_or_null(det(c, A, budget));
        const Expr delta = normLinalg(
            c, c.add({c.pow(alpha, c.number(keel::i64{2})), c.neg(detA)}),
            budget);
        const SymMatrix B = detail::mat_or_empty(A.sub(c, I.scale(c, alpha)));
        const Expr expAlphaT = c.func("exp", c.mul({alpha, t}));

        if (isZeroLinalg(c, delta, budget)) {
            // Defective/repeated eigenvalue lambda = alpha:
            // exp(A*t) = exp(alpha*t) * (I + t*(A - alpha*I))
            SymMatrix Phi = detail::mat_or_empty(I.add(c, B.scale(c, t))).scale(c, expAlphaT);
            for (keel::usize i = 0; i < 4; ++i)
                Phi.at(i / 2, i % 2) =
                    simplify(c, Phi.at(i / 2, i % 2), budget);
            if (verifyMatrixExp(c, A, Phi, t, budget))
                return Phi;
        } else if (c.is_assumed_negative(delta)) {
            const Expr w =
                simplify(c, c.pow(c.neg(delta), half), budget);
            const Expr wt = c.mul({w, t});
            const SymMatrix term1 = I.scale(c, c.func("cos", wt));
            const SymMatrix term2 =
                B.scale(c, c.div(c.func("sin", wt), w));
            SymMatrix Phi = detail::mat_or_empty(term1.add(c, term2)).scale(c, expAlphaT);
            for (keel::usize i = 0; i < 4; ++i)
                Phi.at(i / 2, i % 2) =
                    simplify(c, Phi.at(i / 2, i % 2), budget);
            if (verifyMatrixExp(c, A, Phi, t, budget))
                return Phi;
        } else {
            const Expr mu = simplify(c, c.pow(delta, half), budget);
            const Expr lam1 = normLinalg(c, c.add({alpha, c.neg(mu)}), budget);
            const Expr lam2 = normLinalg(c, c.add({alpha, mu}), budget);
            const Expr e1 = c.func("exp", c.mul({lam1, t}));
            const Expr e2 = c.func("exp", c.mul({lam2, t}));
            const Expr inv2Mu =
                c.pow(c.mul({c.number(keel::i64{2}), mu}),
                      c.number(keel::i64{-1}));
            const Expr c0 =
                c.mul({c.add({e1, e2}), half});
            const Expr c1 =
                c.mul({c.add({e2, c.neg(e1)}), inv2Mu});
            SymMatrix Phi = detail::mat_or_empty(I.scale(c, c0).add(c, B.scale(c, c1)));
            for (keel::usize i = 0; i < 4; ++i)
                Phi.at(i / 2, i % 2) =
                    simplify(c, Phi.at(i / 2, i % 2), budget);
            if (verifyMatrixExp(c, A, Phi, t, budget))
                return Phi;
        }
    }

    // Path 3: Spectral / Jordan chain fundamental matrix Y(t) * Y(0)^(-1)
    // for n x n symbolic matrices (e.g. diagonal, triangular, or symmetric).
    {
        const keel::Array<EigenPair> pairs = eigenvectors(c, A, budget);
        const SymMatrix I = SymMatrix::eye(c, n);
        keel::Array<SymMatrix> cols;
        for (const auto &ep : pairs) {
            const Expr expLamT = c.func("exp", c.mul({ep.lambda, t}));
            const SymMatrix N = detail::mat_or_empty(A.sub(c, I.scale(c, ep.lambda)));
            for (const SymMatrix &v0 : ep.vectors) {
                cols.push_back(v0.scale(c, expLamT));
                // If geometric multiplicity < algebraic multiplicity, build
                // generalized Jordan chain (A - lam*I) w_k = w_{k-1}.
                SymMatrix prev = v0;
                keel::Array<SymMatrix> chain = {v0};
                while (cols.size() < n && chain.size() < ep.multiplicity) {
                    const SymMatrix w = linsolveParticular(c, N, prev, budget);
                    if (w.empty())
                        break;
                    chain.push_back(w);
                    prev = w;
                    // Column is exp(lam*t) * sum_{j=0}^{k} t^(k-j)/(k-j)! * chain[j]
                    const keel::usize k = chain.size() - 1;
                    SymMatrix colSum = SymMatrix::zeros(c, n, 1);
                    keel::i64 fact = 1;
                    for (keel::usize d = 0; d <= k; ++d) {
                        if (d > 1)
                            fact *= keel::as<keel::i64>(d);
                        const Expr tFactor =
                            (d == 0)
                                ? c.one()
                                : c.mul({c.number(Rational(keel::i64{1},
                                                           BigInt(fact))),
                                         c.pow(t, c.number(
                                                      keel::as<keel::i64>(
                                                          d)))});
                        colSum = detail::mat_or_empty(colSum.add(
                            c, chain[k - d].scale(c, tFactor)));
                    }
                    cols.push_back(colSum.scale(c, expLamT));
                }
            }
        }
        if (cols.size() == n) {
            SymMatrix Y(n, n, c.zero());
            for (keel::usize r = 0; r < n; ++r)
                for (keel::usize col = 0; col < n; ++col)
                    Y.at(r, col) = cols[col].at(r, 0);
            const SymMatrix Y0 = Y.subs(c, t, c.zero());
            const SymMatrix Y0Inv = detail::mat_or_empty(inv(c, Y0, budget));
            if (!Y0Inv.empty()) {
                SymMatrix Phi = detail::mat_or_empty(Y.mul(c, Y0Inv));
                for (keel::usize r = 0; r < n; ++r)
                    for (keel::usize col = 0; col < n; ++col)
                        Phi.at(r, col) = simplify(c, Phi.at(r, col), budget);
                if (verifyMatrixExp(c, A, Phi, t, budget))
                    return Phi;
            }
        }
    }

    return SymMatrix();
    }();
    if (res_mat.empty()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        return Error{ErrorCode::InvalidArgument};
    }
    return res_mat;
}

Result<RrefResult> rref(Ctx &c, const SymMatrix &A, Budget *budget)
{
    if (A.empty()) {
        return Error{ErrorCode::InvalidArgument};
    }
    RrefResult out{};
    out.matrix = A;
    if (!computeRREF(c, out.matrix, A.cols(), out.pivot_cols, budget)) {
        return (budget && !budget->is_ok()) ? budget->to_error() : Error{ErrorCode::Cancelled};
    }
    return out;
}

keel::usize rank(Ctx &c, const SymMatrix &A, Budget *budget)
{
    if (A.empty())
        return 0;
    SymMatrix M = A;
    keel::Array<keel::usize> pivotCols;
    if (!computeRREF(c, M, A.cols(), pivotCols, budget))
        return 0;
    return pivotCols.size();
}

LuDecomposition lu(Ctx &c, const SymMatrix &A, Budget *budget)
{
    LuDecomposition out;
    if (A.empty()) {
        out.reason.assign("empty matrix in lu");
        return out;
    }
    const keel::usize m = A.rows();
    const keel::usize n = A.cols();
    if (!checkLinalgBudget(c, budget)) {
        out.reason.assign("budget exhausted in lu");
        return out;
    }

    SymMatrix U = A;
    for (keel::usize r = 0; r < m; ++r)
        for (keel::usize j = 0; j < n; ++j)
            U.at(r, j) = normLinalg(c, U.at(r, j), budget);

    SymMatrix L = SymMatrix::zeros(c, m, m);
    keel::Array<keel::usize> perm(m);
    for (keel::usize i = 0; i < m; ++i)
        perm[i] = i;
    keel::i32 sign = 1;

    const keel::usize steps = keel::min(m, n);
    for (keel::usize k = 0; k < steps; ++k) {
        if (!checkLinalgBudget(c, budget)) {
            out.reason.assign("budget exhausted in lu");
            return out;
        }
        keel::usize pivotRow = m;
        keel::usize bestCost = keel::as<keel::usize>(-1);
        for (keel::usize r = k; r < m; ++r) {
            const Expr cand = U.at(r, k);
            if (!isZeroLinalg(c, cand, budget)) {
                const keel::usize cost = c.expr_cost(cand);
                if (cost < bestCost) {
                    bestCost = cost;
                    pivotRow = r;
                }
            } else {
                U.at(r, k) = c.zero();
            }
        }
        if (pivotRow == m)
            continue;

        if (pivotRow != k) {
            for (keel::usize j = 0; j < n; ++j)
                keel::swap(U.at(k, j), U.at(pivotRow, j));
            for (keel::usize j = 0; j < k; ++j)
                keel::swap(L.at(k, j), L.at(pivotRow, j));
            keel::swap(perm[k], perm[pivotRow]);
            sign = -sign;
        }

        const Expr pivot = U.at(k, k);
        const Expr invPivot = c.pow(pivot, c.number(keel::i64{-1}));

        for (keel::usize r = k + 1; r < m; ++r) {
            if (!checkLinalgBudget(c, budget)) {
                out.reason.assign("budget exhausted in lu");
                return out;
            }
            const Expr entry = U.at(r, k);
            if (isZeroLinalg(c, entry, budget)) {
                U.at(r, k) = c.zero();
                L.at(r, k) = c.zero();
                continue;
            }
            L.at(r, k) = normLinalg(c, c.mul({entry, invPivot}), budget);
            U.at(r, k) = c.zero();
            for (keel::usize j = k + 1; j < n; ++j) {
                const Expr crossNum = c.expand(
                    c.add({c.mul({pivot, U.at(r, j)}),
                           c.neg(c.mul({entry, U.at(k, j)}))}));
                if (isZeroLinalg(c, crossNum, budget)) {
                    U.at(r, j) = c.zero();
                } else {
                    U.at(r, j) =
                        normLinalg(c, c.mul({crossNum, invPivot}), budget);
                }
            }
        }
    }

    for (keel::usize i = 0; i < m; ++i)
        L.at(i, i) = c.one();

    SymMatrix P = SymMatrix::zeros(c, m, m);
    for (keel::usize i = 0; i < m; ++i)
        P.at(i, perm[i]) = c.one();

    // Certificate: verify P * A == L * U, L unit lower-triangular, U upper-triangular.
    const SymMatrix PA = detail::mat_or_empty(P.mul(c, A));
    const SymMatrix LU = detail::mat_or_empty(L.mul(c, U));
    for (keel::usize r = 0; r < m; ++r) {
        for (keel::usize j = 0; j < m; ++j) {
            if (r < j && !isZeroLinalg(c, L.at(r, j), budget)) {
                out.reason.assign("L is not lower triangular");
                return out;
            }
            if (r == j &&
                !isZeroLinalg(c, c.add({L.at(r, j), c.neg(c.one())}), budget)) {
                out.reason.assign("L is not unit diagonal");
                return out;
            }
        }
        for (keel::usize j = 0; j < n; ++j) {
            if (!checkLinalgBudget(c, budget)) {
                out.reason.assign("budget exhausted during lu verification");
                return out;
            }
            if (r > j && !isZeroLinalg(c, U.at(r, j), budget)) {
                out.reason.assign("U is not upper triangular");
                return out;
            }
            const Expr diffEntry = c.add({PA.at(r, j), c.neg(LU.at(r, j))});
            if (!isZeroLinalg(c, diffEntry, budget)) {
                out.reason.assign("LU decomposition certificate P*A == L*U failed");
                return out;
            }
        }
    }

    out.l = keel::move(L);
    out.u = keel::move(U);
    out.p = keel::move(P);
    out.perm = keel::move(perm);
    out.sign = sign;
    out.status = CasStatus::Proved;
    return out;
}

namespace {

Expr dotCols(Ctx &c, const SymMatrix &u, const SymMatrix &v, Budget *budget)
{
    keel::Array<Expr> terms;
    terms.reserve(u.rows());
    for (keel::usize r = 0; r < u.rows(); ++r)
        terms.push_back(c.mul({u.at(r, 0), v.at(r, 0)}));
    return normLinalg(c, terms.empty() ? c.zero() : c.add(terms), budget);
}

} // namespace

keel::Array<SymMatrix> gram_schmidt(Ctx &c, keel::ArrayRef<SymMatrix> cols,
                                   bool normalize, Budget *budget)
{
    if (cols.empty())
        return {};
    const keel::usize m = cols[0].rows();
    if (m == 0)
        return {};
    for (const auto &v : cols) {
        if (v.rows() != m || v.cols() != 1)
            return {};
    }

    keel::Array<SymMatrix> orthoCols;
    keel::Array<Expr> normSq;
    for (const auto &a : cols) {
        if (!checkLinalgBudget(c, budget))
            return {};
        SymMatrix u = a;
        for (keel::usize i = 0; i < orthoCols.size(); ++i) {
            const Expr projNum = dotCols(c, orthoCols[i], a, budget);
            if (isZeroLinalg(c, projNum, budget))
                continue;
            const Expr coeff =
                normLinalg(c, c.div(projNum, normSq[i]), budget);
            u = detail::mat_or_empty(u.sub(c, orthoCols[i].scale(c, coeff)));
        }
        for (keel::usize r = 0; r < m; ++r)
            u.at(r, 0) = normLinalg(c, u.at(r, 0), budget);
        const Expr d = dotCols(c, u, u, budget);
        if (isZeroLinalg(c, d, budget))
            continue; // linearly dependent column
        orthoCols.push_back(keel::move(u));
        normSq.push_back(d);
    }

    if (!normalize)
        return orthoCols;

    const Expr negHalf = c.number(Rational(keel::i64{-1}, BigInt(2)));
    keel::Array<SymMatrix> out;
    out.reserve(orthoCols.size());
    for (keel::usize i = 0; i < orthoCols.size(); ++i) {
        if (c.is_assumed_negative(normSq[i]))
            return {};
        const Expr invNorm =
            simplify(c, c.pow(normSq[i], negHalf), budget);
        SymMatrix q = orthoCols[i].scale(c, invNorm);
        for (keel::usize r = 0; r < m; ++r)
            q.at(r, 0) = simplify(c, q.at(r, 0), budget);
        out.push_back(keel::move(q));
    }
    return out;
}

QrDecomposition qr(Ctx &c, const SymMatrix &A, Budget *budget)
{
    QrDecomposition out;
    if (A.empty() || A.rows() < A.cols()) {
        out.reason.assign("qr requires non-empty matrix with rows >= cols");
        return out;
    }
    const keel::usize m = A.rows();
    const keel::usize n = A.cols();

    keel::Array<SymMatrix> aCols(n, SymMatrix(m, 1, c.zero()));
    for (keel::usize j = 0; j < n; ++j)
        for (keel::usize r = 0; r < m; ++r)
            aCols[j].at(r, 0) = normLinalg(c, A.at(r, j), budget);

    // Unnormalized Gram-Schmidt basis u_0, ..., u_{n-1} and squared norms d_i = <u_i, u_i>.
    keel::Array<SymMatrix> uCols;
    keel::Array<Expr> dNorms;
    SymMatrix projMat = SymMatrix::zeros(c, n, n); // projMat(i, j) = <u_i, a_j> for i < j

    for (keel::usize j = 0; j < n; ++j) {
        if (!checkLinalgBudget(c, budget)) {
            out.reason.assign("budget exhausted in qr");
            return out;
        }
        SymMatrix u = aCols[j];
        for (keel::usize i = 0; i < j; ++i) {
            const Expr ip = dotCols(c, uCols[i], aCols[j], budget);
            projMat.at(i, j) = ip;
            if (!isZeroLinalg(c, ip, budget)) {
                const Expr coeff = normLinalg(c, c.div(ip, dNorms[i]), budget);
                u = detail::mat_or_empty(u.sub(c, uCols[i].scale(c, coeff)));
            }
        }
        for (keel::usize r = 0; r < m; ++r)
            u.at(r, 0) = normLinalg(c, u.at(r, 0), budget);
        const Expr d = dotCols(c, u, u, budget);
        if (isZeroLinalg(c, d, budget) || c.is_assumed_negative(d)) {
            out.reason.assign("columns of A are linearly dependent or have non-positive norm");
            return out;
        }
        uCols.push_back(keel::move(u));
        dNorms.push_back(d);
    }

    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
    const Expr negHalf = c.number(Rational(keel::i64{-1}, BigInt(2)));
    SymMatrix Q = SymMatrix::zeros(c, m, n);
    SymMatrix R = SymMatrix::zeros(c, n, n);

    for (keel::usize i = 0; i < n; ++i) {
        const Expr sqrtDi = simplify(c, c.pow(dNorms[i], half), budget);
        const Expr invSqrtDi = simplify(c, c.pow(dNorms[i], negHalf), budget);
        R.at(i, i) = sqrtDi;
        for (keel::usize r = 0; r < m; ++r)
            Q.at(r, i) = simplify(c, c.mul({uCols[i].at(r, 0), invSqrtDi}), budget);
        for (keel::usize j = i + 1; j < n; ++j) {
            if (!c.is_zero(projMat.at(i, j))) {
                R.at(i, j) =
                    simplify(c, c.mul({projMat.at(i, j), invSqrtDi}), budget);
            }
        }
    }

    // Certificate: verify Q * R == A and Q^T * Q == I_n.
    const SymMatrix QR = detail::mat_or_empty(Q.mul(c, R));
    for (keel::usize r = 0; r < m; ++r) {
        for (keel::usize j = 0; j < n; ++j) {
            if (!checkLinalgBudget(c, budget)) {
                out.reason.assign("budget exhausted during qr verification");
                return out;
            }
            if (!isZeroLinalg(c, c.add({QR.at(r, j), c.neg(A.at(r, j))}),
                              budget)) {
                out.reason.assign("QR decomposition certificate Q*R == A failed");
                return out;
            }
        }
    }
    const SymMatrix QtQ = detail::mat_or_empty(Q.transpose().mul(c, Q));
    for (keel::usize i = 0; i < n; ++i) {
        for (keel::usize j = 0; j < n; ++j) {
            const Expr want = (i == j) ? c.one() : c.zero();
            if (!isZeroLinalg(c, c.add({QtQ.at(i, j), c.neg(want)}), budget)) {
                out.reason.assign("QR decomposition certificate Q^T*Q == I failed");
                return out;
            }
        }
    }

    out.q = keel::move(Q);
    out.r = keel::move(R);
    out.status = CasStatus::Proved;
    return out;
}

namespace {

bool isColIndependentOf(Ctx &c, keel::ArrayRef<SymMatrix> existingCols,
                        const SymMatrix &cand, Budget *budget)
{
    const keel::usize n = cand.rows();
    bool allZero = true;
    for (keel::usize r = 0; r < n; ++r) {
        if (!isZeroLinalg(c, cand.at(r, 0), budget)) {
            allZero = false;
            break;
        }
    }
    if (allZero)
        return false;
    if (existingCols.empty())
        return true;

    const keel::usize k = existingCols.size();
    SymMatrix M(n, k + 1, c.zero());
    for (keel::usize j = 0; j < k; ++j)
        for (keel::usize r = 0; r < n; ++r)
            M.at(r, j) = existingCols[j].at(r, 0);
    for (keel::usize r = 0; r < n; ++r)
        M.at(r, k) = cand.at(r, 0);

    keel::Array<keel::usize> pivs;
    if (!computeRREF(c, M, k + 1, pivs, budget))
        return false;
    return !pivs.empty() && pivs.back() == k;
}

} // namespace

JordanDecomposition jordan_form(Ctx &c, const SymMatrix &A, Budget *budget)
{
    JordanDecomposition out;
    if (A.empty() || !A.is_square()) {
        out.reason.assign("jordanForm requires a non-empty square matrix");
        return out;
    }
    const keel::usize n = A.rows();
    if (!checkLinalgBudget(c, budget)) {
        out.reason.assign("budget exhausted in jordanForm");
        return out;
    }

    const keel::Array<EigenPair> pairs = eigenvectors(c, A, budget);
    keel::usize totalMult = 0;
    for (const auto &ep : pairs)
        totalMult += ep.multiplicity;
    if (totalMult != n) {
        out.reason.assign("eigenvalues of A do not split over the supported radical domain");
        return out;
    }

    const SymMatrix I = SymMatrix::eye(c, n);
    SymMatrix J = SymMatrix::zeros(c, n, n);
    keel::Array<SymMatrix> pCols;
    pCols.reserve(n);

    for (const auto &ep : pairs) {
        const Expr lam = ep.lambda;
        const keel::usize algMult = ep.multiplicity;
        const keel::usize geomMult = ep.vectors.size();
        if (geomMult == 0) {
            out.reason.assign("empty eigenspace for eigenvalue in jordanForm");
            return out;
        }

        // Fast path: non-defective eigenvalue (geometric == algebraic multiplicity).
        if (geomMult == algMult) {
            for (const SymMatrix &v : ep.vectors) {
                const keel::usize idx = pCols.size();
                J.at(idx, idx) = lam;
                pCols.push_back(v);
            }
            continue;
        }

        // Defective eigenvalue: build powers N^1, ..., N^r of N = A - lam * I
        // until nullity(N^r) == algMult, then extract Jordan chains from top
        // block size k = r down to k = 1.
        const SymMatrix N = detail::mat_or_empty(A.sub(c, I.scale(c, lam)));
        keel::Array<SymMatrix> nPows;
        nPows.push_back(I); // N^0
        nPows.push_back(N); // N^1
        keel::Array<keel::Array<SymMatrix>> kerBases(2);
        kerBases[1] = ep.vectors.clone();

        keel::usize maxK = 1;
        while (kerBases[maxK].size() < algMult && maxK < algMult) {
            if (!checkLinalgBudget(c, budget)) {
                out.reason.assign("budget exhausted computing nilpotent powers");
                return out;
            }
            const SymMatrix nextPow = detail::mat_or_empty(nPows.back().mul(c, N));
            nPows.push_back(nextPow);
            kerBases.push_back(nullspace(c, nextPow, budget));
            ++maxK;
        }
        if (kerBases[maxK].size() < algMult) {
            out.reason.assign("generalized eigenspace dimension smaller than algebraic multiplicity");
            return out;
        }

        keel::Array<SymMatrix> bottomVecs; // linearly independent cycle bottoms in ker(N)
        keel::usize collectedForLam = 0;

        for (keel::usize k = maxK; k >= 1 && collectedForLam < algMult; --k) {
            for (const SymMatrix &w : kerBases[k]) {
                if (collectedForLam + k > algMult)
                    break;
                // Bottom of the length-k chain generated by w is b = N^(k-1) * w in ker(N).
                const SymMatrix b =
                    (k == 1) ? w : detail::mat_or_empty(nPows[k - 1].mul(c, w));
                if (!isColIndependentOf(c, bottomVecs, b, budget))
                    continue;
                bottomVecs.push_back(b);

                // Emit the k-vector Jordan chain:
                // v_1 = N^(k-1)*w, v_2 = N^(k-2)*w, ..., v_k = w
                // satisfying (A - lam*I)*v_1 = 0 and (A - lam*I)*v_j = v_{j-1}.
                const keel::usize blockStart = pCols.size();
                for (keel::usize step = 0; step < k; ++step) {
                    const keel::usize powIdx = k - 1 - step;
                    SymMatrix vj =
                        (powIdx == 0) ? w : detail::mat_or_empty(nPows[powIdx].mul(c, w));
                    for (keel::usize r = 0; r < n; ++r)
                        vj.at(r, 0) = normLinalg(c, vj.at(r, 0), budget);
                    const keel::usize colIdx = blockStart + step;
                    J.at(colIdx, colIdx) = lam;
                    if (step + 1 < k)
                        J.at(colIdx, colIdx + 1) = c.one();
                    pCols.push_back(keel::move(vj));
                }
                collectedForLam += k;
            }
        }

        if (collectedForLam != algMult) {
            out.reason.assign("failed to construct complete Jordan chains for eigenvalue");
            return out;
        }
    }

    if (pCols.size() != n) {
        out.reason.assign("incomplete Jordan basis");
        return out;
    }

    SymMatrix P(n, n, c.zero());
    for (keel::usize j = 0; j < n; ++j)
        for (keel::usize r = 0; r < n; ++r)
            P.at(r, j) = pCols[j].at(r, 0);

    SymMatrix p_inv = detail::mat_or_empty(inv(c, P, budget));
    if (p_inv.empty()) {
        out.reason.assign("Jordan basis matrix P is singular");
        return out;
    }

    // Certificate: verify A * P == P * J and P * PInv == I_n.
    const SymMatrix AP = detail::mat_or_empty(A.mul(c, P));
    const SymMatrix PJ = detail::mat_or_empty(P.mul(c, J));
    const SymMatrix PPInv = detail::mat_or_empty(P.mul(c, p_inv));
    for (keel::usize r = 0; r < n; ++r) {
        for (keel::usize j = 0; j < n; ++j) {
            if (!checkLinalgBudget(c, budget)) {
                out.reason.assign("budget exhausted during jordanForm verification");
                return out;
            }
            if (!isZeroLinalg(c, c.add({AP.at(r, j), c.neg(PJ.at(r, j))}),
                              budget)) {
                out.reason.assign("Jordan certificate A*P == P*J failed");
                return out;
            }
            const Expr wantI = (r == j) ? c.one() : c.zero();
            if (!isZeroLinalg(c, c.add({PPInv.at(r, j), c.neg(wantI)}),
                              budget)) {
                out.reason.assign("Jordan certificate P*PInv == I failed");
                return out;
            }
        }
    }

    out.j = keel::move(J);
    out.p = keel::move(P);
    out.p_inv = keel::move(p_inv);
    out.status = CasStatus::Proved;
    return out;
}

namespace {

Expr extractRationalNumerator(Ctx &c, Expr e)
{
    const Expr norm = simplify_rational_expr(c, e);
    if (norm.is_null())
        return e;
    if (c.kind(norm) == NodeKind::Pow &&
        c.kind(c.child(norm, 1)) == NodeKind::Number &&
        c.number_value(c.child(norm, 1)).signum() < 0) {
        return c.one();
    }
    if (c.kind(norm) == NodeKind::Mul) {
        keel::Array<Expr> numFactors;
        for (keel::usize i = 0; i < c.child_count(norm); ++i) {
            const Expr ch = c.child(norm, i);
            if (c.kind(ch) == NodeKind::Pow &&
                c.kind(c.child(ch, 1)) == NodeKind::Number &&
                c.number_value(c.child(ch, 1)).signum() < 0) {
                continue;
            }
            numFactors.push_back(ch);
        }
        return numFactors.empty() ? c.one() : c.expand(c.mul(numFactors));
    }
    return c.expand(norm);
}

Expr subsSimultaneousLinalg(Ctx &c, Expr e, keel::ArrayRef<Expr> vars,
                            keel::ArrayRef<Expr> vals)
{
    if (e.is_null())
        return Expr();
    keel::Array<Expr> tmps;
    tmps.reserve(vars.size());
    Expr cur = e;
    for (keel::usize i = 0; i < vars.size(); ++i) {
        const Expr tmp = c.symbol(keel::format("$kkt_tmp_{}", i));
        tmps.push_back(tmp);
        cur = c.subs(cur, vars[i], tmp);
    }
    for (keel::usize i = 0; i < vars.size(); ++i)
        cur = c.subs(cur, tmps[i], vals[i]);
    return cur;
}

bool evalExprSign(Ctx &c, Expr e, keel::i32 &signOut)
{
    if (e.is_null())
        return false;
    const Expr s = c.simplify(e);
    Rational r;
    if (detail::eval_exact_into(c, s, {}, r)) {
        signOut = r.signum();
        return true;
    }
    keel::f64 d = 0.0;
    if (detail::eval_f64_into(c, s, {}, d)) {
        if (d > 1e-10)
            signOut = +1;
        else if (d < -1e-10)
            signOut = -1;
        else
            signOut = 0;
        return true;
    }
    return false;
}

keel::i32 leadingMinorSign(Ctx &c, const SymMatrix &M, keel::usize k, Budget *budget,
                     bool &okOut)
{
    SymMatrix subM(k, k, c.zero());
    for (keel::usize r = 0; r < k; ++r)
        for (keel::usize col = 0; col < k; ++col)
            subM.at(r, col) = M.at(r, col);
    const Expr d = detail::expr_or_null(det(c, subM, budget));
    keel::i32 s = 0;
    okOut = evalExprSign(c, d, s);
    return s;
}

} // namespace

LagrangeExtremaResult lagrange_extrema(
    Ctx &c, Expr f, keel::ArrayRef<Expr> vars,
    keel::ArrayRef<Expr> constraints, Budget *budget)
{
    LagrangeExtremaResult out;
    if (!checkLinalgBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }
    if (f.is_null()) {
        out.reason.assign("null objective function");
        return out;
    }
    if (vars.empty()) {
        out.reason.assign("empty variable list");
        return out;
    }
    const keel::usize n = vars.size();
    const keel::usize m = constraints.size();
    for (keel::usize i = 0; i < n; ++i) {
        if (vars[i].is_null() || c.kind(vars[i]) != NodeKind::Symbol) {
            out.reason.assign("decision variables must be symbols");
            return out;
        }
        for (keel::usize j = i + 1; j < n; ++j) {
            if (vars[i] == vars[j]) {
                out.reason.assign("duplicate decision variable");
                return out;
            }
        }
    }
    for (Expr g : constraints) {
        if (g.is_null()) {
            out.reason.assign("null constraint expression");
            return out;
        }
    }

    keel::Array<Expr> lamVars;
    lamVars.reserve(m);
    for (keel::usize j = 0; j < m; ++j)
        lamVars.push_back(c.symbol(keel::format("$lam_{}", j)));

    // Build KKT stationarity equations dL/dx_i = df/dx_i - sum_j lam_j * dg_j/dx_i = 0
    // and constraint equations g_j(x) = 0.
    keel::Array<Expr> kktResiduals;
    keel::Array<Expr> polyEqs;
    kktResiduals.reserve(n + m);
    polyEqs.reserve(n + m);

    for (keel::usize i = 0; i < n; ++i) {
        keel::Array<Expr> terms{c.diff(f, vars[i])};
        if (terms[0].is_null()) {
            out.reason.assign("failed to differentiate objective function");
            return out;
        }
        for (keel::usize j = 0; j < m; ++j) {
            const Expr dgj = c.diff(constraints[j], vars[i]);
            if (dgj.is_null()) {
                out.reason.assign("failed to differentiate constraint");
                return out;
            }
            terms.push_back(c.neg(c.mul({lamVars[j], dgj})));
        }
        const Expr kktEq = c.add(terms);
        kktResiduals.push_back(kktEq);
        polyEqs.push_back(extractRationalNumerator(c, kktEq));
    }
    for (keel::usize j = 0; j < m; ++j) {
        kktResiduals.push_back(constraints[j]);
        polyEqs.push_back(extractRationalNumerator(c, constraints[j]));
    }

    // Solve KKT system via solveSystem. Put multipliers first in Lex order so
    // linear multipliers are eliminated first and coordinates are triangularized.
    keel::Array<Expr> solveVars;
    solveVars.reserve(m + n);
    for (Expr lv : lamVars)
        solveVars.push_back(lv);
    for (Expr xv : vars)
        solveVars.push_back(xv);

    keel::Array<keel::Array<Expr>> rawSols =
        solve_system(c, polyEqs, solveVars, budget);
    bool lamFirst = true;
    if (rawSols.empty() && m > 0) {
        keel::Array<Expr> altVars;
        altVars.reserve(n + m);
        for (Expr xv : vars)
            altVars.push_back(xv);
        for (Expr lv : lamVars)
            altVars.push_back(lv);
        rawSols = solve_system(c, polyEqs, altVars, budget);
        lamFirst = false;
    }

    if (rawSols.empty()) {
        out.reason.assign("no stationary points found");
        return out;
    }

    // Precompute symbolic Hessian of Lagrangian L(x, lam) = f(x) - sum_j lam_j * g_j(x)
    // and constraint gradients for second-order classification.
    keel::Array<Expr> lagTerms{f};
    for (keel::usize j = 0; j < m; ++j)
        lagTerms.push_back(c.neg(c.mul({lamVars[j], constraints[j]})));
    const Expr lagrangian = c.add(lagTerms);
    const SymMatrix hessL = hessian(c, lagrangian, vars);
    const SymMatrix gradG0 =
        (m == 1) ? gradient(c, constraints[0], vars) : SymMatrix{};

    keel::Array<Expr> allSyms;
    allSyms.reserve(n + m);
    for (Expr xv : vars)
        allSyms.push_back(xv);
    for (Expr lv : lamVars)
        allSyms.push_back(lv);

    for (keel::ArrayRef<Expr> sol : rawSols) {
        if (sol.size() != n + m)
            continue;
        keel::Array<Expr> xStar(n);
        keel::Array<Expr> lamStar(m);
        if (lamFirst) {
            for (keel::usize j = 0; j < m; ++j)
                lamStar[j] = c.simplify(sol[j]);
            for (keel::usize i = 0; i < n; ++i)
                xStar[i] = c.simplify(sol[m + i]);
        } else {
            for (keel::usize i = 0; i < n; ++i)
                xStar[i] = c.simplify(sol[i]);
            for (keel::usize j = 0; j < m; ++j)
                lamStar[j] = c.simplify(sol[n + j]);
        }

        keel::Array<Expr> allVals;
        allVals.reserve(n + m);
        for (Expr xv : xStar)
            allVals.push_back(xv);
        for (Expr lv : lamStar)
            allVals.push_back(lv);

        // Certify KKT stationarity and constraint equations on the original residuals.
        bool kktOk = true;
        for (const Expr &resExpr : kktResiduals) {
            const Expr subbed =
                subsSimultaneousLinalg(c, resExpr, allSyms, allVals);
            if (subbed.is_null() || !isZeroLinalg(c, subbed, budget)) {
                kktOk = false;
                break;
            }
        }
        if (!kktOk)
            continue;

        const Expr fVal =
            c.simplify(subsSimultaneousLinalg(c, f, vars, xStar));
        if (fVal.is_null())
            continue;

        ExtremumPoint pt;
        pt.point = xStar.clone();
        pt.multipliers = lamStar.clone();
        pt.value = fVal;
        pt.kind = ExtremumPoint::Classification::Unknown;

        // Second-order classification when Hessian entries evaluate numerically
        SymMatrix HStar(n, n, c.zero());
        for (keel::usize r = 0; r < n; ++r) {
            for (keel::usize col = 0; col < n; ++col) {
                HStar.at(r, col) = c.simplify(subsSimultaneousLinalg(
                    c, hessL.at(r, col), allSyms, allVals));
            }
        }

        if (m == 0) {
            bool allMinorsOk = true;
            bool allPos = true;
            bool altNegPos = true;
            keel::i32 lastSign = 0;
            for (keel::usize k = 1; k <= n; ++k) {
                bool okM = false;
                const keel::i32 s = leadingMinorSign(c, HStar, k, budget, okM);
                if (!okM || s == 0) {
                    allMinorsOk = false;
                    break;
                }
                if (s <= 0)
                    allPos = false;
                const keel::i32 wantMaxSign = (k % 2 == 1) ? -1 : +1;
                if (s != wantMaxSign)
                    altNegPos = false;
                if (k == n)
                    lastSign = s;
            }
            if (allMinorsOk) {
                if (allPos)
                    pt.kind = ExtremumPoint::Classification::LocalMinimum;
                else if (altNegPos)
                    pt.kind = ExtremumPoint::Classification::LocalMaximum;
                else if (lastSign != 0)
                    pt.kind = ExtremumPoint::Classification::SaddlePoint;
            }
        } else if (m == 1 && n >= 2) {
            keel::Array<Expr> gGrad(n);
            for (keel::usize i = 0; i < n; ++i) {
                gGrad[i] = c.simplify(
                    subsSimultaneousLinalg(c, gradG0.at(i, 0), vars, xStar));
            }
            keel::Array<keel::usize> perm(n);
            for (keel::usize i = 0; i < n; ++i)
                perm[i] = i;
            for (keel::usize i = 0; i < n; ++i) {
                keel::i32 sG = 0;
                if (evalExprSign(c, gGrad[i], sG) && sG != 0) {
                    keel::swap(perm[0], perm[i]);
                    break;
                }
            }

            SymMatrix B(n + 1, n + 1, c.zero());
            for (keel::usize i = 0; i < n; ++i) {
                B.at(0, i + 1) = gGrad[perm[i]];
                B.at(i + 1, 0) = gGrad[perm[i]];
                for (keel::usize j = 0; j < n; ++j)
                    B.at(i + 1, j + 1) = HStar.at(perm[i], perm[j]);
            }

            bool allMinorsOk = true;
            bool allNeg = true;
            bool altSigns = true;
            keel::i32 lastSign = 0;
            for (keel::usize k = 2; k <= n; ++k) {
                bool okB = false;
                const keel::i32 s = leadingMinorSign(c, B, k + 1, budget, okB);
                if (!okB || s == 0) {
                    allMinorsOk = false;
                    break;
                }
                if (s >= 0)
                    allNeg = false;
                const keel::i32 wantMaxSign = (k % 2 == 0) ? +1 : -1;
                if (s != wantMaxSign)
                    altSigns = false;
                if (k == n)
                    lastSign = s;
            }
            if (allMinorsOk) {
                if (allNeg)
                    pt.kind = ExtremumPoint::Classification::LocalMinimum;
                else if (altSigns)
                    pt.kind = ExtremumPoint::Classification::LocalMaximum;
                else if (n >= 3 && lastSign != 0)
                    pt.kind = ExtremumPoint::Classification::SaddlePoint;
            }
        }

        // Deduplicate by coordinate vector
        bool dup = false;
        for (const ExtremumPoint &prev : out.points) {
            if (prev.point == pt.point) {
                dup = true;
                break;
            }
        }
        if (!dup)
            out.points.push_back(keel::move(pt));
    }

    if (out.points.empty()) {
        out.reason.assign("no certified KKT stationary points found");
        return out;
    }

    keel::sort(out.points.begin(), out.points.end(),
              [&c](const ExtremumPoint &a, const ExtremumPoint &b) {
                  for (keel::usize i = 0; i < a.point.size(); ++i) {
                      const keel::i32 cmp = c.compare(a.point[i], b.point[i]);
                      if (cmp != 0)
                          return cmp < 0;
                  }
                  return false;
              });

    out.status = CasStatus::Proved;
    return out;
}

Expr poisson_bracket(Ctx &c, Expr f, Expr g, keel::ArrayRef<Expr> q,
                    keel::ArrayRef<Expr> p)
{
    if (f.is_null() || g.is_null() || q.empty() || q.size() != p.size())
        return Expr{};
    keel::Array<Expr> terms;
    terms.reserve(2 * q.size());
    for (keel::usize i = 0; i < q.size(); ++i) {
        if (q[i].is_null() || p[i].is_null() || c.kind(q[i]) != NodeKind::Symbol ||
            c.kind(p[i]) != NodeKind::Symbol) {
            return Expr{};
        }
        const Expr dfdq = c.diff(f, q[i]);
        const Expr dgdp = c.diff(g, p[i]);
        const Expr dfdp = c.diff(f, p[i]);
        const Expr dgdq = c.diff(g, q[i]);
        terms.push_back(c.mul({dfdq, dgdp}));
        terms.push_back(c.neg(c.mul({dfdp, dgdq})));
    }
    return c.simplify(c.add(terms));
}

namespace {

Expr synthesizeNextDerivSymbol(Ctx &c, Expr qSym,
                               keel::ArrayRef<Expr> existing,
                               keel::usize nextOrder)
{
    const keel::StringRef qName = c.symbol_name(qSym);
    if (!existing.empty() && c.kind(existing[0]) == NodeKind::Symbol) {
        const keel::StringRef d1 = c.symbol_name(existing[0]);
        if (d1 == keel::format("d{}", qName)) {
            keel::String nm;
            nm.reserve(nextOrder + qName.size());
            for (keel::usize k = 0; k < nextOrder; ++k)
                nm.push_back('d');
            nm.append(qName);
            return c.symbol(nm);
        }
        if (d1 == keel::format("{}dot", qName) && nextOrder == 2) {
            return c.symbol(keel::format("{}ddot", qName));
        }
        if (d1 == keel::format("{}_1", qName)) {
            return c.symbol(keel::format("{}_{}", qName, nextOrder));
        }
    }
    if (nextOrder == 1)
        return c.symbol(keel::format("d{}", qName));
    if (nextOrder == 2)
        return c.symbol(keel::format("dd{}", qName));
    return c.symbol(keel::format("d{}{}", nextOrder, qName));
}

Expr totalTimeDerivative(Ctx &c, Expr expr, Expr t,
                         keel::Array<VariationalField> &fields)
{
    if (expr.is_null())
        return Expr{};
    keel::Array<Expr> terms;
    if (!t.is_null() && c.kind(t) == NodeKind::Symbol) {
        const Expr dt = c.diff(expr, t);
        if (!c.is_zero(dt))
            terms.push_back(dt);
    }
    for (VariationalField &fld : fields) {
        if (fld.q.is_null() || c.kind(fld.q) != NodeKind::Symbol)
            continue;
        if (fld.derivatives.empty()) {
            fld.derivatives.push_back(
                synthesizeNextDerivSymbol(c, fld.q, fld.derivatives, 1));
        }
        const Expr dq = c.diff(expr, fld.q);
        if (!c.is_zero(dq))
            terms.push_back(c.mul({dq, fld.derivatives[0]}));

        const keel::usize curLen = fld.derivatives.size();
        for (keel::usize k = 0; k < curLen; ++k) {
            const Expr dSym = fld.derivatives[k];
            if (dSym.is_null() || c.kind(dSym) != NodeKind::Symbol)
                continue;
            const Expr ddk = c.diff(expr, dSym);
            if (c.is_zero(ddk))
                continue;
            if (k + 1 >= fld.derivatives.size()) {
                fld.derivatives.push_back(synthesizeNextDerivSymbol(
                    c, fld.q, fld.derivatives, k + 2));
            }
            terms.push_back(c.mul({ddk, fld.derivatives[k + 1]}));
        }
    }
    return terms.empty() ? c.zero() : c.simplify(c.add(terms));
}

} // namespace

EulerLagrangeResult euler_lagrange(Ctx &c, Expr L, Expr t,
                                  keel::ArrayRef<VariationalField> fields)
{
    EulerLagrangeResult out;
    if (L.is_null() || fields.empty())
        return out;

    keel::Array<VariationalField> workFields;
    workFields.reserve(fields.size());
    for (const auto &fld : fields)
        workFields.push_back(VariationalField{fld.q, fld.derivatives.clone()});
    for (const VariationalField &fld : workFields) {
        if (fld.q.is_null() || c.kind(fld.q) != NodeKind::Symbol)
            return EulerLagrangeResult{};
        for (Expr dSym : fld.derivatives) {
            if (dSym.is_null() || c.kind(dSym) != NodeKind::Symbol)
                return EulerLagrangeResult{};
        }
    }

    if (t.is_null() || c.kind(t) != NodeKind::Symbol) {
        out.autonomous = true;
    } else {
        out.autonomous = isZeroLinalg(c, c.diff(L, t), nullptr);
    }

    keel::Array<Expr> energySumTerms;
    out.equations.reserve(fields.size());
    out.momenta.reserve(fields.size());

    for (keel::usize i = 0; i < fields.size(); ++i) {
        const VariationalField &origFld = fields[i];
        const Expr dLdq = c.simplify(c.diff(L, origFld.q));
        Expr p_i = c.zero();
        if (!origFld.derivatives.empty()) {
            p_i = c.simplify(c.diff(L, origFld.derivatives[0]));
            energySumTerms.push_back(c.mul({origFld.derivatives[0], p_i}));
        }
        out.momenta.push_back(p_i);

        bool dependsHigher = false;
        for (keel::usize k = 1; k < origFld.derivatives.size(); ++k) {
            if (!isZeroLinalg(c, c.diff(L, origFld.derivatives[k]), nullptr)) {
                dependsHigher = true;
                break;
            }
        }
        if (isZeroLinalg(c, dLdq, nullptr) && !dependsHigher) {
            out.cyclic_coords.push_back(origFld.q);
            out.conserved_momenta.push_back(p_i);
        }

        keel::Array<Expr> elTerms{dLdq};
        for (keel::usize k = 0; k < origFld.derivatives.size(); ++k) {
            Expr term = c.simplify(c.diff(L, origFld.derivatives[k]));
            if (c.is_zero(term))
                continue;
            for (keel::usize step = 0; step <= k; ++step)
                term = totalTimeDerivative(c, term, t, workFields);
            if ((k + 1) % 2 != 0)
                term = c.neg(term);
            elTerms.push_back(term);
        }
        out.equations.push_back(c.simplify(c.add(elTerms)));
    }

    energySumTerms.push_back(c.neg(L));
    out.energy = c.simplify(c.add(energySumTerms));
    return out;
}

EulerLagrangeResult euler_lagrange(Ctx &c, Expr L, Expr t,
                                  keel::ArrayRef<Expr> q,
                                  keel::ArrayRef<Expr> dq,
                                  keel::ArrayRef<Expr> ddq)
{
    if (q.empty() || q.size() != dq.size() ||
        (!ddq.empty() && ddq.size() != q.size())) {
        return EulerLagrangeResult{};
    }
    keel::Array<VariationalField> fields(q.size());
    for (keel::usize i = 0; i < q.size(); ++i) {
        fields[i].q = q[i];
        fields[i].derivatives.push_back(dq[i]);
        if (!ddq.empty() && !ddq[i].is_null())
            fields[i].derivatives.push_back(ddq[i]);
    }
    return euler_lagrange(c, L, t, fields);
}

HamiltonEquationsResult hamilton_equations(Ctx &c, Expr H,
                                          keel::ArrayRef<Expr> q,
                                          keel::ArrayRef<Expr> p)
{
    HamiltonEquationsResult out;
    if (H.is_null() || q.empty() || q.size() != p.size()) {
        out.reason.assign("invalid Hamiltonian or phase-space variables");
        return out;
    }
    for (keel::usize i = 0; i < q.size(); ++i) {
        if (q[i].is_null() || p[i].is_null() || c.kind(q[i]) != NodeKind::Symbol ||
            c.kind(p[i]) != NodeKind::Symbol) {
            out.reason.assign("phase-space coordinates and momenta must be symbols");
            return out;
        }
    }

    out.hamiltonian = c.simplify(H);
    out.dqdt.resize(q.size());
    out.dpdt.resize(p.size());
    bool allCert = true;
    for (keel::usize i = 0; i < q.size(); ++i) {
        out.dqdt[i] = c.simplify(c.diff(out.hamiltonian, p[i]));
        out.dpdt[i] = c.simplify(c.neg(c.diff(out.hamiltonian, q[i])));
        const Expr pbQ = poisson_bracket(c, q[i], out.hamiltonian, q, p);
        const Expr pbP = poisson_bracket(c, p[i], out.hamiltonian, q, p);
        if (!isZeroLinalg(c, c.add({out.dqdt[i], c.neg(pbQ)}), nullptr) ||
            !isZeroLinalg(c, c.add({out.dpdt[i], c.neg(pbP)}), nullptr)) {
            allCert = false;
        }
    }
    const Expr pbHH = poisson_bracket(c, out.hamiltonian, out.hamiltonian, q, p);
    if (!isZeroLinalg(c, pbHH, nullptr))
        allCert = false;
    out.status = allCert ? CasStatus::Proved : CasStatus::Unevaluated;
    return out;
}

HamiltonEquationsResult legendre_transform(Ctx &c, Expr L,
                                          keel::ArrayRef<Expr> q,
                                          keel::ArrayRef<Expr> dq,
                                          keel::ArrayRef<Expr> p,
                                          Budget *budget)
{
    HamiltonEquationsResult out;
    const keel::usize n = q.size();
    if (L.is_null() || n == 0 || dq.size() != n || p.size() != n) {
        out.reason.assign("legendreTransform requires non-empty matching q, dq, and p vectors");
        return out;
    }
    for (keel::usize i = 0; i < n; ++i) {
        if (q[i].is_null() || dq[i].is_null() || p[i].is_null() ||
            c.kind(q[i]) != NodeKind::Symbol ||
            c.kind(dq[i]) != NodeKind::Symbol ||
            c.kind(p[i]) != NodeKind::Symbol) {
            out.reason.assign("q, dq, and p entries must be symbols");
            return out;
        }
    }

    keel::Array<Expr> pOfDq(n);
    for (keel::usize i = 0; i < n; ++i)
        pOfDq[i] = c.simplify(c.diff(L, dq[i]));

    // 1. Fast path: affine momentum map P(q, dq) = M(q) * dq + b(q)
    //    (covers all natural and gyroscopic mechanical systems quadratic in dq).
    SymMatrix M = jacobian(c, pOfDq, dq);
    bool isAffineInDq = true;
    for (keel::usize i = 0; i < n && isAffineInDq; ++i) {
        for (keel::usize j = 0; j < n; ++j) {
            for (keel::usize k = 0; k < n; ++k) {
                if (!isZeroLinalg(c, c.diff(M.at(i, j), dq[k]), budget)) {
                    isAffineInDq = false;
                    break;
                }
            }
        }
    }

    keel::Array<Expr> dqSol;
    if (isAffineInDq) {
        keel::Array<Expr> zeroDq(n, c.zero());
        SymMatrix rhs(n, 1, c.zero());
        for (keel::usize i = 0; i < n; ++i) {
            const Expr b_i = subsSimultaneousLinalg(c, pOfDq[i], dq, zeroDq);
            rhs.at(i, 0) = c.simplify(c.add({p[i], c.neg(b_i)}));
        }
        const SymMatrix solMat = detail::mat_or_empty(linsolve(c, M, rhs, budget));
        if (solMat.rows() == n && solMat.cols() == 1) {
            dqSol.resize(n);
            for (keel::usize i = 0; i < n; ++i)
                dqSol[i] = c.simplify(solMat.at(i, 0));
        }
    }

    // 2. Fallback: nonlinear algebraic system solveSystem(P_i(q, dq) - p_i == 0, dq).
    if (dqSol.empty()) {
        keel::Array<Expr> eqs(n);
        for (keel::usize i = 0; i < n; ++i)
            eqs[i] = c.add({pOfDq[i], c.neg(p[i])});
        const keel::Array< keel::Array<Expr> > sols =
            solve_system(c, eqs, dq, budget);
        if (!sols.empty() && sols[0].size() == n)
            dqSol = sols[0].clone();
    }

    if (dqSol.size() != n) {
        out.reason.assign("failed to invert canonical momentum map p_i = dL/d(dq_i)");
        return out;
    }

    keel::Array<Expr> hTerms;
    hTerms.reserve(n + 1);
    for (keel::usize i = 0; i < n; ++i)
        hTerms.push_back(c.mul({p[i], dqSol[i]}));
    const Expr lSub = subsSimultaneousLinalg(c, L, dq, dqSol);
    hTerms.push_back(c.neg(lSub));
    const Expr H = c.simplify(c.add(hTerms));

    out = hamilton_equations(c, H, q, p);
    out.q_dot_from_p = dqSol.clone();

    // Certify Legendre involution: dH/dp_i == dqSol[i].
    for (keel::usize i = 0; i < n; ++i) {
        if (!isZeroLinalg(c, c.add({out.dqdt[i], c.neg(dqSol[i])}), budget)) {
            out.status = CasStatus::Unevaluated;
            out.reason.assign("Legendre involution certificate dH/dp_i == dq_i(q, p) failed");
            break;
        }
    }
    return out;
}

// ---------------------------------------------------------------------------
// Differential Geometry of Curves/Surfaces & Riemannian Geometry (Item 76)
// ---------------------------------------------------------------------------

namespace {

Expr dot3Linalg(Ctx &c, keel::ArrayRef<Expr> a, keel::ArrayRef<Expr> b)
{
    return c.simplify(c.add({c.mul({a[0], b[0]}),
                             c.mul({a[1], b[1]}),
                             c.mul({a[2], b[2]})}));
}

keel::Array<Expr> cross3Linalg(Ctx &c, keel::ArrayRef<Expr> a,
                               keel::ArrayRef<Expr> b)
{
    return {
        c.simplify(c.add({c.mul({a[1], b[2]}), c.neg(c.mul({a[2], b[1]}))})),
        c.simplify(c.add({c.mul({a[2], b[0]}), c.neg(c.mul({a[0], b[2]}))})),
        c.simplify(c.add({c.mul({a[0], b[1]}), c.neg(c.mul({a[1], b[0]}))}))
    };
}

Expr positiveSqrtLinalg(Ctx &c, Expr sqExpr, keel::ArrayRef<Expr> vars)
{
    Expr s = c.simplify(sqExpr);
    if (c.is_zero(s) || s == c.one())
        return s;

    for (const Expr &v : vars) {
        if (!v.is_null() && c.kind(v) == NodeKind::Symbol) {
            Expr f;
            if (detail::factor_expr_into(c, s, v, f) && !f.is_null() &&
                (c.kind(f) == NodeKind::Pow || c.kind(f) == NodeKind::Mul)) {
                s = f;
                break;
            }
        }
    }

    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
    auto sqrtFactor = [&](Expr f) -> Expr {
        if (c.kind(f) == NodeKind::Pow &&
            c.kind(c.child(f, 1)) == NodeKind::Number) {
            const Rational &re = c.number_value(c.child(f, 1));
            keel::i64 expInt = 0;
            if (re.den() == BigInt(1) && detail::fits_i64_into(re.num(), expInt) &&
                expInt % 2 == 0) {
                Expr base = c.child(f, 0);
                // Ensure canonical positive orientation for polynomial sum bases
                keel::f64 dProbe = 0.0;
                keel::Array<keel::Pair<keel::StringRef, keel::f64>> env;
                for (const Expr &v : vars) {
                    if (!v.is_null() && c.kind(v) == NodeKind::Symbol)
                        env.emplace_back(c.symbol_name(v), 0.7);
                }
                if (((expInt / 2) % 2 != 0) && detail::eval_f64_into(c, base, env, dProbe) &&
                    dProbe < 0.0) {
                    base = c.neg(base);
                }
                return c.pow(base, c.number(expInt / 2));
            }
        }
        return c.pow(f, half);
    };

    if (c.kind(s) == NodeKind::Mul) {
        keel::Array<Expr> parts;
        for (keel::usize i = 0; i < c.child_count(s); ++i)
            parts.push_back(sqrtFactor(c.child(s, i)));
        return c.simplify(c.mul(parts));
    }
    return c.simplify(sqrtFactor(s));
}

} // namespace

FrenetSerretResult frenet_serret(Ctx &c, keel::ArrayRef<Expr> curve,
                                Expr t, Budget *budget)
{
    FrenetSerretResult out;
    if ((curve.size() != 2 && curve.size() != 3) || t.is_null() ||
        c.kind(t) != NodeKind::Symbol) {
        out.reason.assign("frenetSerret requires a 2D or 3D curve and parameter symbol t");
        return out;
    }
    if (!checkLinalgBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    keel::Array<Expr> r(3, c.zero());
    for (keel::usize i = 0; i < curve.size(); ++i) {
        if (curve[i].is_null()) {
            out.reason.assign("null curve component");
            return out;
        }
        r[i] = curve[i];
    }

    keel::Array<Expr> r1(3), r2(3), r3(3);
    for (keel::i32 i = 0; i < 3; ++i) {
        r1[i] = c.simplify(c.diff(r[i], t));
        r2[i] = c.simplify(c.diff(r1[i], t));
        r3[i] = c.simplify(c.diff(r2[i], t));
    }

    const Expr speedSq = dot3Linalg(c, r1, r1);
    if (isZeroLinalg(c, speedSq, budget)) {
        out.reason.assign("singular curve (r'(t) == 0)");
        return out;
    }
    out.speed = positiveSqrtLinalg(c, speedSq, {t});

    out.tangent.resize(3);
    for (keel::i32 i = 0; i < 3; ++i)
        out.tangent[i] = normLinalg(c, c.div(r1[i], out.speed), budget);

    const keel::Array<Expr> cross12 = cross3Linalg(c, r1, r2);
    const Expr crossNormSq = dot3Linalg(c, cross12, cross12);
    if (isZeroLinalg(c, crossNormSq, budget)) {
        // Straight line (zero curvature): T is well-defined, kappa = 0, tau = 0
        out.curvature = c.zero();
        out.torsion = c.zero();
        out.normal = {c.zero(), c.zero(), c.zero()};
        out.binormal = {c.zero(), c.zero(), c.zero()};
        const bool lineOk = isZeroLinalg(
            c, c.add({dot3Linalg(c, out.tangent, out.tangent), c.neg(c.one())}), budget);
        out.status = lineOk ? CasStatus::Proved : CasStatus::Unevaluated;
        return out;
    }

    const Expr crossNorm = positiveSqrtLinalg(c, crossNormSq, {t});
    out.binormal.resize(3);
    for (keel::i32 i = 0; i < 3; ++i)
        out.binormal[i] = normLinalg(c, c.div(cross12[i], crossNorm), budget);

    const keel::Array<Expr> nVec = cross3Linalg(c, out.binormal, out.tangent);
    out.normal.resize(3);
    for (keel::i32 i = 0; i < 3; ++i)
        out.normal[i] = normLinalg(c, nVec[i], budget);

    const Expr speedCubed = c.mul({speedSq, out.speed});
    out.curvature = normLinalg(c, c.div(crossNorm, speedCubed), budget);

    const Expr tripleProd = dot3Linalg(c, cross12, r3);
    out.torsion = normLinalg(c, c.div(tripleProd, crossNormSq), budget);

    // Certify orthonormality: T.T == 1, N.N == 1, B.B == 1, T.N == 0, T.B == 0, N.B == 0
    const bool orthoOk =
        isZeroLinalg(c, c.add({dot3Linalg(c, out.tangent, out.tangent), c.neg(c.one())}), budget) &&
        isZeroLinalg(c, c.add({dot3Linalg(c, out.normal, out.normal), c.neg(c.one())}), budget) &&
        isZeroLinalg(c, c.add({dot3Linalg(c, out.binormal, out.binormal), c.neg(c.one())}), budget) &&
        isZeroLinalg(c, dot3Linalg(c, out.tangent, out.normal), budget) &&
        isZeroLinalg(c, dot3Linalg(c, out.tangent, out.binormal), budget) &&
        isZeroLinalg(c, dot3Linalg(c, out.normal, out.binormal), budget);

    out.status = orthoOk ? CasStatus::Proved : CasStatus::Unevaluated;
    if (!orthoOk)
        out.reason.assign("Frenet-Serret frame failed orthonormality certificate");
    return out;
}

SurfaceCurvatureResult surface_curvature(Ctx &c,
                                        keel::ArrayRef<Expr> surface,
                                        Expr u, Expr v,
                                        Budget *budget)
{
    SurfaceCurvatureResult out;
    if (surface.size() != 3 || u.is_null() || v.is_null() ||
        c.kind(u) != NodeKind::Symbol || c.kind(v) != NodeKind::Symbol) {
        out.reason.assign("surfaceCurvature requires a 3D surface r(u, v) and parameter symbols u, v");
        return out;
    }
    if (!checkLinalgBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    keel::Array<Expr> ru(3), rv(3), ruu(3), ruv(3), rvv(3);
    for (keel::i32 i = 0; i < 3; ++i) {
        if (surface[i].is_null()) {
            out.reason.assign("null surface component");
            return out;
        }
        ru[i] = c.simplify(c.diff(surface[i], u));
        rv[i] = c.simplify(c.diff(surface[i], v));
        ruu[i] = c.simplify(c.diff(ru[i], u));
        ruv[i] = c.simplify(c.diff(ru[i], v));
        rvv[i] = c.simplify(c.diff(rv[i], v));
    }

    out.e = normLinalg(c, dot3Linalg(c, ru, ru), budget);
    out.f = normLinalg(c, dot3Linalg(c, ru, rv), budget);
    out.g = normLinalg(c, dot3Linalg(c, rv, rv), budget);
    out.first_form = SymMatrix(2, 2, {out.e, out.f, out.f, out.g});

    const keel::Array<Expr> crossUV = cross3Linalg(c, ru, rv);
    const Expr detI = normLinalg(
        c, c.add({c.mul({out.e, out.g}), c.neg(c.mul({out.f, out.f}))}), budget);
    if (isZeroLinalg(c, detI, budget)) {
        out.reason.assign("degenerate surface patch (E*G - F^2 == 0)");
        return out;
    }
    out.area_element = positiveSqrtLinalg(c, detI, {u, v});

    out.normal.resize(3);
    for (keel::i32 i = 0; i < 3; ++i)
        out.normal[i] = normLinalg(c, c.div(crossUV[i], out.area_element), budget);

    out.l = normLinalg(c, dot3Linalg(c, ruu, out.normal), budget);
    out.m = normLinalg(c, dot3Linalg(c, ruv, out.normal), budget);
    out.n = normLinalg(c, dot3Linalg(c, rvv, out.normal), budget);
    out.second_form = SymMatrix(2, 2, {out.l, out.m, out.m, out.n});

    const SymMatrix invI = detail::mat_or_empty(inv(c, out.first_form, budget));
    if (invI.empty()) {
        out.reason.assign("first fundamental form is singular");
        return out;
    }
    out.shape_operator = detail::mat_or_empty(invI.mul(c, out.second_form));
    for (keel::usize r = 0; r < 2; ++r)
        for (keel::usize col = 0; col < 2; ++col)
            out.shape_operator.at(r, col) =
                normLinalg(c, out.shape_operator.at(r, col), budget);

    const Expr detII = c.add({c.mul({out.l, out.n}), c.neg(c.mul({out.m, out.m}))});
    out.gaussian_curvature = normLinalg(c, c.div(detII, detI), budget);

    const Expr two = c.number(keel::i64{2});
    const Expr numH = c.add({c.mul({out.e, out.n}),
                             c.neg(c.mul({two, out.f, out.m})),
                             c.mul({out.g, out.l})});
    out.mean_curvature =
        normLinalg(c, c.div(numH, c.mul({two, detI})), budget);

    // Certify: normal is orthogonal to ru and rv, and K == detail::expr_or_null(det(S)), 2*H == tr(S)
    const Expr detS = detail::expr_or_null(det(c, out.shape_operator, budget));
    const Expr trS = detail::expr_or_null(out.shape_operator.trace(c));
    const bool certOk =
        isZeroLinalg(c, dot3Linalg(c, out.normal, ru), budget) &&
        isZeroLinalg(c, dot3Linalg(c, out.normal, rv), budget) &&
        isZeroLinalg(c, c.add({out.gaussian_curvature, c.neg(detS)}), budget) &&
        isZeroLinalg(c, c.add({c.mul({two, out.mean_curvature}), c.neg(trS)}),
                     budget);

    out.status = certOk ? CasStatus::Proved : CasStatus::Unevaluated;
    if (!certOk)
        out.reason.assign("surfaceCurvature failed normal orthogonality or Weingarten certificate");
    return out;
}

ChristoffelResult christoffel_symbols(Ctx &c, const SymMatrix &metric,
                                     keel::ArrayRef<Expr> coords,
                                     Budget *budget)
{
    ChristoffelResult out;
    const keel::usize n = coords.size();
    if (!metric.is_square() || metric.rows() != n || n == 0) {
        out.reason.assign("christoffelSymbols requires an n x n metric and n coordinate symbols");
        return out;
    }
    for (keel::usize i = 0; i < n; ++i) {
        if (coords[i].is_null() || c.kind(coords[i]) != NodeKind::Symbol) {
            out.reason.assign("coordinate entries must be symbols");
            return out;
        }
    }
    if (!checkLinalgBudget(c, budget)) {
        out.reason.assign("budget exhausted");
        return out;
    }

    out.metric = metric;
    out.inverse_metric = detail::mat_or_empty(inv(c, metric, budget));
    if (out.inverse_metric.empty()) {
        out.reason.assign("metric tensor is singular");
        return out;
    }
    for (keel::usize i = 0; i < n; ++i)
        for (keel::usize j = 0; j < n; ++j)
            out.inverse_metric.at(i, j) =
                normLinalg(c, out.inverse_metric.at(i, j), budget);

    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
    out.first_kind.assign(n, SymMatrix::zeros(c, n, n));
    out.second_kind.assign(n, SymMatrix::zeros(c, n, n));

    for (keel::usize k = 0; k < n; ++k) {
        for (keel::usize i = 0; i < n; ++i) {
            for (keel::usize j = i; j < n; ++j) {
                const Expr di_gkj = c.diff(metric.at(k, j), coords[i]);
                const Expr dj_gki = c.diff(metric.at(k, i), coords[j]);
                const Expr dk_gij = c.diff(metric.at(i, j), coords[k]);
                const Expr gamma1 = normLinalg(
                    c, c.mul({half, c.add({di_gkj, dj_gki, c.neg(dk_gij)})}),
                    budget);
                out.first_kind[k].at(i, j) = gamma1;
                out.first_kind[k].at(j, i) = gamma1;
            }
        }
    }

    for (keel::usize k = 0; k < n; ++k) {
        for (keel::usize i = 0; i < n; ++i) {
            for (keel::usize j = i; j < n; ++j) {
                keel::Array<Expr> sumTerms;
                for (keel::usize m = 0; m < n; ++m) {
                    const Expr gkm = out.inverse_metric.at(k, m);
                    const Expr gmij = out.first_kind[m].at(i, j);
                    if (!c.is_zero(gkm) && !c.is_zero(gmij))
                        sumTerms.push_back(c.mul({gkm, gmij}));
                }
                const Expr gamma2 =
                    sumTerms.empty() ? c.zero()
                                     : normLinalg(c, c.add(sumTerms), budget);
                out.second_kind[k].at(i, j) = gamma2;
                out.second_kind[k].at(j, i) = gamma2;
            }
        }
    }

    // Certify metric compatibility: nabla_k g_{ij} = d_k g_{ij} - g_{mj} Gamma^m_{ki} - g_{im} Gamma^m_{kj} == 0
    bool compatOk = true;
    for (keel::usize k = 0; k < n && compatOk; ++k) {
        for (keel::usize i = 0; i < n && compatOk; ++i) {
            for (keel::usize j = i; j < n && compatOk; ++j) {
                keel::Array<Expr> terms{c.diff(metric.at(i, j), coords[k])};
                for (keel::usize m = 0; m < n; ++m) {
                    terms.push_back(c.neg(
                        c.mul({metric.at(m, j), out.second_kind[m].at(k, i)})));
                    terms.push_back(c.neg(
                        c.mul({metric.at(i, m), out.second_kind[m].at(k, j)})));
                }
                if (!isZeroLinalg(c, c.add(terms), budget))
                    compatOk = false;
            }
        }
    }

    out.status = compatOk ? CasStatus::Proved : CasStatus::Unevaluated;
    if (!compatOk)
        out.reason.assign("Christoffel symbols failed metric-compatibility certificate nabla_k g_{ij} == 0");
    return out;
}

RiemannCurvatureResult riemann_tensor(Ctx &c, const SymMatrix &metric,
                                     keel::ArrayRef<Expr> coords,
                                     Budget *budget)
{
    RiemannCurvatureResult out;
    out.christoffel = christoffel_symbols(c, metric, coords, budget);
    if (!out.christoffel.is_proved()) {
        out.reason.assign(out.christoffel.reason);
        return out;
    }

    const keel::usize n = coords.size();
    const auto &G = out.christoffel.second_kind;
    out.riemann.clear();
    out.riemann.reserve(n);
    for (keel::usize rho = 0; rho < n; ++rho)
        out.riemann.push_back(keel::Array<SymMatrix>(n, SymMatrix::zeros(c, n, n)));

    for (keel::usize rho = 0; rho < n; ++rho) {
        for (keel::usize sigma = 0; sigma < n; ++sigma) {
            for (keel::usize mu = 0; mu < n; ++mu) {
                for (keel::usize nu = mu + 1; nu < n; ++nu) {
                    keel::Array<Expr> terms{
                        c.diff(G[rho].at(nu, sigma), coords[mu]),
                        c.neg(c.diff(G[rho].at(mu, sigma), coords[nu]))};
                    for (keel::usize lam = 0; lam < n; ++lam) {
                        terms.push_back(
                            c.mul({G[rho].at(mu, lam), G[lam].at(nu, sigma)}));
                        terms.push_back(c.neg(
                            c.mul({G[rho].at(nu, lam), G[lam].at(mu, sigma)})));
                    }
                    const Expr val = normLinalg(c, c.add(terms), budget);
                    out.riemann[rho][sigma].at(mu, nu) = val;
                    out.riemann[rho][sigma].at(nu, mu) =
                        normLinalg(c, c.neg(val), budget);
                }
            }
        }
    }

    // Ricci tensor: R_{sigma, nu} = sum_rho R^rho_{sigma, rho, nu}
    out.ricci = SymMatrix::zeros(c, n, n);
    for (keel::usize sigma = 0; sigma < n; ++sigma) {
        for (keel::usize nu = 0; nu < n; ++nu) {
            keel::Array<Expr> terms;
            for (keel::usize rho = 0; rho < n; ++rho) {
                const Expr rVal = out.riemann[rho][sigma].at(rho, nu);
                if (!c.is_zero(rVal))
                    terms.push_back(rVal);
            }
            out.ricci.at(sigma, nu) =
                terms.empty() ? c.zero() : normLinalg(c, c.add(terms), budget);
        }
    }

    // Scalar curvature: R = sum_{sigma, nu} g^{sigma, nu} R_{sigma, nu}
    keel::Array<Expr> scalarTerms;
    for (keel::usize sigma = 0; sigma < n; ++sigma) {
        for (keel::usize nu = 0; nu < n; ++nu) {
            const Expr gInv = out.christoffel.inverse_metric.at(sigma, nu);
            const Expr ric = out.ricci.at(sigma, nu);
            if (!c.is_zero(gInv) && !c.is_zero(ric))
                scalarTerms.push_back(c.mul({gInv, ric}));
        }
    }
    out.scalar_curvature = scalarTerms.empty()
                              ? c.zero()
                              : normLinalg(c, c.add(scalarTerms), budget);

    // Einstein tensor: G_{mu, nu} = R_{mu, nu} - 1/2 * R * g_{mu, nu}
    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
    out.einstein = SymMatrix::zeros(c, n, n);
    for (keel::usize mu = 0; mu < n; ++mu) {
        for (keel::usize nu = 0; nu < n; ++nu) {
            out.einstein.at(mu, nu) = normLinalg(
                c, c.add({out.ricci.at(mu, nu),
                          c.neg(c.mul({half, out.scalar_curvature,
                                       metric.at(mu, nu)}))}),
                budget);
        }
    }

    // Certify first algebraic Bianchi identity:
    //   R^rho_{sigma, mu, nu} + R^rho_{mu, nu, sigma} + R^rho_{nu, sigma, mu} == 0
    bool bianchiOk = true;
    for (keel::usize rho = 0; rho < n && bianchiOk; ++rho) {
        for (keel::usize s = 0; s < n && bianchiOk; ++s) {
            for (keel::usize mu = 0; mu < n && bianchiOk; ++mu) {
                for (keel::usize nu = 0; nu < n && bianchiOk; ++nu) {
                    const Expr cyc = c.add({out.riemann[rho][s].at(mu, nu),
                                            out.riemann[rho][mu].at(nu, s),
                                            out.riemann[rho][nu].at(s, mu)});
                    if (!isZeroLinalg(c, cyc, budget))
                        bianchiOk = false;
                }
            }
        }
    }

    out.status = bianchiOk ? CasStatus::Proved : CasStatus::Unevaluated;
    if (!bianchiOk)
        out.reason.assign("Riemann tensor failed first algebraic Bianchi identity certificate");
    return out;
}

Result<SymMatrix> ricci_tensor(Ctx &c, const SymMatrix &metric,
                               keel::ArrayRef<Expr> coords,
                               Budget *budget)
{
    RiemannCurvatureResult r = riemann_tensor(c, metric, coords, budget);
    if (!r.is_proved()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        return Error{ErrorCode::InvalidArgument};
    }
    return keel::move(r.ricci);
}

Result<Expr> scalar_curvature(Ctx &c, const SymMatrix &metric,
                              keel::ArrayRef<Expr> coords,
                              Budget *budget)
{
    RiemannCurvatureResult r = riemann_tensor(c, metric, coords, budget);
    if (!r.is_proved()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        return Error{ErrorCode::InvalidArgument};
    }
    return r.scalar_curvature;
}

GeodesicResult geodesic_equations(Ctx &c, const SymMatrix &metric,
                                 keel::ArrayRef<Expr> coords,
                                 keel::ArrayRef<Expr> velocities,
                                 keel::ArrayRef<Expr> accelerations,
                                 Budget *budget)
{
    GeodesicResult out;
    const ChristoffelResult ch = christoffel_symbols(c, metric, coords, budget);
    if (!ch.is_proved()) {
        out.reason.assign(ch.reason);
        return out;
    }

    const keel::usize n = coords.size();
    if ((!velocities.empty() && velocities.size() != n) ||
        (!accelerations.empty() && accelerations.size() != n)) {
        out.reason.assign("geodesic_equations: velocities/accelerations length must equal coords.size()");
        return out;
    }
    keel::Array<Expr> vel(n), acc(n);
    for (keel::usize i = 0; i < n; ++i) {
        vel[i] = (i < velocities.size() && !velocities[i].is_null())
                     ? velocities[i]
                     : c.symbol(keel::format("d{}", c.symbol_name(coords[i])));
        acc[i] = (i < accelerations.size() && !accelerations[i].is_null())
                     ? accelerations[i]
                     : c.symbol(keel::format("dd{}", c.symbol_name(coords[i])));
    }

    out.equations.resize(n);
    out.rhs.resize(n);
    for (keel::usize k = 0; k < n; ++k) {
        keel::Array<Expr> quadTerms;
        for (keel::usize i = 0; i < n; ++i) {
            for (keel::usize j = 0; j < n; ++j) {
                const Expr gkij = ch.second_kind[k].at(i, j);
                if (!c.is_zero(gkij))
                    quadTerms.push_back(c.mul({gkij, vel[i], vel[j]}));
            }
        }
        const Expr gammaQuad =
            quadTerms.empty() ? c.zero() : normLinalg(c, c.add(quadTerms), budget);
        out.rhs[k] = normLinalg(c, c.neg(gammaQuad), budget);
        out.equations[k] = normLinalg(c, c.add({acc[k], gammaQuad}), budget);
    }

    // Certify equivalence with Euler-Lagrange equations of L = 1/2 * g_{ij} * vel^i * vel^j
    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
    keel::Array<Expr> lTerms;
    for (keel::usize i = 0; i < n; ++i)
        for (keel::usize j = 0; j < n; ++j)
            if (!c.is_zero(metric.at(i, j)))
                lTerms.push_back(c.mul({half, metric.at(i, j), vel[i], vel[j]}));
    const Expr L = lTerms.empty() ? c.zero() : c.add(lTerms);
    const EulerLagrangeResult el =
        euler_lagrange(c, L, Expr{}, coords, vel, acc);

    bool elOk = (el.equations.size() == n);
    for (keel::usize k = 0; k < n && elOk; ++k) {
        // Raised Euler-Lagrange equation: -g^{km} E_m(L) == d2x^k + Gamma^k_{ij} dx^i dx^j
        keel::Array<Expr> raisedTerms;
        for (keel::usize m = 0; m < n; ++m) {
            const Expr gkm = ch.inverse_metric.at(k, m);
            if (!c.is_zero(gkm) && !c.is_zero(el.equations[m]))
                raisedTerms.push_back(c.neg(c.mul({gkm, el.equations[m]})));
        }
        const Expr raised =
            raisedTerms.empty() ? c.zero() : c.add(raisedTerms);
        if (!isZeroLinalg(c, c.add({out.equations[k], c.neg(raised)}), budget))
            elOk = false;
    }

    out.status = elOk ? CasStatus::Proved : CasStatus::Unevaluated;
    if (!elOk)
        out.reason.assign("Geodesic equations failed Euler-Lagrange equivalence certificate");
    return out;
}

SymMatrix sym_diag(Ctx &c, const SymMatrix &a, i64 k)
{
    const usize r = a.rows();
    const usize col = a.cols();
    if (r == 0 || col == 0)
        return SymMatrix(0, 0, c.zero());
    if (r == 1 || col == 1) {
        const usize n = (r == 1) ? col : r;
        const usize absK = keel::as<usize>(k < 0 ? -k : k);
        const usize sz = n + absK;
        SymMatrix out(sz, sz, c.zero());
        for (usize i = 0; i < n; ++i) {
            const Expr val = (r == 1) ? a(0, i) : a(i, 0);
            const usize rr = (k >= 0) ? i : (i + absK);
            const usize cc = (k >= 0) ? (i + absK) : i;
            out(rr, cc) = val;
        }
        return out;
    }
    const i64 rowOff = (k < 0) ? -k : 0;
    const i64 colOff = (k > 0) ? k : 0;
    if (keel::as<usize>(rowOff) >= r || keel::as<usize>(colOff) >= col)
        return SymMatrix(0, 1, c.zero());
    const usize diagLen = keel::min(r - keel::as<usize>(rowOff), col - keel::as<usize>(colOff));
    SymMatrix out(diagLen, 1, c.zero());
    for (usize i = 0; i < diagLen; ++i)
        out(i, 0) = a(keel::as<usize>(rowOff) + i, keel::as<usize>(colOff) + i);
    return out;
}

SymMatrix sym_sum(Ctx &c, const SymMatrix &a, i32 dim)
{
    const usize r = a.rows();
    const usize col = a.cols();
    if (r == 0 || col == 0)
        return SymMatrix(1, 1, c.zero());
    i32 effDim = dim;
    if (effDim == 0)
        effDim = (r == 1) ? 2 : 1;
    if (effDim == 1) {
        SymMatrix out(1, col, c.zero());
        for (usize cc = 0; cc < col; ++cc) {
            Array<Expr> terms;
            terms.reserve(r);
            for (usize rr = 0; rr < r; ++rr)
                terms.push_back(a(rr, cc));
            out(0, cc) = c.add(terms);
        }
        return out;
    }
    if (effDim == 2) {
        SymMatrix out(r, 1, c.zero());
        for (usize rr = 0; rr < r; ++rr) {
            Array<Expr> terms;
            terms.reserve(col);
            for (usize cc = 0; cc < col; ++cc)
                terms.push_back(a(rr, cc));
            out(rr, 0) = c.add(terms);
        }
        return out;
    }
    return a.clone();
}

SymMatrix sym_prod(Ctx &c, const SymMatrix &a, i32 dim)
{
    const usize r = a.rows();
    const usize col = a.cols();
    if (r == 0 || col == 0)
        return SymMatrix(1, 1, c.one());
    i32 effDim = dim;
    if (effDim == 0)
        effDim = (r == 1) ? 2 : 1;
    if (effDim == 1) {
        SymMatrix out(1, col, c.one());
        for (usize cc = 0; cc < col; ++cc) {
            Array<Expr> factors;
            factors.reserve(r);
            for (usize rr = 0; rr < r; ++rr)
                factors.push_back(a(rr, cc));
            out(0, cc) = c.mul(factors);
        }
        return out;
    }
    if (effDim == 2) {
        SymMatrix out(r, 1, c.one());
        for (usize rr = 0; rr < r; ++rr) {
            Array<Expr> factors;
            factors.reserve(col);
            for (usize cc = 0; cc < col; ++cc)
                factors.push_back(a(rr, cc));
            out(rr, 0) = c.mul(factors);
        }
        return out;
    }
    return a.clone();
}

} // namespace stem::cas
