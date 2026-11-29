#include "keel/core.h"
#include "keel/math.h"
#include "keel/cas/core/series.h"
#include "keel/cas/integrate/ratint.h"
#include "keel/cas/linalg/symmatrix.h"
#include "keel/cas/poly/zassenhaus.h"

#include "keel/array.h"
#include "keel/format.h"
#include "keel/string.h"

#include "cas_internal.h"

namespace keel::cas {

namespace {

bool checkSeriesBudget(const Ctx &c, Budget *budget)
{
    if (!budget)
        return true;
    return budget->step() && budget->record_arena_bytes(c.node_count() * 32);
}

bool mentionsSymbol(const Ctx &c, Expr e, Expr var)
{
    if (e.is_null())
        return false;
    if (e == var)
        return true;
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        if (mentionsSymbol(c, c.child(e, i), var))
            return true;
    return false;
}

// Fold exact rational and trivial elementary function values (sin(0)->0,
// cos(0)->1, exp(0)->1, log(1)->0, etc.) inside an expression `e`, and
// expand polynomial products so canceling symbolic coefficients (such as
// a - a -> 0) reduce canonically to zero.
Expr foldConst(Ctx &c, Expr e)
{
    if (e.is_null())
        return Expr();
    Rational r;
    if (detail::eval_exact_into(c, e, {}, r))
        return c.number(r);
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        keel::Array<Expr> args;
        args.reserve(c.child_count(e));
        bool allConst = true;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr arg = foldConst(c, c.child(e, i));
            if (arg.is_null())
                return Expr();
            keel::f64 dVal = 0.0;
            if (!detail::eval_f64_into(c, arg, {}, dVal))
                allConst = false;
            args.push_back(arg);
        }
        const Expr fn = c.func(c.func_name(e), args);
        if (detail::eval_exact_into(c, fn, {}, r))
            return c.number(r);
        if (allConst)
            return c.simplify(fn);
        return fn;
    }
    case NodeKind::Pow: {
        const Expr b = foldConst(c, c.child(e, 0));
        const Expr ex = foldConst(c, c.child(e, 1));
        if (b.is_null() || ex.is_null())
            return Expr();
        if (c.is_zero(b) && c.kind(ex) == NodeKind::Number) {
            if (c.number_value(ex).signum() <= 0)
                return Expr();
            return c.zero();
        }
        if (c.kind(b) == NodeKind::Number && c.number_value(b).signum() < 0 &&
            c.kind(ex) == NodeKind::Number &&
            !(c.number_value(ex).den() == BigInt(1))) {
            keel::i64 q = 0;
            if (!detail::fits_i64_into(c.number_value(ex).den(), q) || q % 2 == 0)
                return Expr();
        }
        return c.expand(c.pow(b, ex));
    }
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr k = foldConst(c, c.child(e, i));
            if (k.is_null())
                return Expr();
            kids.push_back(k);
        }
        const Expr built =
            c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids);
        return c.expand(built);
    }
    }
    return e;
}

bool isZeroCoeff(Ctx &c, Expr e)
{
    if (e.is_null())
        return false;
    if (c.is_zero(e))
        return true;
    const Expr f = foldConst(c, e);
    return !f.is_null() && c.is_zero(f);
}

// Substitute `from -> to` while folding constants and checking for poles
// (0^negative, log(0)). Returns null Expr if substitution hits a pole.
Expr safeSubsAndFold(Ctx &c, Expr e, Expr from, Expr to)
{
    if (e.is_null())
        return Expr();
    if (e == from)
        return to;
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        const keel::StringRef fn = c.func_name(e);
        if (c.child_count(e) != 1) {
            keel::Array<Expr> args;
            args.reserve(c.child_count(e));
            for (keel::usize i = 0; i < c.child_count(e); ++i) {
                const Expr ai = safeSubsAndFold(c, c.child(e, i), from, to);
                if (ai.is_null())
                    return Expr();
                args.push_back(ai);
            }
            if ((fn == "bessely" || fn == "besselk") &&
                isZeroCoeff(c, args[1]))
                return Expr();
            return foldConst(c, c.func(fn, args));
        }
        const Expr a = safeSubsAndFold(c, c.child(e, 0), from, to);
        if (a.is_null())
            return Expr();
        if ((fn == "log" || fn == "Ei" || fn == "Ci") && isZeroCoeff(c, a))
            return Expr();
        if (fn == "li" &&
            isZeroCoeff(c, c.add({a, c.number(keel::i64{-1})})))
            return Expr();
        return foldConst(c, c.func(fn, a));
    }
    case NodeKind::Pow: {
        const Expr b = safeSubsAndFold(c, c.child(e, 0), from, to);
        const Expr ex = safeSubsAndFold(c, c.child(e, 1), from, to);
        if (b.is_null() || ex.is_null())
            return Expr();
        if (isZeroCoeff(c, b)) {
            if (c.kind(ex) != NodeKind::Number ||
                c.number_value(ex).signum() <= 0)
                return Expr();
            return c.zero();
        }
        return foldConst(c, c.pow(b, ex));
    }
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr k = safeSubsAndFold(c, c.child(e, i), from, to);
            if (k.is_null())
                return Expr();
            kids.push_back(k);
        }
        return foldConst(
            c, c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids));
    }
    }
    return Expr();
}

// Truncated Laurent series S(t) = sum_{k=0}^{coeffs.size()-1} coeffs[k] t^{val+k} + O(t^{maxDeg+1}).
struct Laurent
{
    keel::i32 val = 0;
    keel::i32 maxDeg = 0;
    keel::Array<Expr> coeffs;

    Laurent() noexcept = default;
    Laurent(keel::i32 v, keel::i32 m, keel::Array<Expr> cs = {}) noexcept
        : val(v), maxDeg(m), coeffs(keel::move(cs))
    {
    }
    Laurent(const Laurent &o) : val(o.val), maxDeg(o.maxDeg), coeffs(o.coeffs.clone()) {}
    Laurent &operator=(const Laurent &o)
    {
        if (this != &o) {
            val = o.val;
            maxDeg = o.maxDeg;
            coeffs = o.coeffs.clone();
        }
        return *this;
    }
    Laurent(Laurent &&) noexcept = default;
    Laurent &operator=(Laurent &&) noexcept = default;
};

void normalizeSeries(Ctx &c, Laurent &s)
{
    for (Expr &coef : s.coeffs)
        coef = foldConst(c, coef);
    while (!s.coeffs.empty() && isZeroCoeff(c, s.coeffs.front())) {
        s.coeffs.remove_at(0);
        ++s.val;
    }
    if (s.coeffs.empty()) {
        s.val = s.maxDeg + 1;
        return;
    }
    if (s.val > s.maxDeg) {
        s.coeffs.clear();
        s.val = s.maxDeg + 1;
        return;
    }
    const keel::usize maxCount =
        keel::as<keel::usize>(s.maxDeg - s.val + 1);
    if (s.coeffs.size() > maxCount)
        s.coeffs.resize(maxCount);
}

Expr coeffAt(Ctx &c, const Laurent &s, keel::i32 deg)
{
    if (deg < s.val)
        return c.zero();
    const keel::i32 idx = deg - s.val;
    if (idx < 0 || keel::as<keel::usize>(idx) >= s.coeffs.size())
        return c.zero();
    return s.coeffs[keel::as<keel::usize>(idx)];
}

Laurent makeConstSeries(Ctx &c, Expr val, keel::i32 maxDeg)
{
    Laurent s;
    s.val = 0;
    s.maxDeg = maxDeg;
    s.coeffs.push_back(foldConst(c, val));
    normalizeSeries(c, s);
    return s;
}

Laurent addSeries(Ctx &c, const Laurent &a, const Laurent &b)
{
    Laurent out;
    out.maxDeg = keel::min(a.maxDeg, b.maxDeg);
    out.val = keel::min(a.val, b.val);
    if (out.val > out.maxDeg) {
        out.val = out.maxDeg + 1;
        return out;
    }
    out.coeffs.reserve(out.maxDeg - out.val + 1);
    for (keel::i32 d = out.val; d <= out.maxDeg; ++d) {
        out.coeffs.push_back(
            foldConst(c, c.add({coeffAt(c, a, d), coeffAt(c, b, d)})));
    }
    normalizeSeries(c, out);
    return out;
}

Laurent scaleSeries(Ctx &c, const Laurent &a, Expr factor)
{
    Laurent out = a;
    for (Expr &coef : out.coeffs)
        coef = foldConst(c, c.mul({factor, coef}));
    normalizeSeries(c, out);
    return out;
}

Laurent mulSeries(Ctx &c, const Laurent &a, const Laurent &b)
{
    Laurent out;
    out.maxDeg = keel::min(a.maxDeg + b.val, b.maxDeg + a.val);
    if (a.coeffs.empty() || b.coeffs.empty()) {
        out.val = out.maxDeg + 1;
        return out;
    }
    out.val = a.val + b.val;
    if (out.val > out.maxDeg) {
        out.val = out.maxDeg + 1;
        return out;
    }
    const keel::i32 len = out.maxDeg - out.val + 1;
    out.coeffs.assign(len, c.zero());
    for (keel::i32 i = 0; i < keel::as<keel::i32>(a.coeffs.size()) && i < len; ++i) {
        if (isZeroCoeff(c, a.coeffs[keel::as<keel::usize>(i)]))
            continue;
        for (keel::i32 j = 0;
             j < keel::as<keel::i32>(b.coeffs.size()) && i + j < len; ++j) {
            if (isZeroCoeff(c, b.coeffs[keel::as<keel::usize>(j)]))
                continue;
            const Expr prod =
                c.mul({a.coeffs[keel::as<keel::usize>(i)],
                       b.coeffs[keel::as<keel::usize>(j)]});
            out.coeffs[keel::as<keel::usize>(i + j)] = foldConst(
                c, c.add({out.coeffs[keel::as<keel::usize>(i + j)], prod}));
        }
    }
    normalizeSeries(c, out);
    return out;
}

bool invSeries(Ctx &c, const Laurent &b, Laurent &out)
{
    if (b.coeffs.empty() || isZeroCoeff(c, b.coeffs.front()))
        return false; // division by series that is identically 0 up to its precision
    const keel::i32 relPrec = b.maxDeg - b.val;
    if (relPrec < 0)
        return false;
    const Expr b0 = b.coeffs.front();
    const Expr invB0 = foldConst(c, c.pow(b0, c.number(keel::i64{-1})));
    if (invB0.is_null())
        return false;

    out.val = -b.val;
    out.maxDeg = -b.val + relPrec;
    out.coeffs.assign(relPrec + 1, c.zero());
    out.coeffs[0] = invB0;
    for (keel::i32 k = 1; k <= relPrec; ++k) {
        keel::Array<Expr> terms;
        for (keel::i32 j = 1; j <= k; ++j) {
            const Expr bj = coeffAt(c, b, b.val + j);
            if (!isZeroCoeff(c, bj) &&
                !isZeroCoeff(c, out.coeffs[keel::as<keel::usize>(k - j)])) {
                terms.push_back(
                    c.mul({bj, out.coeffs[keel::as<keel::usize>(k - j)]}));
            }
        }
        if (!terms.empty()) {
            out.coeffs[keel::as<keel::usize>(k)] =
                foldConst(c, c.mul({c.neg(invB0), c.add(terms)}));
        }
    }
    normalizeSeries(c, out);
    return true;
}

bool powIntSeries(Ctx &c, const Laurent &base, keel::i64 k, keel::i32 relPrec,
                  Laurent &out)
{
    if (k == 0) {
        out = makeConstSeries(c, c.one(), relPrec);
        return true;
    }
    Laurent cur = base;
    if (k < 0) {
        if (!invSeries(c, base, cur))
            return false;
        k = -k;
    }
    bool hasRes = false;
    Laurent res;
    keel::u64 exp = keel::as<keel::u64>(k);
    while (exp > 0) {
        if (exp & 1ULL) {
            res = hasRes ? mulSeries(c, res, cur) : cur;
            hasRes = true;
        }
        exp >>= 1ULL;
        if (exp > 0)
            cur = mulSeries(c, cur, cur);
    }
    out = res;
    return true;
}

bool powRatSeries(Ctx &c, const Laurent &base, const Rational &r, keel::i32 relPrec,
                  Laurent &out)
{
    keel::i64 p = 0, q = 0;
    if (!detail::fits_i64_into(r.num(), p) || !detail::fits_i64_into(r.den(), q) || q <= 0)
        return false;
    if (q == 1)
        return powIntSeries(c, base, p, relPrec, out);
    if (base.coeffs.empty()) {
        if (p <= 0)
            return false;
        out.val = (base.maxDeg * keel::as<keel::i32>(p)) / keel::as<keel::i32>(q) + 1;
        out.maxDeg = out.val - 1;
        out.coeffs.clear();
        return true;
    }
    if ((keel::as<keel::i64>(base.val) * p) % q != 0)
        return false; // fractional branch point in t
    const keel::i32 outVal =
        keel::as<keel::i32>((keel::as<keel::i64>(base.val) * p) / q);
    const keel::i32 L = base.maxDeg - base.val;
    if (L < 0)
        return false;

    const Expr b0 = base.coeffs.front();
    const Expr c0 = foldConst(c, c.pow(b0, c.number(r)));
    if (c0.is_null())
        return false;
    const Expr invB0 = foldConst(c, c.pow(b0, c.number(keel::i64{-1})));
    if (invB0.is_null())
        return false;

    // u(t) = (base / (b0 * t^val)) - 1, which has valuation >= 1 and maxDeg = L.
    Laurent u;
    u.val = 1;
    u.maxDeg = L;
    for (keel::i32 j = 1; j <= L; ++j)
        u.coeffs.push_back(foldConst(c, c.mul({invB0, coeffAt(c, base, base.val + j)})));
    normalizeSeries(c, u);

    // Binomial expansion: (1 + u)^r = sum_{k=0}^L binom(r, k) u^k.
    Laurent sum = makeConstSeries(c, c.one(), L);
    Laurent uk = u;
    Rational binom(1);
    for (keel::i32 k = 1; k <= L && !uk.coeffs.empty(); ++k) {
        binom = binom * (r - Rational(keel::as<keel::i64>(k - 1))) /
                Rational(keel::as<keel::i64>(k));
        sum = addSeries(c, sum, scaleSeries(c, uk, c.number(binom)));
        if (k < L)
            uk = mulSeries(c, uk, u);
    }

    // Multiply by c0 * t^outVal.
    out = scaleSeries(c, sum, c0);
    if (!out.coeffs.empty())
        out.val += outVal;
    out.maxDeg = L + outVal;
    normalizeSeries(c, out);
    return true;
}

Laurent diffSeries(Ctx &c, const Laurent &a)
{
    Laurent out;
    out.maxDeg = a.maxDeg - 1;
    if (a.coeffs.empty()) {
        out.val = out.maxDeg + 1;
        return out;
    }
    out.val = a.val - 1;
    for (keel::usize i = 0; i < a.coeffs.size(); ++i) {
        const keel::i32 deg = a.val + keel::as<keel::i32>(i);
        if (deg == 0) {
            out.coeffs.push_back(c.zero());
        } else {
            out.coeffs.push_back(foldConst(
                c, c.mul({c.number(keel::as<keel::i64>(deg)), a.coeffs[i]})));
        }
    }
    normalizeSeries(c, out);
    return out;
}

// Integrate a Taylor series G(t) (requires val >= 0) from 0 to t:
// int_0^t (sum_{d>=0} g_d tau^d) dtau = sum_{d>=0} g_d/(d+1) t^{d+1}.
bool integrateSeriesZeroConst(Ctx &c, const Laurent &g, Laurent &out)
{
    if (!g.coeffs.empty() && g.val < 0)
        return false;
    out.maxDeg = g.maxDeg + 1;
    if (g.coeffs.empty()) {
        out.val = out.maxDeg + 1;
        return true;
    }
    out.val = g.val + 1;
    out.coeffs.reserve(g.coeffs.size());
    for (keel::usize i = 0; i < g.coeffs.size(); ++i) {
        const keel::i32 d = g.val + keel::as<keel::i32>(i);
        out.coeffs.push_back(foldConst(
            c, c.mul({c.number(Rational(keel::i64{1}, BigInt(d + 1))),
                      g.coeffs[i]})));
    }
    normalizeSeries(c, out);
    return true;
}

keel::i32 exprSign(Ctx &c, Expr e)
{
    if (e.is_null())
        return 0;
    Rational r;
    if (detail::eval_exact_into(c, e, {}, r))
        return r.signum();
    if (c.is_assumed_positive(e))
        return +1;
    if (c.is_assumed_negative(e))
        return -1;
    keel::f64 dVal = 0.0;
    if (detail::eval_f64_into(c, e, {}, dVal)) {
        if (dVal > 1e-12)
            return +1;
        if (dVal < -1e-12)
            return -1;
    }
    return 0;
}

bool evalFuncSeries(Ctx &c, keel::StringRef fn, const Laurent &arg,
                    Laurent &out, bool positiveT = false)
{
    if (fn == "sqrt") {
        return powRatSeries(c, arg, Rational(keel::i64{1}, BigInt(2)),
                            arg.maxDeg, out);
    }
    if (!arg.coeffs.empty() && arg.val < 0) {
        if (!positiveT && (-arg.val) % 2 != 0)
            return false; // odd pole changes sign across two-sided t -> 0
        const keel::i32 sgn = exprSign(c, arg.coeffs.front());
        if (sgn == 0)
            return false;
        const keel::i32 highDeg = keel::max(32, -arg.val * 8);
        if (fn == "atan") {
            Laurent invArg, atanInv;
            if (!invSeries(c, arg, invArg) ||
                !evalFuncSeries(c, "atan", invArg, atanInv, positiveT))
                return false;
            const Expr halfPi = c.mul(
                {c.number(Rational(keel::as<keel::i64>(sgn), BigInt(2))),
                 c.symbol("pi")});
            out = addSeries(
                c, makeConstSeries(c, halfPi, atanInv.maxDeg),
                scaleSeries(c, atanInv, c.number(keel::i64{-1})));
            return true;
        }
        if (fn == "acot") {
            Laurent invArg, atanInv;
            if (!invSeries(c, arg, invArg) ||
                !evalFuncSeries(c, "atan", invArg, atanInv, positiveT))
                return false;
            if (sgn > 0) {
                out = atanInv;
            } else {
                out = addSeries(
                    c, makeConstSeries(c, c.symbol("pi"), atanInv.maxDeg),
                    atanInv);
            }
            return true;
        }
        if (fn == "exp" && sgn < 0) {
            out = makeConstSeries(c, c.zero(), highDeg);
            return true;
        }
        if (fn == "tanh" || fn == "coth" || fn == "erf") {
            out = makeConstSeries(
                c, c.number(keel::as<keel::i64>(sgn)), highDeg);
            return true;
        }
        if (fn == "erfc") {
            out = makeConstSeries(
                c, c.number(keel::as<keel::i64>(1 - sgn)), highDeg);
            return true;
        }
        if (fn == "Si") {
            const Expr halfPi = c.mul(
                {c.number(Rational(keel::as<keel::i64>(sgn), BigInt(2))),
                 c.symbol("pi")});
            out = makeConstSeries(c, halfPi, highDeg);
            return true;
        }
        if (fn == "Ci" && sgn > 0) {
            out = makeConstSeries(c, c.zero(), highDeg);
            return true;
        }
        if (fn == "Ei" && sgn < 0) {
            out = makeConstSeries(c, c.zero(), highDeg);
            return true;
        }
        if (fn == "FresnelS" || fn == "FresnelC") {
            out = makeConstSeries(
                c,
                c.number(Rational(keel::as<keel::i64>(sgn), BigInt(2))),
                highDeg);
            return true;
        }
        if (fn == "sech" || fn == "csch") {
            out = makeConstSeries(c, c.zero(), highDeg);
            return true;
        }
        return false; // essential singularity / pole inside transcendental
    }
    const keel::i32 L = arg.maxDeg;
    if (L < 0)
        return false;
    const Expr c0 = foldConst(c, coeffAt(c, arg, 0));
    if (c0.is_null())
        return false;

    // u(t) = arg(t) - c0, with valuation >= 1 and maxDeg = L.
    Laurent u = addSeries(c, arg, makeConstSeries(c, c.neg(c0), L));
    if (fn == "exp") {
        const Expr expC0 = foldConst(c, c.func("exp", c0));
        Laurent sum = makeConstSeries(c, c.one(), L);
        Laurent uk = u;
        BigInt fact(1);
        for (keel::i32 k = 1; k <= L && !uk.coeffs.empty(); ++k) {
            fact = fact * BigInt(k);
            sum = addSeries(
                c, sum, scaleSeries(c, uk, c.number(Rational(BigInt(1), fact))));
            if (k < L)
                uk = mulSeries(c, uk, u);
        }
        out = scaleSeries(c, sum, expC0);
        return true;
    }
    if (fn == "log") {
        if (isZeroCoeff(c, c0))
            return false; // log(0 + ...) has a logarithmic branch point
        const Expr logC0 = foldConst(c, c.func("log", c0));
        const Expr invC0 = foldConst(c, c.pow(c0, c.number(keel::i64{-1})));
        if (invC0.is_null())
            return false;
        const Laurent w = scaleSeries(c, u, invC0);
        Laurent sum = makeConstSeries(c, logC0, L);
        Laurent wk = w;
        for (keel::i32 k = 1; k <= L && !wk.coeffs.empty(); ++k) {
            const Rational coef((k % 2 == 1) ? keel::i64{1} : keel::i64{-1},
                                BigInt(k));
            sum = addSeries(c, sum, scaleSeries(c, wk, c.number(coef)));
            if (k < L)
                wk = mulSeries(c, wk, w);
        }
        out = sum;
        return true;
    }
    if (fn == "sin" || fn == "cos" || fn == "sinh" || fn == "cosh") {
        const bool hyp = (fn == "sinh" || fn == "cosh");
        Laurent sU = makeConstSeries(c, c.zero(), L);
        Laurent cU = makeConstSeries(c, c.one(), L);
        Laurent uk = u;
        BigInt fact(1);
        for (keel::i32 k = 1; k <= L && !uk.coeffs.empty(); ++k) {
            fact = fact * BigInt(k);
            const keel::i64 sign =
                (!hyp && ((k / 2) % 2 == 1)) ? keel::i64{-1} : keel::i64{1};
            const Expr coef = c.number(Rational(sign, fact));
            if (k % 2 == 1)
                sU = addSeries(c, sU, scaleSeries(c, uk, coef));
            else
                cU = addSeries(c, cU, scaleSeries(c, uk, coef));
            if (k < L)
                uk = mulSeries(c, uk, u);
        }
        if (fn == "sin") {
            const Expr s0 = foldConst(c, c.func("sin", c0));
            const Expr cs0 = foldConst(c, c.func("cos", c0));
            out = addSeries(c, scaleSeries(c, cU, s0), scaleSeries(c, sU, cs0));
            return true;
        }
        if (fn == "cos") {
            const Expr s0 = foldConst(c, c.func("sin", c0));
            const Expr cs0 = foldConst(c, c.func("cos", c0));
            out = addSeries(c, scaleSeries(c, cU, cs0),
                            scaleSeries(c, sU, c.neg(s0)));
            return true;
        }
        if (fn == "sinh") {
            const Expr sh0 = foldConst(c, c.func("sinh", c0));
            const Expr ch0 = foldConst(c, c.func("cosh", c0));
            out = addSeries(c, scaleSeries(c, cU, sh0), scaleSeries(c, sU, ch0));
            return true;
        }
        const Expr sh0 = foldConst(c, c.func("sinh", c0));
        const Expr ch0 = foldConst(c, c.func("cosh", c0));
        out = addSeries(c, scaleSeries(c, cU, ch0), scaleSeries(c, sU, sh0));
        return true;
    }
    if (fn == "tan" || fn == "cot" || fn == "sec" || fn == "csc") {
        Laurent s, cs, inv;
        if (!evalFuncSeries(c, "sin", arg, s) ||
            !evalFuncSeries(c, "cos", arg, cs))
            return false;
        if (fn == "tan") {
            return invSeries(c, cs, inv) && ((out = mulSeries(c, s, inv)), true);
        }
        if (fn == "cot") {
            return invSeries(c, s, inv) && ((out = mulSeries(c, cs, inv)), true);
        }
        if (fn == "sec") {
            return invSeries(c, cs, out);
        }
        return invSeries(c, s, out);
    }
    if (fn == "tanh" || fn == "coth" || fn == "sech" || fn == "csch") {
        Laurent sh, ch, inv;
        if (!evalFuncSeries(c, "sinh", arg, sh) ||
            !evalFuncSeries(c, "cosh", arg, ch))
            return false;
        if (fn == "tanh") {
            return invSeries(c, ch, inv) && ((out = mulSeries(c, sh, inv)), true);
        }
        if (fn == "coth") {
            return invSeries(c, sh, inv) && ((out = mulSeries(c, ch, inv)), true);
        }
        if (fn == "sech") {
            return invSeries(c, ch, out);
        }
        return invSeries(c, sh, out);
    }
    if (fn == "atan" || fn == "atanh" || fn == "asin" || fn == "acos" ||
        fn == "asinh" || fn == "acosh") {
        const Laurent dA = diffSeries(c, arg);
        const Laurent a2 = mulSeries(c, arg, arg);
        const Laurent one = makeConstSeries(c, c.one(), L);
        Laurent factor;
        if (fn == "atan") {
            if (!invSeries(c, addSeries(c, one, a2), factor))
                return false;
        } else if (fn == "atanh") {
            if (!invSeries(c, addSeries(c, one, scaleSeries(c, a2, c.number(keel::i64{-1}))),
                           factor))
                return false;
        } else if (fn == "asin" || fn == "acos") {
            if (!powRatSeries(
                    c, addSeries(c, one, scaleSeries(c, a2, c.number(keel::i64{-1}))),
                    Rational(keel::i64{-1}, BigInt(2)), L, factor))
                return false;
            if (fn == "acos")
                factor = scaleSeries(c, factor, c.number(keel::i64{-1}));
        } else if (fn == "asinh") {
            if (!powRatSeries(c, addSeries(c, one, a2),
                              Rational(keel::i64{-1}, BigInt(2)), L, factor))
                return false;
        } else {
            // acosh: 1 / sqrt(A^2 - 1)
            if (!powRatSeries(
                    c, addSeries(c, a2, makeConstSeries(c, c.number(keel::i64{-1}), L)),
                    Rational(keel::i64{-1}, BigInt(2)), L, factor))
                return false;
        }
        Laurent intPart;
        if (!integrateSeriesZeroConst(c, mulSeries(c, dA, factor), intPart))
            return false;
        const Expr f0 = foldConst(c, c.func(fn, c0));
        out = addSeries(c, makeConstSeries(c, f0, L), intPart);
        return true;
    }
    if (fn == "erf" || fn == "erfc" || fn == "erfi") {
        const Laurent dA = diffSeries(c, arg);
        const Laurent a2 = mulSeries(c, arg, arg);
        const Laurent expArg =
            (fn == "erfi") ? a2 : scaleSeries(c, a2, c.number(keel::i64{-1}));
        Laurent expS;
        if (!evalFuncSeries(c, "exp", expArg, expS, positiveT))
            return false;
        const Expr twoOverSqrtPi = c.mul(
            {c.number(keel::i64{fn == "erfc" ? -2 : 2}),
             c.pow(c.symbol("pi"),
                   c.number(Rational(keel::i64{-1}, BigInt(2))))});
        Laurent intPart;
        if (!integrateSeriesZeroConst(
                c, scaleSeries(c, mulSeries(c, dA, expS), twoOverSqrtPi),
                intPart))
            return false;
        const Expr f0 = foldConst(c, c.func(fn, c0));
        out = addSeries(c, makeConstSeries(c, f0, L), intPart);
        return true;
    }
    if (fn == "Si") {
        if (isZeroCoeff(c, c0)) {
            Laurent sum = makeConstSeries(c, c.zero(), L);
            const Laurent u2 = mulSeries(c, u, u);
            Laurent upow = u;
            BigInt fact(1);
            for (keel::i32 m = 0; 2 * m + 1 <= L && !upow.coeffs.empty(); ++m) {
                if (m > 0) {
                    fact = fact * BigInt(2 * m) * BigInt(2 * m + 1);
                }
                const keel::i64 sgn =
                    (m % 2 == 0) ? keel::i64{1} : keel::i64{-1};
                const Expr coef = c.number(
                    Rational(sgn, fact * BigInt(2 * m + 1)));
                sum = addSeries(c, sum, scaleSeries(c, upow, coef));
                if (2 * (m + 1) + 1 <= L)
                    upow = mulSeries(c, upow, u2);
            }
            out = sum;
            return true;
        }
        Laurent sinA, invA, intPart;
        if (!evalFuncSeries(c, "sin", arg, sinA, positiveT) ||
            !invSeries(c, arg, invA))
            return false;
        const Laurent dA = diffSeries(c, arg);
        if (!integrateSeriesZeroConst(
                c, mulSeries(c, mulSeries(c, sinA, invA), dA), intPart))
            return false;
        const Expr f0 = foldConst(c, c.func(fn, c0));
        out = addSeries(c, makeConstSeries(c, f0, L), intPart);
        return true;
    }
    if (fn == "Ci" || fn == "Ei") {
        if (isZeroCoeff(c, c0))
            return false;
        Laurent numS, invA, intPart;
        const keel::StringRef numFn = (fn == "Ci") ? "cos" : "exp";
        if (!evalFuncSeries(c, numFn, arg, numS, positiveT) ||
            !invSeries(c, arg, invA))
            return false;
        const Laurent dA = diffSeries(c, arg);
        if (!integrateSeriesZeroConst(
                c, mulSeries(c, mulSeries(c, numS, invA), dA), intPart))
            return false;
        const Expr f0 = foldConst(c, c.func(fn, c0));
        out = addSeries(c, makeConstSeries(c, f0, L), intPart);
        return true;
    }
    if (fn == "li") {
        if (isZeroCoeff(c, c0) ||
            isZeroCoeff(c, c.add({c0, c.number(keel::i64{-1})})))
            return false;
        Laurent logA, invLogA, intPart;
        if (!evalFuncSeries(c, "log", arg, logA, positiveT) ||
            !invSeries(c, logA, invLogA))
            return false;
        const Laurent dA = diffSeries(c, arg);
        if (!integrateSeriesZeroConst(c, mulSeries(c, invLogA, dA), intPart))
            return false;
        const Expr f0 = foldConst(c, c.func(fn, c0));
        out = addSeries(c, makeConstSeries(c, f0, L), intPart);
        return true;
    }
    if (fn == "FresnelS" || fn == "FresnelC") {
        const Laurent dA = diffSeries(c, arg);
        const Laurent a2 = mulSeries(c, arg, arg);
        const Expr halfPi = c.mul(
            {c.number(Rational(keel::i64{1}, BigInt(2))), c.symbol("pi")});
        const Laurent trigArg = scaleSeries(c, a2, halfPi);
        Laurent trigS, intPart;
        if (!evalFuncSeries(c, fn == "FresnelS" ? "sin" : "cos", trigArg, trigS,
                            positiveT) ||
            !integrateSeriesZeroConst(c, mulSeries(c, dA, trigS), intPart))
            return false;
        const Expr f0 = foldConst(c, c.func(fn, c0));
        out = addSeries(c, makeConstSeries(c, f0, L), intPart);
        return true;
    }
    if (fn == "dilog" || fn == "Li2" || fn == "polylog2") {
        if (isZeroCoeff(c, c0)) {
            Laurent sum = makeConstSeries(c, c.zero(), L);
            Laurent upow = u;
            for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                const Expr coef = c.number(
                    Rational(BigInt(1), BigInt(k) * BigInt(k)));
                sum = addSeries(c, sum, scaleSeries(c, upow, coef));
                if (k + 1 <= L)
                    upow = mulSeries(c, upow, u);
            }
            out = sum;
            return true;
        }
        if (isZeroCoeff(c, c.add({c0, c.number(keel::i64{-1})})))
            return false;
        const Laurent oneMinusA = addSeries(
            c, makeConstSeries(c, c.one(), L),
            scaleSeries(c, arg, c.number(keel::i64{-1})));
        Laurent log1mA, invA, intPart;
        if (!evalFuncSeries(c, "log", oneMinusA, log1mA, positiveT) ||
            !invSeries(c, arg, invA))
            return false;
        const Laurent dA = diffSeries(c, arg);
        const Laurent deriv = scaleSeries(
            c, mulSeries(c, mulSeries(c, log1mA, invA), dA),
            c.number(keel::i64{-1}));
        if (!integrateSeriesZeroConst(c, deriv, intPart))
            return false;
        const Expr f0 = foldConst(c, c.func("dilog", c0));
        out = addSeries(c, makeConstSeries(c, f0, L), intPart);
        return true;
    }
    if (fn == "factorial") {
        const Laurent argPlus1 =
            addSeries(c, arg, makeConstSeries(c, c.one(), L));
        return evalFuncSeries(c, "gamma", argPlus1, out, positiveT);
    }
    if (fn == "gamma" || fn == "lgamma" || fn == "loggamma" ||
        fn == "digamma" || fn == "psi" || fn == "trigamma") {
        keel::i64 m = 0;
        if (!c0.is_null() && c.kind(c0) == NodeKind::Number &&
            c.number_value(c0).den() == BigInt(1) &&
            detail::fits_i64_into(c.number_value(c0).num(), m) && m >= -12 && m <= 12) {
            const Expr eg = c.symbol("euler_gamma");
            const Expr pi2 = c.pow(c.symbol("pi"), c.number(keel::i64{2}));
            const Expr pi2Over6 = c.mul(
                {c.number(Rational(keel::i64{1}, BigInt(6))), pi2});
            const Expr pi2Over12 = c.mul(
                {c.number(Rational(keel::i64{1}, BigInt(12))), pi2});

            auto buildLgamma1PlusU = [&](Laurent &lgOut) {
                const keel::i32 degCap = keel::min(L, 2);
                Laurent uCap = u;
                uCap.maxDeg = keel::min(uCap.maxDeg, degCap);
                normalizeSeries(c, uCap);
                const Laurent u2Cap = mulSeries(c, uCap, uCap);
                lgOut = addSeries(
                    c, scaleSeries(c, uCap, c.neg(eg)),
                    scaleSeries(c, u2Cap, pi2Over12));
            };
            auto buildDigamma1PlusU = [&](Laurent &psiOut) {
                const keel::i32 degCap = keel::min(L, 1);
                Laurent uCap = u;
                uCap.maxDeg = keel::min(uCap.maxDeg, degCap);
                normalizeSeries(c, uCap);
                psiOut = addSeries(
                    c, makeConstSeries(c, c.neg(eg), degCap),
                    scaleSeries(c, uCap, pi2Over6));
            };

            if (m >= 1) {
                if (fn == "lgamma" || fn == "loggamma") {
                    Laurent acc;
                    buildLgamma1PlusU(acc);
                    for (keel::i64 k = 1; k < m; ++k) {
                        Laurent logK;
                        if (!evalFuncSeries(
                                c, "log",
                                addSeries(c, makeConstSeries(c, c.number(k), L), u),
                                logK, positiveT))
                            return false;
                        acc = addSeries(c, acc, logK);
                    }
                    out = acc;
                    return true;
                }
                if (fn == "gamma") {
                    Laurent lg1, acc;
                    buildLgamma1PlusU(lg1);
                    if (!evalFuncSeries(c, "exp", lg1, acc, positiveT))
                        return false;
                    for (keel::i64 k = 1; k < m; ++k) {
                        acc = mulSeries(
                            c, acc,
                            addSeries(c, makeConstSeries(c, c.number(k), L), u));
                    }
                    out = acc;
                    return true;
                }
                if (fn == "digamma" || fn == "psi") {
                    Laurent acc;
                    buildDigamma1PlusU(acc);
                    for (keel::i64 k = 1; k < m; ++k) {
                        Laurent invK;
                        if (!invSeries(
                                c,
                                addSeries(c, makeConstSeries(c, c.number(k), L), u),
                                invK))
                            return false;
                        acc = addSeries(c, acc, invK);
                    }
                    out = acc;
                    return true;
                }
                // trigamma at m >= 1: pi^2/6 - sum_{k=1}^{m-1} (k + u)^(-2) + O(u)
                Laurent acc = makeConstSeries(c, pi2Over6, keel::min(L, 0));
                for (keel::i64 k = 1; k < m; ++k) {
                    Laurent invK;
                    if (!invSeries(
                            c,
                            addSeries(c, makeConstSeries(c, c.number(k), L), u),
                            invK))
                        return false;
                    const Laurent invK2 = mulSeries(c, invK, invK);
                    acc = addSeries(
                        c, acc,
                        scaleSeries(c, invK2, c.number(keel::i64{-1})));
                }
                out = acc;
                return true;
            }

            // Non-positive integer pole m = -n <= 0
            if (fn == "lgamma" || fn == "loggamma" || u.coeffs.empty())
                return false;
            const keel::i64 n = -m;
            if (fn == "gamma") {
                Laurent lg1, g1;
                buildLgamma1PlusU(lg1);
                if (!evalFuncSeries(c, "exp", lg1, g1, positiveT))
                    return false;
                Laurent den = u;
                for (keel::i64 k = 1; k <= n; ++k) {
                    den = mulSeries(
                        c, den,
                        addSeries(c, makeConstSeries(c, c.number(-k), L), u));
                }
                Laurent invDen;
                if (!invSeries(c, den, invDen))
                    return false;
                out = mulSeries(c, g1, invDen);
                return true;
            }
            if (fn == "digamma" || fn == "psi") {
                Laurent acc;
                buildDigamma1PlusU(acc);
                for (keel::i64 k = 0; k <= n; ++k) {
                    Laurent step =
                        k == 0 ? u
                               : addSeries(c, makeConstSeries(c, c.number(-k), L),
                                           u);
                    Laurent invStep;
                    if (!invSeries(c, step, invStep))
                        return false;
                    acc = addSeries(
                        c, acc,
                        scaleSeries(c, invStep, c.number(keel::i64{-1})));
                }
                out = acc;
                return true;
            }
            // trigamma at m = -n <= 0: pi^2/6 + sum_{k=0}^n (u - k)^(-2) + O(u)
            Laurent acc = makeConstSeries(c, pi2Over6, keel::min(L, 0));
            for (keel::i64 k = 0; k <= n; ++k) {
                Laurent step =
                    k == 0 ? u
                           : addSeries(c, makeConstSeries(c, c.number(-k), L), u);
                Laurent invStep;
                if (!invSeries(c, step, invStep))
                    return false;
                acc = addSeries(c, acc, mulSeries(c, invStep, invStep));
            }
            out = acc;
            return true;
        }
    }

    if (fn == "zeta" || fn == "dirichletEta") {
        if (c0 == c.one()) {
            const Expr eg = c.symbol("euler_gamma");
            if (fn == "zeta") {
                if (u.coeffs.empty())
                    return false;
                Laurent invU;
                if (!invSeries(c, u, invU))
                    return false;
                out = addSeries(
                    c, invU, makeConstSeries(c, eg, keel::min(L, 0)));
                return true;
            }
            // dirichletEta(1 + u) = (1 - 2^(-u)) * zeta(1 + u)
            // = log(2) + (euler_gamma * log(2) - 1/2 * log(2)^2) * u + O(u^2)
            const Expr log2 = c.func("log", c.number(keel::i64{2}));
            const keel::i32 degCap = keel::min(L, 1);
            Laurent uCap = u;
            uCap.maxDeg = keel::min(uCap.maxDeg, degCap);
            normalizeSeries(c, uCap);
            const Expr c1 = c.add({
                c.mul({eg, log2}),
                c.mul({c.number(Rational(-1, BigInt(2))),
                       c.pow(log2, c.number(2))})});
            out = addSeries(
                c, makeConstSeries(c, log2, degCap),
                scaleSeries(c, uCap, c1));
            return true;
        }
    }

    if (fn == "ellipticK" || fn == "ellipticE") {
        if (isZeroCoeff(c, c0)) {
            const Expr halfPi = c.mul(
                {c.number(Rational(keel::i64{1}, BigInt(2))), c.symbol("pi")});
            Laurent sum = makeConstSeries(c, halfPi, L);
            Laurent upow = u;
            Rational dblFactRatio(1);
            for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                dblFactRatio = dblFactRatio *
                               Rational(BigInt(2 * k - 1), BigInt(2 * k));
                Rational rCoef = dblFactRatio * dblFactRatio;
                if (fn == "ellipticE") {
                    rCoef = rCoef * Rational(BigInt(1), BigInt(1 - 2 * k));
                }
                const Expr coef = c.mul({c.number(rCoef), halfPi});
                sum = addSeries(c, sum, scaleSeries(c, upow, coef));
                if (k + 1 <= L)
                    upow = mulSeries(c, upow, u);
            }
            out = sum;
            return true;
        }
    }

    if (fn == "airyAi" || fn == "airyBi" || fn == "airyAiPrime" ||
        fn == "airyBiPrime" || fn == "ellipticK" || fn == "ellipticE") {
        keel::Array<Expr> mac(L + 1, c.zero());
        const Expr tSym = c.symbol("$t_series");
        Expr cur = c.func(fn, tSym);
        BigInt fact(1);
        for (keel::i32 k = 0; k <= L; ++k) {
            if (k > 0) {
                cur = c.diff(cur, tSym);
                if (cur.is_null())
                    return false;
                fact = fact * BigInt(keel::as<keel::i64>(k));
            }
            const Expr valAtC0 = foldConst(c, c.subs(cur, tSym, c0));
            if (valAtC0.is_null())
                return false;
            mac[keel::as<keel::usize>(k)] = foldConst(
                c, c.mul({valAtC0, c.number(Rational(BigInt(1), fact))}));
        }
        Laurent sum = makeConstSeries(c, mac[0], L);
        Laurent upow = u;
        for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
            if (!c.is_zero(mac[keel::as<keel::usize>(k)])) {
                sum = addSeries(
                    c, sum, scaleSeries(c, upow, mac[keel::as<keel::usize>(k)]));
            }
            if (k + 1 <= L)
                upow = mulSeries(c, upow, u);
        }
        out = sum;
        return true;
    }

    return false;
}

bool computeLaurent(Ctx &c, Expr e, Expr var, Expr x0, keel::i32 maxDeg,
                    Budget *budget, Laurent &out, bool positiveT = false)
{
    if (!checkSeriesBudget(c, budget))
        return false;
    if (!mentionsSymbol(c, e, var)) {
        out = makeConstSeries(c, e, maxDeg);
        return true;
    }
    if (e == var) {
        // var = x0 + 1*t
        Laurent cPart = makeConstSeries(c, x0, maxDeg);
        Laurent tPart;
        tPart.val = 1;
        tPart.maxDeg = maxDeg;
        if (maxDeg >= 1)
            tPart.coeffs.push_back(c.one());
        normalizeSeries(c, tPart);
        out = addSeries(c, cPart, tPart);
        return true;
    }

    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        out = makeConstSeries(c, e, maxDeg);
        return true;
    case NodeKind::Add: {
        Laurent acc = makeConstSeries(c, c.zero(), maxDeg);
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            Laurent term;
            if (!computeLaurent(c, c.child(e, i), var, x0, maxDeg, budget, term,
                                positiveT))
                return false;
            acc = addSeries(c, acc, term);
        }
        out = acc;
        return true;
    }
    case NodeKind::Mul: {
        Laurent acc = makeConstSeries(c, c.one(), maxDeg);
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            Laurent factor;
            if (!computeLaurent(c, c.child(e, i), var, x0, maxDeg, budget, factor,
                                positiveT))
                return false;
            acc = mulSeries(c, acc, factor);
        }
        out = acc;
        return true;
    }
    case NodeKind::Pow: {
        const Expr baseExpr = c.child(e, 0);
        const Expr expExpr = c.child(e, 1);
        if (!mentionsSymbol(c, expExpr, var)) {
            const Expr foldedExp = foldConst(c, expExpr);
            if (!foldedExp.is_null() && c.kind(foldedExp) == NodeKind::Number) {
                Laurent bSeries;
                if (!computeLaurent(c, baseExpr, var, x0, maxDeg, budget, bSeries,
                                    positiveT))
                    return false;
                return powRatSeries(c, bSeries, c.number_value(foldedExp), maxDeg,
                                    out);
            }
        }
        // General power b(x)^e(x) = exp(e(x) * log(b(x)))
        Laurent bSeries, logB, eSeries;
        if (!computeLaurent(c, baseExpr, var, x0, maxDeg, budget, bSeries,
                            positiveT) ||
            !evalFuncSeries(c, "log", bSeries, logB, positiveT) ||
            !computeLaurent(c, expExpr, var, x0, maxDeg, budget, eSeries,
                            positiveT))
            return false;
        return evalFuncSeries(c, "exp", mulSeries(c, eSeries, logB), out,
                              positiveT);
    }
    case NodeKind::Func: {
        if (c.child_count(e) == 3 || c.child_count(e) == 4) {
            const keel::StringRef fn = c.func_name(e);
            const Expr expd = c.simplify(e);
            if (!expd.is_null() && !(expd == e)) {
                return computeLaurent(c, expd, var, x0, maxDeg, budget, out,
                                      positiveT);
            }
            if ((c.child_count(e) == 3 && fn == "hypergeom1F1") ||
                (c.child_count(e) == 4 && fn == "hypergeom2F1")) {
                const keel::usize nArgs = c.child_count(e);
                for (keel::usize i = 0; i + 1 < nArgs; ++i) {
                    if (mentionsSymbol(c, c.child(e, i), var))
                        return false;
                }
                const Expr zExpr = c.child(e, nArgs - 1);
                Laurent argSeries;
                if (!computeLaurent(c, zExpr, var, x0, maxDeg, budget,
                                    argSeries, positiveT) ||
                    argSeries.val < 0)
                    return false;
                const Expr c0 =
                    (argSeries.val == 0 && !argSeries.coeffs.empty())
                        ? argSeries.coeffs[0]
                        : c.zero();
                const keel::i32 L = keel::as<keel::i32>(argSeries.coeffs.size()) - 1;
                Laurent u = argSeries;
                if (u.val == 0 && !u.coeffs.empty())
                    u.coeffs[0] = c.zero();
                if (isZeroCoeff(c, c0)) {
                    Laurent sum = makeConstSeries(c, c.one(), L);
                    Laurent upow = u;
                    Expr ck = c.one();
                    for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                        const Expr km1 = c.number(k - 1);
                        const Expr bStep = foldConst(
                            c, c.add({c.child(e, nArgs - 2), km1}));
                        if (isZeroCoeff(c, bStep))
                            return false;
                        Expr numStep = foldConst(c, c.add({c.child(e, 0), km1}));
                        if (nArgs == 4) {
                            numStep = foldConst(
                                c, c.mul({numStep,
                                          c.add({c.child(e, 1), km1})}));
                        }
                        ck = foldConst(
                            c, c.mul({ck, numStep,
                                      c.pow(c.mul({bStep, c.number(k)}),
                                            c.number(keel::i64{-1}))}));
                        if (!c.is_zero(ck)) {
                            sum = addSeries(c, sum, scaleSeries(c, upow, ck));
                        }
                        if (k + 1 <= L)
                            upow = mulSeries(c, upow, u);
                    }
                    out = sum;
                    return true;
                }
                keel::Array<Expr> mac(L + 1,
                                      c.zero());
                const Expr tSym = c.symbol("$t_series");
                keel::Array<Expr> fnArgs;
                for (keel::usize i = 0; i + 1 < nArgs; ++i)
                    fnArgs.push_back(c.child(e, i));
                fnArgs.push_back(tSym);
                Expr cur = c.func(fn, fnArgs);
                BigInt fact(1);
                for (keel::i32 k = 0; k <= L; ++k) {
                    if (k > 0) {
                        cur = c.diff(cur, tSym);
                        if (cur.is_null())
                            return false;
                        fact = fact * BigInt(keel::as<keel::i64>(k));
                    }
                    const Expr valAtC0 = foldConst(c, c.subs(cur, tSym, c0));
                    if (valAtC0.is_null())
                        return false;
                    mac[keel::as<keel::usize>(k)] = foldConst(
                        c, c.mul({valAtC0,
                                  c.number(Rational(BigInt(1), fact))}));
                }
                Laurent sum = makeConstSeries(c, mac[0], L);
                Laurent upow = u;
                for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                    if (!c.is_zero(mac[keel::as<keel::usize>(k)])) {
                        sum = addSeries(
                            c, sum,
                            scaleSeries(c, upow,
                                        mac[keel::as<keel::usize>(k)]));
                    }
                    if (k + 1 <= L)
                        upow = mulSeries(c, upow, u);
                }
                out = sum;
                return true;
            }
            return false;
        }
        if (c.child_count(e) == 2) {
            const keel::StringRef fn = c.func_name(e);
            const Expr ord = c.child(e, 0);
            const Expr uExpr = c.child(e, 1);
            if (fn == "legendreP" || fn == "chebyshevT" ||
                fn == "chebyshevU" || fn == "hermiteH" || fn == "laguerreL" ||
                fn == "ellipticPi" || fn == "bernoulliB" || fn == "eulerE" ||
                fn == "polylog" || fn == "pochhammer" || fn == "beta" ||
                fn == "igamma" || fn == "gammainc" || fn == "hypergeom0F1") {
                const Expr expd = c.simplify(e);
                if (!expd.is_null() && !(expd == e)) {
                    return computeLaurent(c, expd, var, x0, maxDeg, budget,
                                          out, positiveT);
                }
            }
            if ((fn == "ellipticF" || fn == "ellipticEInc" ||
                 fn == "ellipticE") &&
                !mentionsSymbol(c, uExpr, var)) {
                Laurent phiSeries;
                if (!computeLaurent(c, ord, var, x0, maxDeg, budget, phiSeries,
                                    positiveT) ||
                    phiSeries.val < 0)
                    return false;
                const keel::i32 L = maxDeg;
                const Expr phi0 =
                    (phiSeries.val == 0 && !phiSeries.coeffs.empty())
                        ? phiSeries.coeffs[0]
                        : c.zero();
                Laurent sinPhi, factor, intPart;
                if (!evalFuncSeries(c, "sin", phiSeries, sinPhi, positiveT))
                    return false;
                const Laurent sin2Phi = mulSeries(c, sinPhi, sinPhi);
                const Laurent oneMinusMSin2 = addSeries(
                    c, makeConstSeries(c, c.one(), L),
                    scaleSeries(c, sin2Phi, c.neg(uExpr)));
                const Rational expRat(
                    fn == "ellipticF" ? keel::i64{-1} : keel::i64{1},
                    BigInt(2));
                if (!powRatSeries(c, oneMinusMSin2, expRat, L, factor))
                    return false;
                const Laurent dPhi = diffSeries(c, phiSeries);
                if (!integrateSeriesZeroConst(c, mulSeries(c, dPhi, factor),
                                              intPart))
                    return false;
                const keel::StringRef canonFn =
                    (fn == "ellipticE") ? keel::StringRef("ellipticEInc") : fn;
                const Expr f0 =
                    foldConst(c, c.simplify(c.func(canonFn, phi0, uExpr)));
                out = addSeries(c, makeConstSeries(c, f0, L), intPart);
                return true;
            }
            if (fn == "ellipticPi") {
                Laurent nSeries, mSeries;
                if (computeLaurent(c, ord, var, x0, maxDeg, budget, nSeries,
                                   positiveT) &&
                    computeLaurent(c, uExpr, var, x0, maxDeg, budget, mSeries,
                                   positiveT) &&
                    nSeries.val >= 0 && mSeries.val >= 0) {
                    const Expr n0 =
                        (nSeries.val == 0 && !nSeries.coeffs.empty())
                            ? nSeries.coeffs[0]
                            : c.zero();
                    const Expr m0 =
                        (mSeries.val == 0 && !mSeries.coeffs.empty())
                            ? mSeries.coeffs[0]
                            : c.zero();
                    if (isZeroCoeff(c, n0) && isZeroCoeff(c, m0)) {
                        const keel::i32 L = maxDeg;
                        keel::Array<Rational> df(L + 1,
                                                 Rational(1));
                        for (keel::i32 k = 1; k <= L; ++k) {
                            df[keel::as<keel::usize>(k)] =
                                df[keel::as<keel::usize>(k - 1)] *
                                Rational(BigInt(2 * k - 1), BigInt(2 * k));
                        }
                        keel::Array<Laurent> nPows(
                            L + 1);
                        keel::Array<Laurent> mPows(
                            L + 1);
                        nPows[0] = makeConstSeries(c, c.one(), L);
                        mPows[0] = makeConstSeries(c, c.one(), L);
                        for (keel::i32 k = 1; k <= L; ++k) {
                            nPows[keel::as<keel::usize>(k)] = mulSeries(
                                c, nPows[keel::as<keel::usize>(k - 1)],
                                nSeries);
                            mPows[keel::as<keel::usize>(k)] = mulSeries(
                                c, mPows[keel::as<keel::usize>(k - 1)],
                                mSeries);
                        }
                        const Expr halfPi = c.mul(
                            {c.number(Rational(keel::i64{1}, BigInt(2))),
                             c.symbol("pi")});
                        Laurent sum = makeConstSeries(c, c.zero(), L);
                        for (keel::i32 r = 0; r <= L; ++r) {
                            for (keel::i32 k = 0; k <= r; ++k) {
                                const Rational rCoef =
                                    df[keel::as<keel::usize>(r)] *
                                    df[keel::as<keel::usize>(k)];
                                const Expr coef =
                                    c.mul({c.number(rCoef), halfPi});
                                const Laurent term = mulSeries(
                                    c,
                                    nPows[keel::as<keel::usize>(r - k)],
                                    mPows[keel::as<keel::usize>(k)]);
                                sum = addSeries(c, sum,
                                                scaleSeries(c, term, coef));
                            }
                        }
                        out = sum;
                        return true;
                    }
                }
            }
            Laurent argSeries;
            if (!computeLaurent(c, uExpr, var, x0, maxDeg, budget, argSeries,
                                positiveT))
                return false;
            if (argSeries.val < 0)
                return false;
            const Expr c0 =
                (argSeries.val == 0 && !argSeries.coeffs.empty())
                    ? argSeries.coeffs[0]
                    : c.zero();
            if ((fn == "besselj" || fn == "besseli") && isZeroCoeff(c, c0) &&
                c.kind(ord) == NodeKind::Number) {
                const Rational &rn = c.number_value(ord);
                keel::i64 n = 0;
                if (rn.den() == BigInt(1) && detail::fits_i64_into(rn.num(), n) &&
                    keel::abs(n) <= 32) {
                    Expr signMul = c.one();
                    if (n < 0) {
                        n = -n;
                        if (fn == "besselj" && (n % 2 != 0))
                            signMul = c.number(keel::i64{-1});
                    }
                    const keel::i32 L =
                        keel::as<keel::i32>(argSeries.coeffs.size()) - 1;
                    Laurent u = argSeries;
                    if (u.val == 0 && !u.coeffs.empty())
                        u.coeffs[0] = c.zero();
                    keel::Array<Expr> mac(L + 1,
                                          c.zero());
                    for (keel::i64 k = 0; 2 * k + n <= L; ++k) {
                        const keel::usize deg =
                            keel::as<keel::usize>(2 * k + n);
                        BigInt kFact(1);
                        for (keel::i64 j = 2; j <= k; ++j)
                            kFact = kFact * BigInt(j);
                        BigInt nkFact(1);
                        for (keel::i64 j = 2; j <= n + k; ++j)
                            nkFact = nkFact * BigInt(j);
                        const BigInt twoPow =
                            BigInt::pow_u64(BigInt(2), deg);
                        BigInt num(1);
                        if (fn == "besselj" && (k % 2 != 0))
                            num = BigInt(-1);
                        mac[deg] = c.mul({
                            signMul,
                            c.number(Rational(num, kFact * nkFact * twoPow))});
                    }
                    Laurent sum = makeConstSeries(c, mac[0], L);
                    Laurent upow = u;
                    for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                        if (!c.is_zero(mac[keel::as<keel::usize>(k)])) {
                            sum = addSeries(
                                c, sum,
                                scaleSeries(c, upow,
                                            mac[keel::as<keel::usize>(k)]));
                        }
                        if (k + 1 <= L)
                            upow = mulSeries(c, upow, u);
                    }
                    out = sum;
                    return true;
                }
            }
            if (fn == "polylog" && isZeroCoeff(c, c0) &&
                !mentionsSymbol(c, ord, var)) {
                const keel::i32 L = keel::as<keel::i32>(argSeries.coeffs.size()) - 1;
                Laurent u = argSeries;
                if (u.val == 0 && !u.coeffs.empty())
                    u.coeffs[0] = c.zero();
                Laurent sum = makeConstSeries(c, c.zero(), L);
                Laurent upow = u;
                for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                    const Expr coef =
                        foldConst(c, c.pow(c.number(k), c.neg(ord)));
                    sum = addSeries(c, sum, scaleSeries(c, upow, coef));
                    if (k + 1 <= L)
                        upow = mulSeries(c, upow, u);
                }
                out = sum;
                return true;
            }
            if (fn == "hypergeom0F1" && isZeroCoeff(c, c0) &&
                !mentionsSymbol(c, ord, var)) {
                const keel::i32 L = keel::as<keel::i32>(argSeries.coeffs.size()) - 1;
                Laurent u = argSeries;
                if (u.val == 0 && !u.coeffs.empty())
                    u.coeffs[0] = c.zero();
                Laurent sum = makeConstSeries(c, c.one(), L);
                Laurent upow = u;
                Expr ck = c.one();
                for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                    const Expr bStep =
                        foldConst(c, c.add({ord, c.number(k - 1)}));
                    if (isZeroCoeff(c, bStep))
                        return false;
                    ck = foldConst(
                        c, c.mul({ck, c.pow(c.mul({bStep, c.number(k)}),
                                            c.number(keel::i64{-1}))}));
                    if (!c.is_zero(ck)) {
                        sum = addSeries(c, sum, scaleSeries(c, upow, ck));
                    }
                    if (k + 1 <= L)
                        upow = mulSeries(c, upow, u);
                }
                out = sum;
                return true;
            }
            if (!isZeroCoeff(c, c0)) {
                const keel::i32 L = keel::as<keel::i32>(argSeries.coeffs.size()) - 1;
                Laurent u = argSeries;
                if (u.val == 0 && !u.coeffs.empty())
                    u.coeffs[0] = c.zero();
                keel::Array<Expr> mac(L + 1,
                                      c.zero());
                const Expr tSym = c.symbol("$t_series");
                Expr cur = c.func(fn, ord, tSym);
                BigInt fact(1);
                for (keel::i32 k = 0; k <= L; ++k) {
                    if (k > 0) {
                        cur = c.diff(cur, tSym);
                        if (cur.is_null())
                            return false;
                        fact = fact * BigInt(keel::as<keel::i64>(k));
                    }
                    const Expr valAtC0 = foldConst(c, c.subs(cur, tSym, c0));
                    if (valAtC0.is_null())
                        return false;
                    mac[keel::as<keel::usize>(k)] = foldConst(
                        c, c.mul({valAtC0,
                                  c.number(Rational(BigInt(1), fact))}));
                }
                Laurent sum = makeConstSeries(c, mac[0], L);
                Laurent upow = u;
                for (keel::i32 k = 1; k <= L && !upow.coeffs.empty(); ++k) {
                    if (!c.is_zero(mac[keel::as<keel::usize>(k)])) {
                        sum = addSeries(
                            c, sum,
                            scaleSeries(c, upow,
                                        mac[keel::as<keel::usize>(k)]));
                    }
                    if (k + 1 <= L)
                        upow = mulSeries(c, upow, u);
                }
                out = sum;
                return true;
            }
            return false;
        }
        if (c.child_count(e) != 1)
            return false;
        Laurent argSeries;
        if (!computeLaurent(c, c.child(e, 0), var, x0, maxDeg, budget, argSeries,
                            positiveT))
            return false;
        return evalFuncSeries(c, c.func_name(e), argSeries, out, positiveT);
    }
    }
    return false;
}

Expr renderSeries(Ctx &c, const Laurent &s, Expr var, Expr x0, keel::i32 order)
{
    const Expr dx = c.is_zero(x0) ? var : c.add({var, c.neg(x0)});
    keel::Array<Expr> terms;
    for (keel::usize i = 0; i < s.coeffs.size(); ++i) {
        const keel::i32 deg = s.val + keel::as<keel::i32>(i);
        if (deg > order)
            break;
        const Expr &coef = s.coeffs[i];
        if (isZeroCoeff(c, coef))
            continue;
        if (deg == 0) {
            terms.push_back(coef);
        } else if (deg == 1) {
            terms.push_back(c.mul({coef, dx}));
        } else {
            terms.push_back(
                c.mul({coef, c.pow(dx, c.number(keel::as<keel::i64>(deg)))}));
        }
    }
    return terms.empty() ? c.zero() : c.add(terms);
}

// Fallback iterated differentiation Taylor builder: sum_{k=0}^{order} f^(k)(x0)/k! (x - x0)^k.
Expr taylorByDiffFallback(Ctx &c, Expr f, Expr var, Expr x0, keel::i32 order,
                          Budget *budget)
{
    const Expr dx = c.is_zero(x0) ? var : c.add({var, c.neg(x0)});
    keel::Array<Expr> terms;
    Expr cur = f;
    BigInt fact(1);
    for (keel::i32 k = 0; k <= order; ++k) {
        if (!checkSeriesBudget(c, budget))
            return Expr();
        if (k > 0) {
            cur = c.diff(cur, var);
            if (cur.is_null())
                return Expr();
            fact = fact * BigInt(k);
        }
        const Expr atX0 = safeSubsAndFold(c, cur, var, x0);
        if (atX0.is_null())
            return Expr();
        if (!isZeroCoeff(c, atX0)) {
            const Expr coef = foldConst(
                c, c.mul({c.number(Rational(BigInt(1), fact)), atX0}));
            if (k == 0)
                terms.push_back(coef);
            else if (k == 1)
                terms.push_back(c.mul({coef, dx}));
            else
                terms.push_back(
                    c.mul({coef, c.pow(dx, c.number(keel::as<keel::i64>(k)))}));
        }
    }
    return terms.empty() ? c.zero() : c.add(terms);
}

} // namespace

Result<Expr> taylor(Ctx &c, Expr f, Expr var, Expr x0, keel::i32 order, Budget *budget)
{
    const Expr res_expr = [&]() -> Expr {
    if (f.is_null() || var.is_null() || x0.is_null() || order < 0)
        return Expr();
    // Try Laurent expansion with cushion +8 (and retry +16 if deep cancellation
    // reduced reliable degree below `order`).
    for (keel::i32 pad : {8, 16}) {
        Laurent s;
        if (computeLaurent(c, f, var, x0, order + pad, budget, s)) {
            if (!s.coeffs.empty() && s.val < 0)
                return Expr(); // pole at x0: no Taylor expansion
            if (s.maxDeg >= order)
                return renderSeries(c, s, var, x0, order);
        }
        if (budget && !budget->is_ok())
            return Expr();
    }
    return taylorByDiffFallback(c, f, var, x0, order, budget);
    }();
    if (res_expr.is_null()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        return Error{ErrorCode::InvalidArgument};
    }
    return res_expr;
}

Result<Expr> laurent(Ctx &c, Expr f, Expr var, Expr x0, keel::i32 order, Budget *budget)
{
    const Expr res_expr = [&]() -> Expr {
    if (f.is_null() || var.is_null() || x0.is_null())
        return Expr();
    for (keel::i32 pad : {8, 16}) {
        Laurent s;
        if (computeLaurent(c, f, var, x0, order + pad, budget, s) &&
            s.maxDeg >= order) {
            return renderSeries(c, s, var, x0, order);
        }
        if (budget && !budget->is_ok())
            return Expr();
    }
    return Expr();
    }();
    if (res_expr.is_null()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        return Error{ErrorCode::InvalidArgument};
    }
    return res_expr;
}

namespace {

// Combine linear combinations sum_i r_i * log(u_i) (r_i in Q) inside Add nodes
// into (1/q) * log(prod_i u_i^(q * r_i)), canceling inf - inf log poles.
Expr combineLogsForLimit(Ctx &c, Expr e)
{
    if (e.is_null())
        return Expr();
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        keel::Array<Expr> args;
        args.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            args.push_back(combineLogsForLimit(c, c.child(e, i)));
        return c.func(c.func_name(e), args);
    }
    case NodeKind::Pow:
        return c.pow(combineLogsForLimit(c, c.child(e, 0)),
                     combineLogsForLimit(c, c.child(e, 1)));
    case NodeKind::Mul: {
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            ch.push_back(combineLogsForLimit(c, c.child(e, i)));
        return c.mul(ch);
    }
    case NodeKind::Add: {
        keel::Array<Expr> otherTerms;
        keel::Array<keel::Pair<Rational, Expr>> logTerms;
        auto matchRatLog = [&](Expr t, Rational &rOut, Expr &uOut) -> bool {
            if (c.kind(t) == NodeKind::Func && c.child_count(t) == 1 &&
                c.func_name(t) == "log") {
                rOut = Rational(keel::i64{1});
                uOut = c.child(t, 0);
                return true;
            }
            if (c.kind(t) == NodeKind::Mul && c.child_count(t) == 2 &&
                c.kind(c.child(t, 0)) == NodeKind::Number &&
                c.kind(c.child(t, 1)) == NodeKind::Func &&
                c.child_count(c.child(t, 1)) == 1 &&
                c.func_name(c.child(t, 1)) == "log") {
                rOut = c.number_value(c.child(t, 0));
                uOut = c.child(c.child(t, 1), 0);
                return true;
            }
            return false;
        };
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr ti = combineLogsForLimit(c, c.child(e, i));
            Rational r;
            Expr u;
            if (matchRatLog(ti, r, u))
                logTerms.push_back({r, u});
            else
                otherTerms.push_back(ti);
        }
        if (logTerms.size() >= 2) {
            BigInt qLcm(1);
            for (const auto &kv : logTerms) {
                const BigInt g = BigInt::gcd(qLcm, kv.first.den());
                qLcm = (qLcm / g) * kv.first.den();
            }
            keel::Array<Expr> prodFactors;
            prodFactors.reserve(logTerms.size());
            bool canCombine = true;
            for (const auto &kv : logTerms) {
                const BigInt m = kv.first.num() * (qLcm / kv.first.den());
                if (m.signum() < 0 && c.is_zero(kv.second)) {
                    canCombine = false;
                    break;
                }
                prodFactors.push_back(
                    c.pow(kv.second, c.number(Rational(m, BigInt(1)))));
            }
            if (canCombine) {
                const Expr combinedLog = c.mul(
                    {c.number(Rational(BigInt(1), qLcm)),
                     c.func("log", c.mul(prodFactors))});
                otherTerms.push_back(combinedLog);
            } else {
                for (const auto &kv : logTerms)
                    otherTerms.push_back(
                        c.mul({c.number(kv.first), c.func("log", kv.second)}));
            }
        } else {
            for (const auto &kv : logTerms)
                otherTerms.push_back(
                    c.mul({c.number(kv.first), c.func("log", kv.second)}));
        }
        return otherTerms.empty() ? c.zero() : c.add(otherTerms);
    }
    }
    return e;
}

bool isBoundedOscillatoryFactor(const Ctx &c, Expr f)
{
    if (c.kind(f) == NodeKind::Func) {
        const keel::StringRef fn = c.func_name(f);
        return fn == "sin" || fn == "cos";
    }
    if (c.kind(f) == NodeKind::Pow &&
        c.kind(c.child(f, 0)) == NodeKind::Func &&
        c.kind(c.child(f, 1)) == NodeKind::Number &&
        c.number_value(c.child(f, 1)).signum() > 0) {
        const keel::StringRef fn = c.func_name(c.child(f, 0));
        return fn == "sin" || fn == "cos";
    }
    return false;
}

LimitResult limitDepth(Ctx &c, Expr f, Expr var, Expr x0, Budget *budget,
                       keel::i32 depth, bool positiveT = false)
{
    LimitResult out;
    if (!checkSeriesBudget(c, budget)) {
        out.reason.assign(budget->status() == BudgetStatus::StepExhausted
                              ? "step budget exhausted"
                              : "arena byte budget exhausted");
        return out;
    }
    if (depth > 6) {
        out.reason.assign("maximum L'Hopital depth exceeded");
        return out;
    }

    // 1. Truncated Laurent series around t = var - x0.
    for (keel::i32 pad : {8, 16}) {
        Laurent s;
        if (computeLaurent(c, f, var, x0, pad, budget, s, positiveT)) {
            if (!s.coeffs.empty() && s.val < 0) {
                out.status = LimitResult::Status::Divergent;
                out.pole_order = -s.val;
                out.reason.assign("pole at limit point");
                return out;
            }
            if (s.maxDeg >= 0) {
                out.status = LimitResult::Status::Proved;
                out.value = coeffAt(c, s, 0);
                return out;
            }
        }
        if (budget && !budget->is_ok()) {
            out.reason.assign(budget->status() == BudgetStatus::StepExhausted
                                  ? "step budget exhausted"
                                  : "arena byte budget exhausted");
            return out;
        }
    }

    // 2. Direct safe substitution when f is continuous at x0.
    const Expr direct = safeSubsAndFold(c, f, var, x0);
    if (!direct.is_null()) {
        out.status = LimitResult::Status::Proved;
        out.value = direct;
        return out;
    }

    // 2b. Direct singularity / asymptotic checks for Pow and Func(log/exp).
    if (c.kind(f) == NodeKind::Pow &&
        c.kind(c.child(f, 1)) == NodeKind::Number) {
        const Expr b = c.child(f, 0);
        const Rational &re = c.number_value(c.child(f, 1));
        const LimitResult bLim =
            limitDepth(c, b, var, x0, budget, depth + 1, positiveT);
        if (re.signum() < 0) {
            if (bLim.is_proved() && isZeroCoeff(c, bLim.value)) {
                out.status = LimitResult::Status::Divergent;
                out.pole_order = 1;
                out.reason.assign("algebraic pole at limit point");
                return out;
            }
            if (bLim.status == LimitResult::Status::Divergent) {
                out.status = LimitResult::Status::Proved;
                out.value = c.zero();
                return out;
            }
        } else if (re.signum() > 0 &&
                   bLim.status == LimitResult::Status::Divergent) {
            out.status = LimitResult::Status::Divergent;
            out.pole_order = 1;
            out.reason.assign("divergent power at limit point");
            return out;
        }
    }
    if (c.kind(f) == NodeKind::Func && c.child_count(f) == 1) {
        const keel::StringRef fn = c.func_name(f);
        const Expr arg = c.child(f, 0);
        if (fn == "log" || fn == "Ei" || fn == "Ci") {
            const LimitResult argLim =
                limitDepth(c, arg, var, x0, budget, depth + 1, positiveT);
            if ((argLim.is_proved() && isZeroCoeff(c, argLim.value)) ||
                (fn == "log" &&
                 argLim.status == LimitResult::Status::Divergent)) {
                out.status = LimitResult::Status::Divergent;
                out.pole_order = 1;
                out.reason.assign("logarithmic singularity at limit point");
                return out;
            }
        } else if (fn == "li") {
            const LimitResult argLim =
                limitDepth(c, arg, var, x0, budget, depth + 1, positiveT);
            if ((argLim.is_proved() &&
                 isZeroCoeff(
                     c, c.add({argLim.value, c.number(keel::i64{-1})}))) ||
                argLim.status == LimitResult::Status::Divergent) {
                out.status = LimitResult::Status::Divergent;
                out.pole_order = 1;
                out.reason.assign("logarithmic integral singularity at limit point");
                return out;
            }
        } else if (fn == "dilog" || fn == "Li2" || fn == "polylog2") {
            const LimitResult argLim =
                limitDepth(c, arg, var, x0, budget, depth + 1, positiveT);
            if (argLim.status == LimitResult::Status::Divergent) {
                out.status = LimitResult::Status::Divergent;
                out.pole_order = 1;
                out.reason.assign("dilogarithmic singularity at limit point");
                return out;
            }
        }
        if ((fn == "exp" || fn == "Ei" || fn == "erfi") && positiveT) {
            Laurent argS;
            if (computeLaurent(c, arg, var, x0, 4, budget, argS, positiveT) &&
                !argS.coeffs.empty() && argS.val < 0) {
                const keel::i32 s = exprSign(c, argS.coeffs.front());
                if (s > 0 || (fn == "erfi" && s != 0)) {
                    out.status = LimitResult::Status::Divergent;
                    out.pole_order = -argS.val;
                    out.reason.assign("essential exponential growth at limit point");
                    return out;
                }
            }
        }
    }

    // 3. Decompose Mul into bounded oscillatory factors (squeeze theorem) or
    //    numerator / denominator / 0 * log(...) indeterminate forms (L'Hopital).
    if (c.kind(f) == NodeKind::Mul) {
        keel::Array<Expr> boundedFactors;
        keel::Array<Expr> nonBoundedFactors;
        for (keel::usize i = 0; i < c.child_count(f); ++i) {
            const Expr ch = c.child(f, i);
            if (isBoundedOscillatoryFactor(c, ch))
                boundedFactors.push_back(ch);
            else
                nonBoundedFactors.push_back(ch);
        }
        if (!boundedFactors.empty() && !nonBoundedFactors.empty()) {
            const LimitResult restLim = limitDepth(
                c, c.mul(nonBoundedFactors), var, x0, budget, depth + 1,
                positiveT);
            if (restLim.is_proved() && isZeroCoeff(c, restLim.value)) {
                out.status = LimitResult::Status::Proved;
                out.value = c.zero();
                return out;
            }
        }

        keel::Array<Expr> numFactors;
        keel::Array<Expr> denFactors;
        keel::Array<Expr> logFactors;
        keel::Array<keel::i64> logExps;
        for (keel::usize i = 0; i < c.child_count(f); ++i) {
            const Expr ch = c.child(f, i);
            if (c.kind(ch) == NodeKind::Pow &&
                c.kind(c.child(ch, 1)) == NodeKind::Number &&
                c.number_value(c.child(ch, 1)).signum() < 0) {
                denFactors.push_back(
                    c.pow(c.child(ch, 0), c.number(-c.number_value(c.child(ch, 1)))));
            } else if (c.kind(ch) == NodeKind::Func &&
                       c.child_count(ch) == 1 && c.func_name(ch) == "log" &&
                       safeSubsAndFold(c, ch, var, x0).is_null()) {
                logFactors.push_back(ch);
                logExps.push_back(1);
            } else if (c.kind(ch) == NodeKind::Pow &&
                       c.kind(c.child(ch, 0)) == NodeKind::Func &&
                       c.child_count(c.child(ch, 0)) == 1 &&
                       c.func_name(c.child(ch, 0)) == "log" &&
                       c.kind(c.child(ch, 1)) == NodeKind::Number &&
                       safeSubsAndFold(c, c.child(ch, 0), var, x0).is_null()) {
                const Rational &re = c.number_value(c.child(ch, 1));
                keel::i64 kExp = 0;
                if (re.den() == BigInt(1) && detail::fits_i64_into(re.num(), kExp) &&
                    kExp >= 1) {
                    logFactors.push_back(c.child(ch, 0));
                    logExps.push_back(kExp);
                } else {
                    numFactors.push_back(ch);
                }
            } else {
                numFactors.push_back(ch);
            }
        }
        // 0 * log(B)^k rewrite: A(x) * log(B(x))^k = log(B(x))^k / (1 / A(x))
        // -> L'Hopital derivative ratio is -k * A^2 * B' * log(B)^(k-1) / (A' * B).
        if (denFactors.empty() && logFactors.size() == 1 && !numFactors.empty()) {
            const Expr A = c.mul(numFactors);
            const Expr B = c.child(logFactors[0], 0);
            const keel::i64 kExp = logExps[0];
            const Expr aAt0 = safeSubsAndFold(c, A, var, x0);
            if (!aAt0.is_null() && isZeroCoeff(c, aAt0)) {
                const Expr dA = c.diff(A, var);
                const Expr dB = c.diff(B, var);
                if (!dA.is_null() && !dB.is_null() && !c.is_zero(dA)) {
                    const Expr logPowM1 =
                        (kExp == 1)
                            ? c.one()
                            : c.pow(logFactors[0], c.number(kExp - 1));
                    const Expr lhop = c.div(
                        c.neg(c.mul({c.number(kExp),
                                     c.pow(A, c.number(keel::i64{2})), dB,
                                     logPowM1})),
                        c.mul({dA, B}));
                    return limitDepth(c, lhop, var, x0, budget, depth + 1,
                                      positiveT);
                }
            } else if (!aAt0.is_null() && !isZeroCoeff(c, aAt0)) {
                const LimitResult logLim = limitDepth(
                    c, logFactors[0], var, x0, budget, depth + 1, positiveT);
                if (logLim.status == LimitResult::Status::Divergent)
                    return logLim;
            }
        }
        if (!denFactors.empty()) {
            for (keel::usize i = 0; i < logFactors.size(); ++i) {
                numFactors.push_back(
                    logExps[i] == 1
                        ? logFactors[i]
                        : c.pow(logFactors[i], c.number(logExps[i])));
            }
            const Expr N = numFactors.empty() ? c.one() : c.mul(numFactors);
            const Expr D = c.mul(denFactors);
            const Expr nAt0 = safeSubsAndFold(c, N, var, x0);
            const Expr dAt0 = safeSubsAndFold(c, D, var, x0);
            if (!dAt0.is_null() && isZeroCoeff(c, dAt0) && !nAt0.is_null() &&
                !isZeroCoeff(c, nAt0)) {
                out.status = LimitResult::Status::Divergent;
                out.pole_order = 1;
                out.reason.assign("non-zero numerator over zero denominator");
                return out;
            }
            const Expr dN = c.diff(N, var);
            const Expr dD = c.diff(D, var);
            if (!dN.is_null() && !dD.is_null() && !c.is_zero(dD)) {
                return limitDepth(c, c.div(dN, dD), var, x0, budget, depth + 1,
                                  positiveT);
            }
        }
    }

    // 4. Additive linearity fallback when every summand has a finite Proved
    //    limit, or when exactly one summand diverges and all others are finite.
    if (c.kind(f) == NodeKind::Add) {
        keel::Array<Expr> pieceVals;
        pieceVals.reserve(c.child_count(f));
        keel::usize divCount = 0;
        keel::usize unevalCount = 0;
        LimitResult firstDiv;
        for (keel::usize i = 0; i < c.child_count(f); ++i) {
            const LimitResult pi = limitDepth(
                c, c.child(f, i), var, x0, budget, depth + 1, positiveT);
            if (pi.is_proved()) {
                pieceVals.push_back(pi.value);
            } else if (pi.status == LimitResult::Status::Divergent) {
                ++divCount;
                if (divCount == 1)
                    firstDiv = pi;
            } else {
                ++unevalCount;
                break;
            }
        }
        if (divCount == 0 && unevalCount == 0) {
            out.status = LimitResult::Status::Proved;
            out.value = foldConst(c, c.add(pieceVals));
            return out;
        }
        if (divCount == 1 && unevalCount == 0)
            return firstDiv;
    }

    out.reason.assign("unable to determine limit");
    return out;
}

bool isSymbolicInfinity(const Ctx &c, Expr e, keel::i32 &dirOut)
{
    if (e.is_null())
        return false;
    if (c.kind(e) == NodeKind::Symbol) {
        const keel::StringRef nm = c.symbol_name(e);
        if (nm == "inf" || nm == "oo" || nm == "infinity") {
            dirOut = +1;
            return true;
        }
    }
    if (c.kind(e) == NodeKind::Mul && c.child_count(e) == 2 &&
        c.kind(c.child(e, 0)) == NodeKind::Number &&
        c.kind(c.child(e, 1)) == NodeKind::Symbol) {
        const keel::StringRef nm = c.symbol_name(c.child(e, 1));
        if (nm == "inf" || nm == "oo" || nm == "infinity") {
            const keel::i32 s = c.number_value(c.child(e, 0)).signum();
            if (s != 0) {
                dirOut = s > 0 ? +1 : -1;
                return true;
            }
        }
    }
    return false;
}

// Expand asymptotic dilog(u(t)) (for u(t) -> -infinity as t -> 0+) using
// Euler's inversion identity:
//   dilog(u) -> -dilog(1/u) - pi^2/6 - (1/2)*log(-u)^2,
// and split singular log(v(t)) (for v(t) ~ c0 * t^k with k != 0, c0 > 0) into:
//   log(v(t)) -> log(c0) + k*log(t) + log(v(t) / (c0 * t^k)),
// so canceling log(t) and log(t)^2 singularities cancel algebraically.
Expr expandAsymptoticLogsAndDilog(Ctx &c, Expr e, Expr tSym, Budget *budget,
                                  bool &changedOut)
{
    if (e.is_null() || !mentionsSymbol(c, e, tSym))
        return e;
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Pow:
        return c.pow(expandAsymptoticLogsAndDilog(c, c.child(e, 0), tSym,
                                                  budget, changedOut),
                     expandAsymptoticLogsAndDilog(c, c.child(e, 1), tSym,
                                                  budget, changedOut));
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            ch.push_back(expandAsymptoticLogsAndDilog(c, c.child(e, i), tSym,
                                                      budget, changedOut));
        }
        return c.kind(e) == NodeKind::Add ? c.add(ch) : c.mul(ch);
    }
    case NodeKind::Func: {
        const keel::StringRef fn = c.func_name(e);
        if (c.child_count(e) != 1) {
            keel::Array<Expr> args;
            args.reserve(c.child_count(e));
            for (keel::usize i = 0; i < c.child_count(e); ++i) {
                args.push_back(expandAsymptoticLogsAndDilog(
                    c, c.child(e, i), tSym, budget, changedOut));
            }
            return c.func(fn, args);
        }
        const Expr arg = expandAsymptoticLogsAndDilog(c, c.child(e, 0), tSym,
                                                      budget, changedOut);
        if (fn == "dilog" || fn == "Li2" || fn == "polylog2") {
            Laurent s;
            if (computeLaurent(c, arg, tSym, c.zero(), 4, budget, s, true) &&
                !s.coeffs.empty() && s.val < 0 &&
                exprSign(c, s.coeffs.front()) < 0) {
                changedOut = true;
                const Expr invArg =
                    c.simplify(c.pow(arg, c.number(keel::i64{-1})));
                const Expr negArg = c.simplify(c.neg(arg));
                const Expr logNegArg = expandAsymptoticLogsAndDilog(
                    c, c.func("log", negArg), tSym, budget, changedOut);
                const Expr pi2Over6 = c.mul(
                    {c.number(Rational(keel::i64{1}, BigInt(6))),
                     c.pow(c.symbol("pi"), c.number(keel::i64{2}))});
                const Expr halfLogSq = c.mul(
                    {c.number(Rational(keel::i64{1}, BigInt(2))),
                     c.pow(logNegArg, c.number(keel::i64{2}))});
                return c.add({c.neg(c.func("dilog", invArg)), c.neg(pi2Over6),
                              c.neg(halfLogSq)});
            }
            return c.func("dilog", arg);
        }
        if (fn == "log" && !(arg == tSym)) {
            Laurent s;
            if (computeLaurent(c, arg, tSym, c.zero(), 4, budget, s, true) &&
                !s.coeffs.empty() && s.val != 0 &&
                exprSign(c, s.coeffs.front()) > 0) {
                const keel::i32 k = s.val;
                const Expr c0 = s.coeffs.front();
                const Expr uTilde = c.simplify(c.mul(
                    {arg, c.pow(c0, c.number(keel::i64{-1})),
                     c.pow(tSym, c.number(keel::as<keel::i64>(-k)))}));
                const Expr uAt0 = safeSubsAndFold(c, uTilde, tSym, c.zero());
                if (!uAt0.is_null() &&
                    isZeroCoeff(c, c.add({uAt0, c.number(keel::i64{-1})}))) {
                    changedOut = true;
                    const Expr logC0 = c.simplify(c.func("log", c0));
                    const Expr kLogT = c.mul(
                        {c.number(keel::as<keel::i64>(k)),
                         c.func("log", tSym)});
                    const Expr logUTilde =
                        isZeroCoeff(
                            c, c.add({uTilde, c.number(keel::i64{-1})}))
                            ? c.zero()
                            : c.func("log", uTilde);
                    return c.add({logC0, kLogT, logUTilde});
                }
            }
        }
        return c.func(fn, arg);
    }
    }
    return e;
}

} // namespace

LimitResult limit_one_sided(Ctx &c, Expr f, Expr var, Expr x0, keel::i32 dir,
                          Budget *budget)
{
    if (f.is_null() || var.is_null() || x0.is_null()) {
        LimitResult out;
        out.reason.assign("null input expression");
        return out;
    }
    keel::i32 infDir = 0;
    if (isSymbolicInfinity(c, x0, infDir))
        return limit_at_infinity(c, f, var, infDir, budget);

    const Expr fNorm = combineLogsForLimit(c, c.expand(f));
    const Expr tSym = c.symbol("_t_lim");
    const keel::i64 sgn = dir >= 0 ? keel::i64{1} : keel::i64{-1};
    const Expr xSub = c.add({x0, c.mul({c.number(sgn), tSym})});
    Expr fSub = c.subs(fNorm, var, xSub);
    bool changedAsym = false;
    const Expr fAsym =
        expandAsymptoticLogsAndDilog(c, fSub, tSym, budget, changedAsym);
    if (changedAsym && !fAsym.is_null())
        fSub = combineLogsForLimit(c, c.expand(fAsym));
    LimitResult res = limitDepth(c, fSub, tSym, c.zero(), budget, 0, true);
    if (res.status != LimitResult::Status::Unevaluated)
        return res;

    // Puiseux square-root substitution var = x0 + sgn * t^2 (t -> 0+).
    const Expr xPuiseux = c.add(
        {x0, c.mul({c.number(sgn), c.pow(tSym, c.number(keel::i64{2}))})});
    const Expr fPuiseux = c.subs(fNorm, var, xPuiseux);
    return limitDepth(c, fPuiseux, tSym, c.zero(), budget, 0, true);
}

LimitResult limit_at_infinity(Ctx &c, Expr f, Expr var, keel::i32 dir, Budget *budget)
{
    if (f.is_null() || var.is_null()) {
        LimitResult out;
        out.reason.assign("null input expression");
        return out;
    }
    if (!mentionsSymbol(c, f, var)) {
        LimitResult out;
        out.status = LimitResult::Status::Proved;
        out.value = foldConst(c, f);
        return out;
    }
    const Expr fNorm = combineLogsForLimit(c, c.expand(f));
    const Expr tSym = c.symbol("_t_inf");
    const keel::i64 sgn = dir >= 0 ? keel::i64{1} : keel::i64{-1};
    const Expr xOfT =
        c.mul({c.number(sgn), c.pow(tSym, c.number(keel::i64{-1}))});
    const Expr fOfT = c.subs(fNorm, var, xOfT);
    return limit_one_sided(c, fOfT, tSym, c.zero(), +1, budget);
}

LimitResult limit(Ctx &c, Expr f, Expr var, Expr x0, Budget *budget)
{
    if (f.is_null() || var.is_null() || x0.is_null()) {
        LimitResult out;
        out.reason.assign("null input expression");
        return out;
    }
    keel::i32 infDir = 0;
    if (isSymbolicInfinity(c, x0, infDir))
        return limit_at_infinity(c, f, var, infDir, budget);
    const Expr fNorm = combineLogsForLimit(c, f);
    return limitDepth(c, fNorm, var, x0, budget, 0, false);
}

namespace {
Expr residue_impl(Ctx &c, Expr f, Expr var, Expr z0, Budget *budget)
{
    if (f.is_null() || var.is_null() || z0.is_null())
        return Expr();
    if (!checkSeriesBudget(c, budget))
        return Expr();

    keel::i32 infDir = 0;
    if (isSymbolicInfinity(c, z0, infDir)) {
        const Expr tSym = c.symbol("_t_res_inf");
        const Expr fSub = c.subs(f, var, c.pow(tSym, c.number(keel::i64{-1})));
        const Expr fInf =
            c.neg(c.mul({c.pow(tSym, c.number(keel::i64{-2})), fSub}));
        return residue_impl(c, fInf, tSym, c.zero(), budget);
    }

    if (!mentionsSymbol(c, f, var))
        return c.zero();

    // 1. Primary path: truncated Laurent expansion around t = var - z0.
    for (keel::i32 pad : {8, 16, 24}) {
        Laurent s;
        if (computeLaurent(c, f, var, z0, pad, budget, s)) {
            if (s.maxDeg >= -1)
                return c.simplify(coeffAt(c, s, -1));
        }
        if (budget && !budget->is_ok())
            return Expr();
    }

    // 2. Fallback: pole-order multiplier (var - z0)^m * f(var) for m = 1..5.
    const Expr dz = c.is_zero(z0) ? var : c.add({var, c.neg(z0)});
    BigInt fact(1);
    for (keel::i32 m = 1; m <= 5; ++m) {
        if (!checkSeriesBudget(c, budget))
            return Expr();
        if (m >= 2)
            fact = fact * BigInt(m - 1);
        const Expr gm = c.simplify(
            c.mul({c.pow(dz, c.number(keel::as<keel::i64>(m))), f}));
        Expr deriv = gm;
        for (keel::i32 k = 1; k < m && !deriv.is_null(); ++k)
            deriv = c.diff(deriv, var);
        if (deriv.is_null())
            continue;
        const LimitResult lr = limit(c, deriv, var, z0, budget);
        if (lr.is_proved()) {
            return c.simplify(
                c.mul({c.number(Rational(BigInt(1), fact)), lr.value}));
        }
    }

    return Expr();
}
} // namespace

Result<Expr> residue(Ctx &c, Expr f, Expr var, Expr z0, Budget *budget)
{
    const Expr out = residue_impl(c, f, var, z0, budget);
    if (out.is_null()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        return Error{ErrorCode::InvalidArgument};
    }
    return out;
}

namespace {

Rational binomRational(keel::i32 n, keel::i32 k)
{
    if (k < 0 || k > n)
        return Rational(keel::i64{0});
    if (k == 0 || k == n)
        return Rational(keel::i64{1});
    if (k > n - k)
        k = n - k;
    BigInt num(1);
    BigInt den(1);
    for (keel::i32 i = 1; i <= k; ++i) {
        num = num * BigInt(n - k + i);
        den = den * BigInt(i);
    }
    return Rational(num, den);
}

// Compute classical Bernoulli numbers B_0 = 1, B_1 = -1/2, B_2 = 1/6, B_3 = 0, ...
keel::Array<Rational> bernoulliNumbers(keel::i32 maxN)
{
    keel::Array<Rational> B(maxN + 1,
                            Rational(keel::i64{0}));
    B[0] = Rational(keel::i64{1});
    for (keel::i32 m = 1; m <= maxN; ++m) {
        if (m >= 3 && (m % 2 == 1)) {
            B[keel::as<keel::usize>(m)] = Rational(keel::i64{0});
            continue;
        }
        Rational sum(keel::i64{0});
        for (keel::i32 j = 0; j < m; ++j) {
            if (!B[keel::as<keel::usize>(j)].is_zero())
                sum = sum + binomRational(m + 1, j) * B[keel::as<keel::usize>(j)];
        }
        B[keel::as<keel::usize>(m)] =
            -sum / Rational(keel::as<keel::i64>(m + 1));
    }
    return B;
}

// Euler's exact formula for zeta(2*m) (m >= 1):
//   zeta(2*m) = (-1)^(m-1) * 2^(2*m - 1) * B_{2m} / (2*m)! * pi^(2*m).
Expr eulerZetaEven(Ctx &c, keel::i32 twoM)
{
    const keel::Array<Rational> B = bernoulliNumbers(twoM);
    Rational bVal = B[keel::as<keel::usize>(twoM)];
    if (bVal.signum() < 0)
        bVal = -bVal;
    BigInt fact(1);
    for (keel::i32 i = 2; i <= twoM; ++i)
        fact = fact * BigInt(i);
    const BigInt pow2 = BigInt(1) << keel::as<keel::usize>(twoM - 1);
    const Rational coef =
        bVal * Rational(pow2, fact);
    return c.mul({c.number(coef),
                  c.pow(c.symbol("pi"),
                        c.number(keel::as<keel::i64>(twoM)))});
}

bool extractPolyCoeffsInVar(Ctx &c, Expr e, Expr var, keel::i32 maxDeg,
                            keel::Array<Expr> &coeffs)
{
    const Expr expanded = c.expand(e);
    keel::Array<Expr> terms;
    if (c.kind(expanded) == NodeKind::Add) {
        for (keel::usize i = 0; i < c.child_count(expanded); ++i)
            terms.push_back(c.child(expanded, i));
    } else {
        terms.push_back(expanded);
    }

    coeffs.assign(1, c.zero());
    for (const Expr &t : terms) {
        if (!mentionsSymbol(c, t, var)) {
            coeffs[0] = c.add({coeffs[0], t});
            continue;
        }
        keel::Array<Expr> facs;
        if (c.kind(t) == NodeKind::Mul) {
            for (keel::usize i = 0; i < c.child_count(t); ++i)
                facs.push_back(c.child(t, i));
        } else {
            facs.push_back(t);
        }
        keel::i32 deg = 0;
        keel::Array<Expr> cFacs;
        for (const Expr &f : facs) {
            if (!mentionsSymbol(c, f, var)) {
                cFacs.push_back(f);
            } else if (f == var) {
                deg += 1;
            } else if (c.kind(f) == NodeKind::Pow && c.child(f, 0) == var &&
                       c.kind(c.child(f, 1)) == NodeKind::Number) {
                const Rational &re = c.number_value(c.child(f, 1));
                keel::i64 k = 0;
                if (!(re.den() == BigInt(1)) || !detail::fits_i64_into(re.num(), k) ||
                    k < 0 || deg + k > maxDeg) {
                    return false;
                }
                deg += keel::as<keel::i32>(k);
            } else {
                return false;
            }
        }
        if (deg > maxDeg)
            return false;
        if (keel::as<keel::usize>(deg) >= coeffs.size())
            coeffs.resize(deg + 1, c.zero());
        const Expr cf = cFacs.empty() ? c.one() : c.mul(cFacs);
        coeffs[keel::as<keel::usize>(deg)] =
            c.add({coeffs[keel::as<keel::usize>(deg)], cf});
    }
    for (Expr &cf : coeffs)
        cf = c.simplify(cf);
    while (coeffs.size() > 1 && c.is_zero(coeffs.back()))
        coeffs.pop_back();
    return true;
}

Expr evalSymbolicPolyInVar(Ctx &c, const keel::Array<Expr> &coeffs, Expr var)
{
    keel::Array<Expr> terms;
    for (keel::usize i = 0; i < coeffs.size(); ++i) {
        if (c.is_zero(coeffs[i]))
            continue;
        if (i == 0) {
            terms.push_back(coeffs[0]);
        } else if (i == 1) {
            terms.push_back(c.mul({coeffs[1], var}));
        } else {
            terms.push_back(c.mul(
                {coeffs[i],
                 c.pow(var, c.number(keel::as<keel::i64>(i)))}));
        }
    }
    return terms.empty() ? c.zero() : c.add(terms);
}

Expr expandShiftPowers(Ctx &c, Expr e, Expr var)
{
    if (e.is_null())
        return Expr();
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Pow: {
        const Expr b = expandShiftPowers(c, c.child(e, 0), var);
        const Expr ex = c.expand(expandShiftPowers(c, c.child(e, 1), var));
        if (!mentionsSymbol(c, b, var) && c.kind(ex) == NodeKind::Add) {
            keel::Array<Expr> varTerms, constTerms;
            for (keel::usize i = 0; i < c.child_count(ex); ++i) {
                const Expr ch = c.child(ex, i);
                if (mentionsSymbol(c, ch, var))
                    varTerms.push_back(ch);
                else
                    constTerms.push_back(ch);
            }
            if (!varTerms.empty() && !constTerms.empty()) {
                return c.mul({c.pow(b, c.add(constTerms)),
                              c.pow(b, c.add(varTerms))});
            }
        }
        return c.pow(b, ex);
    }
    case NodeKind::Func: {
        const keel::StringRef fn = c.func_name(e);
        const Expr arg = c.expand(expandShiftPowers(c, c.child(e, 0), var));
        if (fn == "exp" && c.kind(arg) == NodeKind::Add) {
            keel::Array<Expr> varTerms, constTerms;
            for (keel::usize i = 0; i < c.child_count(arg); ++i) {
                const Expr ch = c.child(arg, i);
                if (mentionsSymbol(c, ch, var))
                    varTerms.push_back(ch);
                else
                    constTerms.push_back(ch);
            }
            if (!varTerms.empty() && !constTerms.empty()) {
                return c.mul({c.func("exp", c.add(constTerms)),
                              c.func("exp", c.add(varTerms))});
            }
        }
        return c.func(fn, arg);
    }
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            ch.push_back(expandShiftPowers(c, c.child(e, i), var));
        return c.kind(e) == NodeKind::Add ? c.add(ch) : c.mul(ch);
    }
    }
    return e;
}

bool certifyDiscreteAntidiff(Ctx &c, Expr G, Expr f, Expr var)
{
    if (G.is_null() || f.is_null())
        return false;
    const Expr gNext = c.subs(G, var, c.add({var, c.one()}));
    const Expr raw = c.add({gNext, c.neg(G), c.neg(f)});
    if (c.is_zero(raw))
        return true;
    const Expr simp = c.simplify(raw);
    if (!simp.is_null() && c.is_zero(simp))
        return true;
    const Expr expSimp =
        c.simplify(c.expand(expandShiftPowers(c, raw, var)));
    return !expSimp.is_null() && c.is_zero(expSimp);
}

// Faulhaber-Bernoulli polynomial antidifference:
//   Delta(G(var)) == P(var) where P(var) = sum_{m=0}^d p_m * var^m.
Expr polyDiscreteAntidiff(Ctx &c, const keel::Array<Expr> &pCoeffs, Expr var)
{
    const keel::i32 d = keel::as<keel::i32>(pCoeffs.size()) - 1;
    if (d < 0)
        return c.zero();
    const keel::Array<Rational> B = bernoulliNumbers(d + 1);
    keel::Array<Expr> terms;
    for (keel::i32 m = 0; m <= d; ++m) {
        const Expr &pm = pCoeffs[keel::as<keel::usize>(m)];
        if (c.is_zero(pm))
            continue;
        keel::Array<Expr> mTerms;
        for (keel::i32 j = 0; j <= m; ++j) {
            if (B[keel::as<keel::usize>(j)].is_zero())
                continue;
            const Rational coef =
                (binomRational(m + 1, j) * B[keel::as<keel::usize>(j)]) /
                Rational(keel::as<keel::i64>(m + 1));
            const keel::i32 degK = m + 1 - j;
            const Expr kPow =
                (degK == 1)
                    ? var
                    : c.pow(var, c.number(keel::as<keel::i64>(degK)));
            mTerms.push_back(c.mul({c.number(coef), kPow}));
        }
        if (!mTerms.empty())
            terms.push_back(c.mul({pm, c.add(mTerms)}));
    }
    return terms.empty() ? c.zero() : c.simplify(c.add(terms));
}

bool discreteAntidiff(Ctx &c, Expr f, Expr var, Budget *budget, Expr &gOut,
                      Expr *geomRatioOut = nullptr, bool allowPolygamma = false)
{
    if (!checkSeriesBudget(c, budget))
        return false;
    if (!mentionsSymbol(c, f, var)) {
        gOut = c.mul({f, var});
        return true;
    }

    // 1. Polynomial in `var` (Faulhaber-Bernoulli).
    keel::Array<Expr> pCoeffs;
    if (extractPolyCoeffsInVar(c, f, var, 16, pCoeffs)) {
        const Expr G = polyDiscreteAntidiff(c, pCoeffs, var);
        if (certifyDiscreteAntidiff(c, G, f, var)) {
            gOut = G;
            return true;
        }
    }

    // 2. Geometric and arithmetico-geometric terms: P(var) * R(var)
    //    where q = R(var + 1) / R(var) is independent of `var` and q != 1.
    keel::Array<Expr> factors;
    if (c.kind(f) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(f); ++i)
            factors.push_back(c.child(f, i));
    } else {
        factors.push_back(f);
    }
    keel::Array<Expr> geomFacs, otherFacs;
    for (const Expr &fac : factors) {
        bool isGeom = false;
        if (c.kind(fac) == NodeKind::Pow &&
            !mentionsSymbol(c, c.child(fac, 0), var) &&
            mentionsSymbol(c, c.child(fac, 1), var)) {
            keel::Array<Expr> eCoeffs;
            if (extractPolyCoeffsInVar(c, c.child(fac, 1), var, 1, eCoeffs) &&
                eCoeffs.size() == 2 && !c.is_zero(eCoeffs[1])) {
                isGeom = true;
            }
        } else if (c.kind(fac) == NodeKind::Func &&
                   c.func_name(fac) == "exp" &&
                   mentionsSymbol(c, c.child(fac, 0), var)) {
            keel::Array<Expr> eCoeffs;
            if (extractPolyCoeffsInVar(c, c.child(fac, 0), var, 1, eCoeffs) &&
                eCoeffs.size() == 2 && !c.is_zero(eCoeffs[1])) {
                isGeom = true;
            }
        }
        if (isGeom)
            geomFacs.push_back(fac);
        else
            otherFacs.push_back(fac);
    }
    if (!geomFacs.empty()) {
        const Expr R = geomFacs.size() == 1 ? geomFacs[0] : c.mul(geomFacs);
        const Expr rest = otherFacs.empty() ? c.one() : c.mul(otherFacs);
        const Expr rNext = expandShiftPowers(
            c, c.subs(R, var, c.add({var, c.one()})), var);
        const Expr q = c.simplify(c.div(rNext, R));
        keel::Array<Expr> polyP;
        if (!q.is_null() && !mentionsSymbol(c, q, var) &&
            extractPolyCoeffsInVar(c, rest, var, 10, polyP)) {
            const Expr qMinus1 =
                c.simplify(c.add({q, c.number(keel::i64{-1})}));
            if (c.is_zero(qMinus1)) {
                const Expr G = polyDiscreteAntidiff(c, polyP, var);
                if (certifyDiscreteAntidiff(c, G, f, var)) {
                    gOut = G;
                    return true;
                }
            } else {
                const keel::i32 d = keel::as<keel::i32>(polyP.size()) - 1;
                keel::Array<Expr> qCoeffs(d + 1,
                                          c.zero());
                for (keel::i32 m = d; m >= 0; --m) {
                    keel::Array<Expr> upperTerms;
                    for (keel::i32 j = m + 1; j <= d; ++j) {
                        const Expr &qj = qCoeffs[keel::as<keel::usize>(j)];
                        if (!c.is_zero(qj)) {
                            upperTerms.push_back(
                                c.mul({c.number(binomRational(j, m)), qj}));
                        }
                    }
                    Expr rhs = polyP[keel::as<keel::usize>(m)];
                    if (!upperTerms.empty()) {
                        rhs = c.add(
                            {rhs, c.neg(c.mul({q, c.add(upperTerms)}))});
                    }
                    qCoeffs[keel::as<keel::usize>(m)] =
                        c.simplify(c.div(rhs, qMinus1));
                }
                const Expr G =
                    c.mul({evalSymbolicPolyInVar(c, qCoeffs, var), R});
                if (certifyDiscreteAntidiff(c, G, f, var)) {
                    gOut = G;
                    if (geomRatioOut)
                        *geomRatioOut = q;
                    return true;
                }
            }
        }
    }

    // 3. Rational telescoping over Q(var) via partial fractions and Z-shift cosets.
    UPoly N, D;
    if (detail::to_rational_into(c, f, var, N, D) && !D.is_zero() && D.deg() >= 1) {
        const UPoly gnd = UPoly::gcd(N, D);
        if (gnd.deg() >= 1) {
            UPoly qN, rN, qD, rD;
            UPoly::div_mod(N, gnd, qN, rN);
            UPoly::div_mod(D, gnd, qD, rD);
            N = qN;
            D = qD;
        }
        const Rational dLc = D.lc();
        UPoly dMonic = D;
        dMonic.make_monic();
        N = N * UPoly({Rational(keel::i64{1}) / dLc});
        UPoly qPoly, rPoly;
        UPoly::div_mod(N, dMonic, qPoly, rPoly);

        keel::Array<UPoly> irreds = factor_over_q(dMonic, budget);
        struct LinFactor
        {
            Rational root;
            UPoly lin;
            keel::i32 mult = 0;
            UPoly linPow;
        };
        keel::Array<LinFactor> lfs;
        bool allLinear = !(budget && !budget->is_ok());
        for (const UPoly &ir : irreds) {
            if (ir.deg() != 1) {
                allLinear = false;
                break;
            }
            const Rational rt = -ir.coeff(0) / ir.coeff(1);
            bool found = false;
            for (auto &lf : lfs) {
                if (lf.root == rt) {
                    lf.mult += 1;
                    lf.linPow = lf.linPow * ir;
                    found = true;
                    break;
                }
            }
            if (!found)
                lfs.push_back(LinFactor{rt, ir, 1, ir});
        }
        if (allLinear && !lfs.empty()) {
            struct PoleTerm
            {
                Rational root;
                keel::i32 order = 0;
                Rational coeff;
            };
            keel::Array<PoleTerm> poleTerms;
            for (keel::usize j = 0; j < lfs.size(); ++j) {
                UPoly mj({Rational(keel::i64{1})});
                for (keel::usize i = 0; i < lfs.size(); ++i) {
                    if (i != j)
                        mj = mj * lfs[i].linPow;
                }
                const UPoly invMj =
                    UPoly::inv_mod(mj % lfs[j].linPow, lfs[j].linPow);
                UPoly cur = (rPoly * invMj) % lfs[j].linPow;
                for (keel::i32 p = lfs[j].mult; p >= 1 && !cur.is_zero(); --p) {
                    UPoly quot, rem;
                    UPoly::div_mod(cur, lfs[j].lin, quot, rem);
                    cur = quot;
                    if (!rem.is_zero() && !rem.coeff(0).is_zero()) {
                        poleTerms.push_back(
                            PoleTerm{lfs[j].root, p, rem.coeff(0)});
                    }
                }
            }

            // Group by (order, root mod Z).
            keel::Array<bool> used(poleTerms.size(), false);
            keel::Array<Expr> gPieces;
            if (!qPoly.is_zero()) {
                keel::Array<Expr> qCoeffs;
                for (keel::i32 i = 0; i <= qPoly.deg(); ++i)
                    qCoeffs.push_back(c.number(qPoly.coeff(i)));
                gPieces.push_back(polyDiscreteAntidiff(c, qCoeffs, var));
            }
            bool canTelescope = true;
            for (keel::usize i = 0; i < poleTerms.size() && canTelescope; ++i) {
                if (used[i])
                    continue;
                keel::Array<keel::usize> group{i};
                used[i] = true;
                Rational sumCoeff = poleTerms[i].coeff;
                Rational maxRoot = poleTerms[i].root;
                for (keel::usize j = i + 1; j < poleTerms.size(); ++j) {
                    if (used[j] || poleTerms[j].order != poleTerms[i].order)
                        continue;
                    const Rational diffR =
                        poleTerms[i].root - poleTerms[j].root;
                    if (diffR.den() == BigInt(1)) {
                        used[j] = true;
                        group.push_back(j);
                        sumCoeff = sumCoeff + poleTerms[j].coeff;
                        if (maxRoot < poleTerms[j].root)
                            maxRoot = poleTerms[j].root;
                    }
                }
                const keel::i32 p = poleTerms[i].order;
                const Expr baseL =
                    maxRoot.is_zero()
                        ? var
                        : c.add({var, c.number(-maxRoot)});
                if (!sumCoeff.is_zero()) {
                    if (allowPolygamma && p == 1) {
                        gPieces.push_back(c.mul(
                            {c.number(sumCoeff), c.func("digamma", baseL)}));
                    } else if (allowPolygamma && p == 2) {
                        gPieces.push_back(c.mul(
                            {c.number(-sumCoeff), c.func("trigamma", baseL)}));
                    } else {
                        canTelescope = false;
                        break;
                    }
                }
                for (keel::usize idx : group) {
                    const Rational shiftRat = maxRoot - poleTerms[idx].root;
                    keel::i64 s = 0;
                    if (!detail::fits_i64_into(shiftRat.num(), s) || s < 0 || s > 64) {
                        canTelescope = false;
                        break;
                    }
                    if (s == 0)
                        continue;
                    keel::Array<Expr> shiftSum;
                    for (keel::i64 m = 0; m < s; ++m) {
                        const Expr denomBase =
                            (m == 0) ? baseL
                                     : c.add({baseL, c.number(m)});
                        shiftSum.push_back(c.pow(
                            denomBase,
                            c.number(keel::as<keel::i64>(-p))));
                    }
                    gPieces.push_back(c.mul(
                        {c.number(poleTerms[idx].coeff), c.add(shiftSum)}));
                }
            }
            if (canTelescope) {
                const Expr G =
                    gPieces.empty() ? c.zero() : c.simplify(c.add(gPieces));
                if (certifyDiscreteAntidiff(c, G, f, var)) {
                    gOut = G;
                    return true;
                }
            }
        }
    }

    // 4. Logarithmic telescoping: c0 * log((a*var + b1) / (a*var + b0))
    //    where (b1 - b0)/a = s is a non-zero integer.
    {
        Expr logArg;
        keel::Array<Expr> cFacs;
        for (const Expr &fac : factors) {
            if (logArg.is_null() && c.kind(fac) == NodeKind::Func &&
                c.func_name(fac) == "log") {
                logArg = c.child(fac, 0);
            } else if (!mentionsSymbol(c, fac, var)) {
                cFacs.push_back(fac);
            } else {
                logArg = Expr();
                break;
            }
        }
        UPoly lN, lD;
        if (!logArg.is_null() && detail::to_rational_into(c, logArg, var, lN, lD) &&
            lN.deg() == 1 && lD.deg() == 1 && lN.coeff(1) == lD.coeff(1)) {
            const Rational aRat = lD.coeff(1);
            const Rational sRat = (lN.coeff(0) - lD.coeff(0)) / aRat;
            keel::i64 s = 0;
            if (sRat.den() == BigInt(1) && detail::fits_i64_into(sRat.num(), s) && s != 0 &&
                keel::abs(s) <= 32) {
                const Expr coef = cFacs.empty() ? c.one() : c.mul(cFacs);
                const UPoly &basePoly = (s > 0) ? lD : lN;
                const Expr baseExpr = to_expr(c, basePoly, var);
                const keel::i64 absS = keel::abs(s);
                keel::Array<Expr> logTerms;
                for (keel::i64 m = 0; m < absS; ++m) {
                    const Expr shifted =
                        (m == 0)
                            ? baseExpr
                            : c.add({baseExpr,
                                     c.number(aRat * Rational(m))});
                    logTerms.push_back(c.func("log", shifted));
                }
                const Expr G = c.mul(
                    {coef,
                     c.number(s > 0 ? keel::i64{1} : keel::i64{-1}),
                     c.add(logTerms)});
                if (certifyDiscreteAntidiff(c, G, f, var)) {
                    gOut = G;
                    return true;
                }
            }
        }
    }

    // 5. Additive linearity over expanded sum.
    const Expr fExp = c.expand(f);
    if (c.kind(fExp) == NodeKind::Add) {
        keel::Array<Expr> pieces;
        pieces.reserve(c.child_count(fExp));
        for (keel::usize i = 0; i < c.child_count(fExp); ++i) {
            Expr gi;
            if (!discreteAntidiff(c, c.child(fExp, i), var, budget, gi, nullptr,
                                  allowPolygamma))
                return false;
            pieces.push_back(gi);
        }
        const Expr G = c.simplify(c.add(pieces));
        if (certifyDiscreteAntidiff(c, G, f, var)) {
            gOut = G;
            return true;
        }
    }

    return false;
}

} // namespace

SymSumResult symsum(Ctx &c, Expr f, Expr var, Expr a, Expr b, Budget *budget)
{
    SymSumResult out;
    if (f.is_null() || var.is_null() || a.is_null() || b.is_null()) {
        out.reason.assign("null input expression");
        return out;
    }
    if (!checkSeriesBudget(c, budget)) {
        out.reason.assign(budget->status() == BudgetStatus::StepExhausted
                              ? "step budget exhausted"
                              : "arena byte budget exhausted");
        return out;
    }

    keel::i32 aInfDir = 0, bInfDir = 0;
    const bool aIsInf = isSymbolicInfinity(c, a, aInfDir);
    const bool bIsInf = isSymbolicInfinity(c, b, bInfDir);
    if (aIsInf) {
        out.reason.assign("infinite lower summation bound is not supported");
        return out;
    }

    // Case 1: Finite summation bounds [a, b].
    if (!bIsInf) {
        Rational spanRat;
        keel::i64 spanInt = 0;
        const bool hasIntSpan =
            detail::eval_exact_into(c, c.simplify(c.add({b, c.neg(a)})), {}, spanRat) &&
            spanRat.den() == BigInt(1) && detail::fits_i64_into(spanRat.num(), spanInt);
        if (hasIntSpan) {
            if (spanInt == -1) {
                out.value = c.zero();
                out.status = SymSumResult::Status::ProvedSymbolic;
                return out;
            }
            if (spanInt < -1) {
                out.reason.assign("upper summation bound is less than a - 1");
                return out;
            }
            if (spanInt <= 128) {
                for (keel::i64 j = 0; j <= spanInt; ++j) {
                    const Expr kVal = c.add({a, c.number(j)});
                    if (safeSubsAndFold(c, f, var, kVal).is_null()) {
                        out.status = SymSumResult::Status::Divergent;
                        out.reason.assign("summand pole on summation range");
                        return out;
                    }
                }
            }
        }

        Expr G;
        if (discreteAntidiff(c, f, var, budget, G, nullptr, !hasIntSpan)) {
            const Expr gB1 =
                safeSubsAndFold(c, G, var, c.add({b, c.one()}));
            const Expr gA = safeSubsAndFold(c, G, var, a);
            if (!gB1.is_null() && !gA.is_null()) {
                out.antidiff = G;
                out.value = c.simplify(c.add({gB1, c.neg(gA)}));
                out.status = SymSumResult::Status::ProvedSymbolic;
                return out;
            }
        }

        // Direct finite evaluation fallback for concrete integer spans <= 128.
        if (hasIntSpan && spanInt >= 0 && spanInt <= 128) {
            keel::Array<Expr> terms;
            terms.reserve(spanInt + 1);
            for (keel::i64 j = 0; j <= spanInt; ++j) {
                const Expr term =
                    safeSubsAndFold(c, f, var, c.add({a, c.number(j)}));
                if (term.is_null()) {
                    out.status = SymSumResult::Status::Divergent;
                    out.reason.assign("summand pole on summation range");
                    return out;
                }
                terms.push_back(term);
            }
            out.value = c.simplify(c.add(terms));
            out.status = SymSumResult::Status::ProvedSymbolic;
            return out;
        }

        out.reason.assign("no closed-form discrete antidifference found");
        return out;
    }

    // Case 2: Infinite series sum_{var = a}^{+inf} f(var).
    if (bInfDir < 0) {
        out.reason.assign("negative infinity upper bound is not supported");
        return out;
    }
    if (!mentionsSymbol(c, f, var)) {
        if (isZeroCoeff(c, f)) {
            out.value = c.zero();
            out.status = SymSumResult::Status::ProvedSymbolic;
            return out;
        }
        out.status = SymSumResult::Status::Divergent;
        out.reason.assign("non-zero constant summand over infinite range");
        return out;
    }

    // 2a. Discrete antidifference G(var) with lim_{var -> +inf} G(var).
    Expr G, geomRatio;
    if (discreteAntidiff(c, f, var, budget, G, &geomRatio)) {
        const Expr gA = safeSubsAndFold(c, G, var, a);
        if (gA.is_null()) {
            out.status = SymSumResult::Status::Divergent;
            out.reason.assign("summand pole at lower bound");
            return out;
        }
        if (!geomRatio.is_null()) {
            keel::f64 qVal = 0.0;
            if (detail::eval_f64_into(c, geomRatio, {}, qVal)) {
                if (keel::abs(qVal) < 1.0 - 1e-12) {
                    out.antidiff = G;
                    out.value = c.simplify(c.neg(gA));
                    out.status = SymSumResult::Status::ProvedSymbolic;
                    return out;
                }
                out.status = SymSumResult::Status::Divergent;
                out.reason.assign("geometric ratio |q| >= 1");
                return out;
            }
        }
        const LimitResult limInf = limit_at_infinity(c, G, var, +1, budget);
        if (limInf.status == LimitResult::Status::Divergent) {
            out.status = SymSumResult::Status::Divergent;
            out.reason.assign("divergent partial sums at infinity");
            return out;
        }
        if (limInf.is_proved()) {
            out.antidiff = G;
            out.value = c.simplify(c.add({limInf.value, c.neg(gA)}));
            out.status = SymSumResult::Status::ProvedSymbolic;
            return out;
        }
    }

    // Check if lower bound `a` is an integer a0.
    Rational aRat;
    keel::i64 a0 = 0;
    const bool hasIntA =
        detail::eval_exact_into(c, a, {}, aRat) && aRat.den() == BigInt(1) &&
        detail::fits_i64_into(aRat.num(), a0);

    // 2b. Rational infinite series sum_{k = a0}^{inf} N(k)/D(k) over Q(k):
    //     Euler-Riemann zeta(2*m) and mixed telescoping + zeta(2*m).
    UPoly N, D;
    if (hasIntA && detail::to_rational_into(c, f, var, N, D) && !D.is_zero() && D.deg() >= 1) {
        if (N.is_zero()) {
            out.value = c.zero();
            out.status = SymSumResult::Status::ProvedSymbolic;
            return out;
        }
        const UPoly gnd = UPoly::gcd(N, D);
        if (gnd.deg() >= 1) {
            UPoly qN, rN, qD, rD;
            UPoly::div_mod(N, gnd, qN, rN);
            UPoly::div_mod(D, gnd, qD, rD);
            N = qN;
            D = qD;
        }
        if (N.deg() >= D.deg() - 1) {
            // Since discreteAntidiff already checked whether p = 1 residues
            // cancel, deg(N) >= deg(D) - 1 here guarantees divergence.
            out.status = SymSumResult::Status::Divergent;
            out.reason.assign("rational series of degree >= -1 does not converge");
            return out;
        }
        const Rational dLc = D.lc();
        UPoly dMonic = D;
        dMonic.make_monic();
        N = N * UPoly({Rational(keel::i64{1}) / dLc});
        keel::Array<UPoly> irreds = factor_over_q(dMonic, budget);
        struct LinFactor
        {
            Rational root;
            UPoly lin;
            keel::i32 mult = 0;
            UPoly linPow;
        };
        keel::Array<LinFactor> lfs;
        bool allLinear = !(budget && !budget->is_ok());
        for (const UPoly &ir : irreds) {
            if (ir.deg() != 1) {
                allLinear = false;
                break;
            }
            const Rational rt = -ir.coeff(0) / ir.coeff(1);
            keel::i64 rtInt = 0;
            if (rt.den() == BigInt(1) && detail::fits_i64_into(rt.num(), rtInt) &&
                rtInt >= a0) {
                out.status = SymSumResult::Status::Divergent;
                out.reason.assign("pole of rational summand on summation range");
                return out;
            }
            bool found = false;
            for (auto &lf : lfs) {
                if (lf.root == rt) {
                    lf.mult += 1;
                    lf.linPow = lf.linPow * ir;
                    found = true;
                    break;
                }
            }
            if (!found)
                lfs.push_back(LinFactor{rt, ir, 1, ir});
        }
        if (allLinear && !lfs.empty()) {
            struct PoleTerm
            {
                Rational root;
                keel::i32 order = 0;
                Rational coeff;
            };
            keel::Array<PoleTerm> poleTerms;
            for (keel::usize j = 0; j < lfs.size(); ++j) {
                UPoly mj({Rational(keel::i64{1})});
                for (keel::usize i = 0; i < lfs.size(); ++i) {
                    if (i != j)
                        mj = mj * lfs[i].linPow;
                }
                const UPoly invMj =
                    UPoly::inv_mod(mj % lfs[j].linPow, lfs[j].linPow);
                UPoly cur = (N * invMj) % lfs[j].linPow;
                for (keel::i32 p = lfs[j].mult; p >= 1 && !cur.is_zero(); --p) {
                    UPoly quot, rem;
                    UPoly::div_mod(cur, lfs[j].lin, quot, rem);
                    cur = quot;
                    if (!rem.is_zero() && !rem.coeff(0).is_zero()) {
                        poleTerms.push_back(
                            PoleTerm{lfs[j].root, p, rem.coeff(0)});
                    }
                }
            }

            keel::Array<bool> used(poleTerms.size(), false);
            keel::Array<Expr> sumPieces;
            bool okZeta = true;
            for (keel::usize i = 0; i < poleTerms.size() && okZeta; ++i) {
                if (used[i])
                    continue;
                keel::Array<keel::usize> group{i};
                used[i] = true;
                Rational sumCoeff = poleTerms[i].coeff;
                Rational maxRoot = poleTerms[i].root;
                for (keel::usize j = i + 1; j < poleTerms.size(); ++j) {
                    if (used[j] || poleTerms[j].order != poleTerms[i].order)
                        continue;
                    if ((poleTerms[i].root - poleTerms[j].root).den() ==
                        BigInt(1)) {
                        used[j] = true;
                        group.push_back(j);
                        sumCoeff = sumCoeff + poleTerms[j].coeff;
                        if (maxRoot < poleTerms[j].root)
                            maxRoot = poleTerms[j].root;
                    }
                }
                const keel::i32 p = poleTerms[i].order;
                if (p == 1 && !sumCoeff.is_zero()) {
                    out.status = SymSumResult::Status::Divergent;
                    out.reason.assign("non-zero logarithmic residue sum (harmonic divergence)");
                    return out;
                }
                if (sumCoeff.is_zero()) {
                    // Telescoping coset: sum_{k=a0}^{inf} = -G_coset(a0).
                    const Rational baseVal = Rational(a0) - maxRoot;
                    for (keel::usize idx : group) {
                        const Rational shiftRat = maxRoot - poleTerms[idx].root;
                        keel::i64 s = 0;
                        if (!detail::fits_i64_into(shiftRat.num(), s) || s < 0 || s > 64) {
                            okZeta = false;
                            break;
                        }
                        Rational partial(keel::i64{0});
                        for (keel::i64 m = 0; m < s; ++m) {
                            const Rational dVal = baseVal + Rational(m);
                            if (dVal.is_zero()) {
                                okZeta = false;
                                break;
                            }
                            partial = partial +
                                      Rational(keel::i64{1}) /
                                          Rational::pow_u64(
                                              dVal,
                                              keel::as<keel::u64>(p));
                        }
                        sumPieces.push_back(
                            c.number(-poleTerms[idx].coeff * partial));
                    }
                    continue;
                }
                if (p >= 2 && p <= 16) {
                    const Expr zetaP =
                        (p % 2 == 0)
                            ? eulerZetaEven(c, p)
                            : c.func("zeta",
                                     c.number(keel::as<keel::i64>(p)));
                    for (keel::usize idx : group) {
                        const Rational rt = poleTerms[idx].root;
                        const Rational cf = poleTerms[idx].coeff;
                        if (rt.den() == BigInt(1)) {
                            keel::i64 nStart = 0;
                            if (!detail::fits_i64_into((Rational(a0) - rt).num(), nStart) ||
                                nStart < 1 || nStart > 64) {
                                okZeta = false;
                                break;
                            }
                            Rational headSum(keel::i64{0});
                            for (keel::i64 n = 1; n < nStart; ++n) {
                                headSum = headSum +
                                          Rational(
                                              BigInt(1),
                                              BigInt::pow_u64(
                                                  BigInt(n),
                                                  keel::as<keel::u64>(p)));
                            }
                            sumPieces.push_back(c.mul(
                                {c.number(cf),
                                 c.add({zetaP, c.number(-headSum)})}));
                        } else if (rt.den() == BigInt(2)) {
                            keel::i64 twoNPlus1 = 0;
                            if (!detail::fits_i64_into(((Rational(a0) - rt) * Rational(keel::i64{2})) .num(), twoNPlus1) ||
                                twoNPlus1 < 1 || (twoNPlus1 % 2 == 0) ||
                                twoNPlus1 > 65) {
                                okZeta = false;
                                break;
                            }
                            const keel::i64 nStart = (twoNPlus1 - 1) / 2;
                            const BigInt pow2P =
                                BigInt(1) << keel::as<keel::usize>(p);
                            const Rational oddFactor(pow2P - BigInt(1), pow2P);
                            Rational headSum(keel::i64{0});
                            for (keel::i64 n = 0; n < nStart; ++n) {
                                headSum = headSum +
                                          Rational(
                                              BigInt(1),
                                              BigInt::pow_u64(
                                                  BigInt(2 * n + 1),
                                                  keel::as<keel::u64>(p)));
                            }
                            const Expr oddZeta = c.add(
                                {c.mul({c.number(oddFactor), zetaP}),
                                 c.number(-headSum)});
                            sumPieces.push_back(c.mul(
                                {c.number(cf * Rational(pow2P, BigInt(1))),
                                 oddZeta}));
                        } else {
                            okZeta = false;
                            break;
                        }
                    }
                } else {
                    okZeta = false;
                    break;
                }
            }
            if (okZeta) {
                out.value = sumPieces.empty() ? c.zero()
                                              : c.simplify(c.add(sumPieces));
                out.status = SymSumResult::Status::ProvedSymbolic;
                return out;
            }
        }
    }

    // 2c. Alternating rational series sum_{k = a0}^{inf} (-1)^(c1*k + c0) * R(k)
    //     and exponential factorial series sum_{k = a0}^{inf} P(k) * R(k) / factorial(k).
    if (hasIntA) {
        keel::Array<Expr> facs;
        if (c.kind(f) == NodeKind::Mul) {
            for (keel::usize i = 0; i < c.child_count(f); ++i)
                facs.push_back(c.child(f, i));
        } else {
            facs.push_back(f);
        }

        // Check for (-1)^(k + s0) alternating factor.
        Expr altExp;
        keel::Array<Expr> nonAltFacs;
        for (const Expr &fac : facs) {
            if (altExp.is_null() && c.kind(fac) == NodeKind::Pow &&
                c.child(fac, 0) == c.number(keel::i64{-1}) &&
                mentionsSymbol(c, c.child(fac, 1), var)) {
                altExp = c.child(fac, 1);
            } else {
                nonAltFacs.push_back(fac);
            }
        }
        keel::Array<Expr> altCoeffs;
        if (!altExp.is_null() &&
            extractPolyCoeffsInVar(c, altExp, var, 1, altCoeffs) &&
            altCoeffs.size() == 2) {
            Rational c0Rat, c1Rat;
            keel::i64 c0Int = 0, c1Int = 0;
            if (detail::eval_exact_into(c, altCoeffs[0], {}, c0Rat) &&
                detail::eval_exact_into(c, altCoeffs[1], {}, c1Rat) &&
                c0Rat.den() == BigInt(1) && c1Rat.den() == BigInt(1) &&
                detail::fits_i64_into(c0Rat.num(), c0Int) && detail::fits_i64_into(c1Rat.num(), c1Int) &&
                (keel::abs(c1Int) % 2 == 1)) {
                const Expr ratPart =
                    nonAltFacs.empty() ? c.one() : c.mul(nonAltFacs);
                UPoly rN, rD;
                if (detail::to_rational_into(c, ratPart, var, rN, rD) && !rD.is_zero() &&
                    rN.deg() == 0 && rD.deg() >= 1) {
                    // Check (k + s)^(-p) or (2*k + 1)^(-1)
                    const Rational lcD = rD.lc();
                    UPoly dMon = rD;
                    dMon.make_monic();
                    const keel::Array<UPoly> irs = factor_over_q(dMon, budget);
                    if (!irs.empty()) {
                        bool sameRoot = true;
                        const Rational rt = -irs[0].coeff(0) / irs[0].coeff(1);
                        for (const UPoly &ir : irs) {
                            if (ir.deg() != 1 ||
                                (-ir.coeff(0) / ir.coeff(1)) != rt) {
                                sameRoot = false;
                                break;
                            }
                        }
                        const keel::i32 p = keel::as<keel::i32>(irs.size());
                        // rD = lcD * dMon = lcD * (k - rt)^p, so lcD is already
                        // the full denominator scale factor (not raised to p).
                        const Rational scale = rN.coeff(0) / lcD;
                        if (sameRoot && rt.den() == BigInt(1)) {
                            keel::i64 rtInt = 0;
                            if (detail::fits_i64_into(rt.num(), rtInt) && a0 - rtInt >= 1 &&
                                a0 - rtInt <= 32) {
                                const keel::i64 nStart = a0 - rtInt;
                                // For n = k - rtInt >= nStart:
                                // (-1)^(c1*k + c0) = (-1)^(c1*rtInt + c0 + 1) * (-1)^(n - 1).
                                const keel::i64 parity =
                                    (((c1Int * rtInt + c0Int + 1) % 2) + 2) % 2;
                                const keel::i64 sgn =
                                    parity == 0 ? keel::i64{1}
                                                : keel::i64{-1};
                                Expr baseSeries;
                                if (p == 1) {
                                    baseSeries =
                                        c.func("log", c.number(keel::i64{2}));
                                } else if (p >= 2 && p <= 16) {
                                    const BigInt pow2 =
                                        BigInt(1)
                                        << keel::as<keel::usize>(p - 1);
                                    const Rational etaFactor(pow2 - BigInt(1),
                                                             pow2);
                                    const Expr zetaP =
                                        (p % 2 == 0)
                                            ? eulerZetaEven(c, p)
                                            : c.func("zeta",
                                                     c.number(
                                                         keel::as<keel::i64>(
                                                             p)));
                                    baseSeries =
                                        c.mul({c.number(etaFactor), zetaP});
                                }
                                if (!baseSeries.is_null()) {
                                    Rational head(keel::i64{0});
                                    for (keel::i64 n = 1; n < nStart; ++n) {
                                        const keel::i64 nSgn =
                                            (n % 2 == 1) ? keel::i64{1}
                                                         : keel::i64{-1};
                                        head = head +
                                               Rational(
                                                   BigInt(nSgn),
                                                   BigInt::pow_u64(
                                                       BigInt(n),
                                                       keel::as<keel::u64>(
                                                           p)));
                                    }
                                    out.value = c.simplify(c.mul(
                                        {c.number(scale * Rational(sgn)),
                                         c.add({baseSeries, c.number(-head)})}));
                                    out.status =
                                        SymSumResult::Status::ProvedSymbolic;
                                    return out;
                                }
                            }
                        } else if (sameRoot && p == 1 && rt.den() == BigInt(2)) {
                            // Gregory-Leibniz: sum (-1)^n / (2*n + 1) = pi/4.
                            keel::i64 twoNPlus1 = 0;
                            if (detail::fits_i64_into(((Rational(a0) - rt) * Rational(keel::i64{2})) .num(), twoNPlus1) &&
                                twoNPlus1 >= 1 && (twoNPlus1 % 2 == 1) &&
                                twoNPlus1 <= 65) {
                                const keel::i64 nStart = (twoNPlus1 - 1) / 2;
                                const keel::i64 kShift =
                                    a0 - nStart; // k = n + kShift
                                const keel::i64 parity =
                                    (((c1Int * kShift + c0Int) % 2) + 2) % 2;
                                const keel::i64 sgn =
                                    parity == 0 ? keel::i64{1}
                                                : keel::i64{-1};
                                Rational head(keel::i64{0});
                                for (keel::i64 n = 0; n < nStart; ++n) {
                                    const keel::i64 nSgn =
                                        (n % 2 == 0) ? keel::i64{1}
                                                     : keel::i64{-1};
                                    head = head +
                                           Rational(nSgn, BigInt(2 * n + 1));
                                }
                                const Expr piOver4 = c.mul(
                                    {c.number(Rational(keel::i64{1}, BigInt(4))),
                                     c.symbol("pi")});
                                out.value = c.simplify(c.mul(
                                    {c.number(scale * Rational(keel::i64{2} * sgn)),
                                     c.add({piOver4, c.number(-head)})}));
                                out.status =
                                    SymSumResult::Status::ProvedSymbolic;
                                return out;
                            }
                        }
                    }
                }
            }
        }

        // Exponential / factorial series: sum_{k = a0}^{inf} P(k) * R(k) / factorial(k)
        // for a0 >= 0.
        if (a0 >= 0 && a0 <= 32) {
            bool hasFactDenom = false;
            keel::Array<Expr> remFacs;
            for (const Expr &fac : facs) {
                if (!hasFactDenom && c.kind(fac) == NodeKind::Pow &&
                    c.child(fac, 1) == c.number(keel::i64{-1}) &&
                    c.kind(c.child(fac, 0)) == NodeKind::Func &&
                    c.func_name(c.child(fac, 0)) == "factorial" &&
                    c.child(c.child(fac, 0), 0) == var) {
                    hasFactDenom = true;
                } else {
                    remFacs.push_back(fac);
                }
            }
            if (hasFactDenom) {
                keel::Array<Expr> gFacs, pFacs;
                for (const Expr &rf : remFacs) {
                    if (c.kind(rf) == NodeKind::Pow &&
                        !mentionsSymbol(c, c.child(rf, 0), var) &&
                        mentionsSymbol(c, c.child(rf, 1), var)) {
                        gFacs.push_back(rf);
                    } else if (c.kind(rf) == NodeKind::Func &&
                               c.func_name(rf) == "exp" &&
                               mentionsSymbol(c, c.child(rf, 0), var)) {
                        gFacs.push_back(rf);
                    } else {
                        pFacs.push_back(rf);
                    }
                }
                const Expr R = gFacs.empty() ? c.one() : c.mul(gFacs);
                const Expr r0 = safeSubsAndFold(c, R, var, c.zero());
                const Expr rNext = expandShiftPowers(
                    c, c.subs(R, var, c.add({var, c.one()})), var);
                const Expr q = c.simplify(c.div(rNext, R));
                const Expr pExpr = pFacs.empty() ? c.one() : c.mul(pFacs);
                keel::Array<Expr> polyP;
                if (!r0.is_null() && !q.is_null() &&
                    !mentionsSymbol(c, q, var) &&
                    extractPolyCoeffsInVar(c, pExpr, var, 8, polyP)) {
                    // Convert P(k) into falling-factorial basis sum_{j=0}^d beta_j * k^(j)_falling
                    // using forward finite differences at k = 0: beta_j = Delta^j P(0) / j!.
                    const keel::i32 d = keel::as<keel::i32>(polyP.size()) - 1;
                    keel::Array<Expr> vals(d + 1);
                    for (keel::i32 k = 0; k <= d; ++k) {
                        vals[keel::as<keel::usize>(k)] =
                            evalSymbolicPolyInVar(
                                c, polyP,
                                c.number(keel::as<keel::i64>(k)));
                    }
                    keel::Array<Expr> bellTerms;
                    BigInt factJ(1);
                    for (keel::i32 j = 0; j <= d; ++j) {
                        if (j >= 2)
                            factJ = factJ * BigInt(j);
                        const Expr betaJ = c.simplify(c.mul(
                            {c.number(Rational(BigInt(1), factJ)), vals[0]}));
                        if (!c.is_zero(betaJ)) {
                            const Expr qPow =
                                (j == 0)
                                    ? c.one()
                                    : c.pow(q, c.number(
                                                   keel::as<keel::i64>(j)));
                            bellTerms.push_back(c.mul({betaJ, qPow}));
                        }
                        for (keel::i32 m = 0; m < d - j; ++m) {
                            vals[keel::as<keel::usize>(m)] = c.simplify(c.add(
                                {vals[keel::as<keel::usize>(m + 1)],
                                 c.neg(vals[keel::as<keel::usize>(m)])}));
                        }
                    }
                    const Expr fullSum = c.mul(
                        {r0, c.func("exp", q),
                         bellTerms.empty() ? c.zero() : c.add(bellTerms)});
                    keel::Array<Expr> headTerms{fullSum};
                    for (keel::i64 k = 0; k < a0; ++k) {
                        const Expr fk =
                            safeSubsAndFold(c, f, var, c.number(k));
                        if (!fk.is_null())
                            headTerms.push_back(c.neg(fk));
                    }
                    out.value = c.simplify(c.add(headTerms));
                    out.status = SymSumResult::Status::ProvedSymbolic;
                    return out;
                }
            }
        }

        // Polylogarithm and symbolic p-series: sum_{k = a0}^{inf} c * z^k * k^(-s)
        // for a0 >= 1.
        if (a0 >= 1 && a0 <= 32) {
            keel::Array<Expr> cFacs;
            Expr kPowExp = c.zero();
            keel::Array<Expr> zFacs;
            bool okPolylog = true;
            for (const Expr &fac : facs) {
                if (!mentionsSymbol(c, fac, var)) {
                    cFacs.push_back(fac);
                } else if (fac == var) {
                    kPowExp = c.add({kPowExp, c.one()});
                } else if (c.kind(fac) == NodeKind::Pow &&
                           c.child(fac, 0) == var &&
                           !mentionsSymbol(c, c.child(fac, 1), var)) {
                    kPowExp = c.add({kPowExp, c.child(fac, 1)});
                } else if (c.kind(fac) == NodeKind::Pow &&
                           !mentionsSymbol(c, c.child(fac, 0), var)) {
                    keel::Array<Expr> ePoly;
                    if (extractPolyCoeffsInVar(c, c.child(fac, 1), var, 1,
                                               ePoly) &&
                        ePoly.size() == 2 && !c.is_zero(ePoly[1])) {
                        cFacs.push_back(c.pow(c.child(fac, 0), ePoly[0]));
                        zFacs.push_back(c.pow(c.child(fac, 0), ePoly[1]));
                    } else {
                        okPolylog = false;
                        break;
                    }
                } else if (c.kind(fac) == NodeKind::Func &&
                           c.func_name(fac) == "exp") {
                    keel::Array<Expr> ePoly;
                    if (extractPolyCoeffsInVar(c, c.child(fac, 0), var, 1,
                                               ePoly) &&
                        ePoly.size() == 2 && !c.is_zero(ePoly[1])) {
                        cFacs.push_back(c.func("exp", ePoly[0]));
                        zFacs.push_back(c.func("exp", ePoly[1]));
                    } else {
                        okPolylog = false;
                        break;
                    }
                } else {
                    okPolylog = false;
                    break;
                }
            }
            if (okPolylog && !c.is_zero(kPowExp)) {
                const Expr sOrder = c.simplify(c.neg(kPowExp));
                const Expr zBase =
                    zFacs.empty() ? c.one()
                                  : c.simplify(zFacs.size() == 1 ? zFacs[0]
                                                                 : c.mul(zFacs));
                const Expr cScale = cFacs.empty() ? c.one() : c.mul(cFacs);
                Expr fullLi;
                if (zBase == c.one()) {
                    if ((c.kind(sOrder) == NodeKind::Number &&
                         c.number_value(sOrder) > Rational(1)) ||
                        c.is_assumed_positive(
                            c.add({sOrder, c.number(keel::i64{-1})}))) {
                        fullLi = c.func("zeta", sOrder);
                    }
                } else if (zBase == c.number(keel::i64{-1})) {
                    if ((c.kind(sOrder) == NodeKind::Number &&
                         c.number_value(sOrder) > Rational(0)) ||
                        c.is_assumed_positive(sOrder)) {
                        fullLi = c.neg(c.func("dirichletEta", sOrder));
                    }
                } else if (!c.is_zero(zBase)) {
                    keel::f64 zVal = 0.0;
                    const bool hasNumZ = detail::eval_f64_into(c, zBase, {}, zVal);
                    if (!hasNumZ || keel::abs(zVal) < 1.0 - 1e-12) {
                        fullLi = c.func("polylog", sOrder, zBase);
                    }
                }
                if (!fullLi.is_null()) {
                    keel::Array<Expr> terms{fullLi};
                    for (keel::i64 k = 1; k < a0; ++k) {
                        terms.push_back(c.neg(c.mul({
                            c.pow(zBase, c.number(k)),
                            c.pow(c.number(k), c.neg(sOrder))})));
                    }
                    out.value =
                        c.simplify(c.mul({cScale, c.add(terms)}));
                    out.status = SymSumResult::Status::ProvedSymbolic;
                    return out;
                }
            }
        }

        // Additive linearity over Add for infinite series when every summand
        // converges (or exactly one summand diverges).
        const Expr fExp = c.expand(f);
        if (c.kind(fExp) == NodeKind::Add) {
            keel::Array<Expr> pieceVals;
            keel::usize divCount = 0;
            keel::usize unevalCount = 0;
            SymSumResult firstDiv;
            for (keel::usize i = 0; i < c.child_count(fExp); ++i) {
                const SymSumResult si =
                    symsum(c, c.child(fExp, i), var, a, b, budget);
                if (si.is_proved()) {
                    pieceVals.push_back(si.value);
                } else if (si.status == SymSumResult::Status::Divergent) {
                    ++divCount;
                    if (divCount == 1)
                        firstDiv = si;
                } else {
                    ++unevalCount;
                    break;
                }
            }
            if (divCount == 0 && unevalCount == 0) {
                out.value = c.simplify(c.add(pieceVals));
                out.status = SymSumResult::Status::ProvedSymbolic;
                return out;
            }
            if (divCount == 1 && unevalCount == 0)
                return firstDiv;
        }
    }

    out.reason.assign("unable to evaluate infinite series in closed form");
    return out;
}

namespace {

Expr normalizeSeriesCoeff(Ctx &c, Expr e, Budget * /*budget*/)
{
    if (e.is_null())
        return c.zero();
    Expr folded = foldConst(c, e);
    if (folded.is_null())
        folded = e;
    if (c.is_zero(folded) || c.kind(folded) == NodeKind::Number ||
        c.kind(folded) == NodeKind::Symbol)
        return folded;
    const Expr rat = simplify_rational_expr(c, folded);
    if (!rat.is_null()) {
        if (c.is_zero(rat) || c.kind(rat) == NodeKind::Number ||
            c.kind(rat) == NodeKind::Symbol)
            return rat;
        const Expr simp = c.simplify(rat);
        return simp.is_null() ? rat : simp;
    }
    const Expr simp = c.simplify(folded);
    return simp.is_null() ? folded : simp;
}

bool isZeroSeriesCoeff(Ctx &c, Expr e, Budget *budget)
{
    if (e.is_null())
        return false;
    if (isZeroCoeff(c, e))
        return true;
    const Expr norm = normalizeSeriesCoeff(c, e, budget);
    return !norm.is_null() && c.is_zero(norm);
}

Expr buildPolyInDx(Ctx &c, const keel::Array<Expr> &coeffs, Expr dx,
                   Budget *budget)
{
    keel::Array<Expr> terms;
    for (keel::usize k = 0; k < coeffs.size(); ++k) {
        const Expr &coef = coeffs[k];
        if (coef.is_null() || isZeroSeriesCoeff(c, coef, budget))
            continue;
        if (k == 0) {
            terms.push_back(coef);
        } else if (k == 1) {
            terms.push_back(c.mul({coef, dx}));
        } else {
            terms.push_back(c.mul(
                {coef, c.pow(dx, c.number(keel::as<keel::i64>(k)))}));
        }
    }
    return terms.empty() ? c.zero() : c.add(terms);
}

bool mentionsAnyVar(const Ctx &c, Expr e, keel::ArrayRef<Expr> vars)
{
    for (const Expr &v : vars) {
        if (mentionsSymbol(c, e, v))
            return true;
    }
    return false;
}

bool isPolynomialInVars(const Ctx &c, Expr e, keel::ArrayRef<Expr> vars)
{
    if (e.is_null())
        return false;
    if (!mentionsAnyVar(c, e, vars))
        return true;
    for (const Expr &v : vars) {
        if (e == v)
            return true;
    }
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return true;
    case NodeKind::Add:
    case NodeKind::Mul:
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            if (!isPolynomialInVars(c, c.child(e, i), vars))
                return false;
        }
        return true;
    case NodeKind::Pow: {
        const Expr base = c.child(e, 0);
        const Expr exp = c.child(e, 1);
        if (mentionsAnyVar(c, exp, vars) || c.kind(exp) != NodeKind::Number)
            return false;
        const Rational &re = c.number_value(exp);
        if (re.den() != BigInt(1) || re.signum() < 0)
            return false;
        return isPolynomialInVars(c, base, vars);
    }
    case NodeKind::Func:
        return false;
    }
    return false;
}

Expr safeSubsMultiAndFold(Ctx &c, Expr e, keel::ArrayRef<Expr> vars,
                          keel::ArrayRef<Expr> x0s)
{
    if (e.is_null())
        return Expr();
    for (keel::usize i = 0; i < vars.size(); ++i) {
        if (e == vars[i])
            return x0s[i];
    }
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        const keel::StringRef fn = c.func_name(e);
        if (c.child_count(e) != 1) {
            keel::Array<Expr> args;
            args.reserve(c.child_count(e));
            for (keel::usize i = 0; i < c.child_count(e); ++i) {
                const Expr ai = safeSubsMultiAndFold(c, c.child(e, i), vars, x0s);
                if (ai.is_null())
                    return Expr();
                args.push_back(ai);
            }
            return foldConst(c, c.func(fn, args));
        }
        const Expr a = safeSubsMultiAndFold(c, c.child(e, 0), vars, x0s);
        if (a.is_null())
            return Expr();
        if ((fn == "log" || fn == "Ei" || fn == "Ci") && isZeroCoeff(c, a))
            return Expr();
        if (fn == "li" &&
            isZeroCoeff(c, c.add({a, c.number(keel::i64{-1})})))
            return Expr();
        return foldConst(c, c.func(fn, a));
    }
    case NodeKind::Pow: {
        const Expr b = safeSubsMultiAndFold(c, c.child(e, 0), vars, x0s);
        const Expr ex = safeSubsMultiAndFold(c, c.child(e, 1), vars, x0s);
        if (b.is_null() || ex.is_null())
            return Expr();
        if (isZeroCoeff(c, b)) {
            if (c.kind(ex) != NodeKind::Number ||
                c.number_value(ex).signum() <= 0)
                return Expr();
            return c.zero();
        }
        return foldConst(c, c.pow(b, ex));
    }
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            const Expr k = safeSubsMultiAndFold(c, c.child(e, i), vars, x0s);
            if (k.is_null())
                return Expr();
            kids.push_back(k);
        }
        return foldConst(
            c, c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids));
    }
    }
    return Expr();
}

bool mtaylorRecFallback(Ctx &c, Expr curDeriv, keel::usize varIdx,
                        keel::i32 remOrder, keel::ArrayRef<Expr> vars,
                        keel::ArrayRef<Expr> x0s,
                        keel::ArrayRef<Expr> dxExprs, BigInt factProd,
                        Expr monomProd, Budget *budget,
                        keel::Array<Expr> &termsOut)
{
    if (!checkSeriesBudget(c, budget))
        return false;
    if (varIdx == vars.size()) {
        const Expr atX0 = safeSubsMultiAndFold(c, curDeriv, vars, x0s);
        if (atX0.is_null())
            return false;
        if (!isZeroSeriesCoeff(c, atX0, budget)) {
            const Expr coef = normalizeSeriesCoeff(
                c, c.mul({c.number(Rational(BigInt(1), factProd)), atX0}),
                budget);
            if (!c.is_zero(coef))
                termsOut.push_back(c.mul({coef, monomProd}));
        }
        return true;
    }

    Expr dCur = curDeriv;
    BigInt factK(1);
    for (keel::i32 k = 0; k <= remOrder; ++k) {
        if (!checkSeriesBudget(c, budget))
            return false;
        if (k > 0) {
            dCur = c.diff(dCur, vars[varIdx]);
            factK = factK * BigInt(k);
        }
        const Expr dxPow =
            (k == 0)
                ? c.one()
                : (k == 1 ? dxExprs[varIdx]
                          : c.pow(dxExprs[varIdx],
                                  c.number(keel::as<keel::i64>(k))));
        if (!mtaylorRecFallback(c, dCur, varIdx + 1, remOrder - k, vars, x0s,
                                dxExprs, factProd * factK,
                                c.mul({monomProd, dxPow}), budget, termsOut))
            return false;
    }
    return true;
}

} // namespace

PadeResult pade(Ctx &c, Expr f, Expr var, Expr x0, keel::i32 m, keel::i32 n, Budget *budget)
{
    PadeResult out;
    if (f.is_null() || var.is_null() || x0.is_null() || m < 0 || n < 0) {
        out.reason.assign("invalid input or negative Pade degree");
        return out;
    }
    if (!checkSeriesBudget(c, budget)) {
        out.reason.assign(budget->status() == BudgetStatus::StepExhausted
                              ? "step budget exhausted"
                              : "arena byte budget exhausted");
        return out;
    }

    const keel::i32 N = m + n;
    keel::Array<Expr> coeffs(N + 1, c.zero());
    bool haveCoeffs = false;
    for (keel::i32 pad : {8, 16}) {
        Laurent s;
        if (computeLaurent(c, f, var, x0, N + pad, budget, s)) {
            if (!s.coeffs.empty() && s.val < 0) {
                out.reason.assign("function has a pole at expansion point");
                return out;
            }
            if (s.maxDeg >= N) {
                for (keel::i32 k = 0; k <= N; ++k) {
                    coeffs[keel::as<keel::usize>(k)] =
                        normalizeSeriesCoeff(c, coeffAt(c, s, k), budget);
                }
                haveCoeffs = true;
                break;
            }
        }
        if (budget && !budget->is_ok()) {
            out.reason.assign(budget->status() == BudgetStatus::StepExhausted
                                  ? "step budget exhausted"
                                  : "arena byte budget exhausted");
            return out;
        }
    }

    if (!haveCoeffs) {
        Expr cur = f;
        BigInt fact(1);
        for (keel::i32 k = 0; k <= N; ++k) {
            if (!checkSeriesBudget(c, budget)) {
                out.reason.assign(budget->status() == BudgetStatus::StepExhausted
                                      ? "step budget exhausted"
                                      : "arena byte budget exhausted");
                return out;
            }
            if (k > 0) {
                cur = c.diff(cur, var);
                fact = fact * BigInt(k);
            }
            const Expr atX0 = safeSubsAndFold(c, cur, var, x0);
            if (atX0.is_null()) {
                out.reason.assign("function is singular at expansion point");
                return out;
            }
            coeffs[keel::as<keel::usize>(k)] = normalizeSeriesCoeff(
                c, c.mul({c.number(Rational(BigInt(1), fact)), atX0}), budget);
        }
    }

    // Solve Toeplitz linear system for denominator coefficients q_1, ..., q_n (q_0 = 1):
    //   sum_{j=1}^n c_{m + 1 + i - j} * q_j = -c_{m + 1 + i},  i = 0, ..., n - 1.
    keel::Array<Expr> q(n + 1, c.zero());
    q[0] = c.one();
    if (n > 0) {
        const keel::usize nSz = keel::as<keel::usize>(n);
        SymMatrix A(nSz, nSz, c.zero());
        SymMatrix B(nSz, 1, c.zero());
        for (keel::i32 i = 0; i < n; ++i) {
            for (keel::i32 j = 0; j < n; ++j) {
                const keel::i32 idx = m + i - j;
                if (idx >= 0) {
                    A.at(keel::as<keel::usize>(i),
                         keel::as<keel::usize>(j)) =
                        coeffs[keel::as<keel::usize>(idx)];
                }
            }
            B.at(keel::as<keel::usize>(i), 0) =
                c.neg(coeffs[keel::as<keel::usize>(m + 1 + i)]);
        }

        const SymMatrix qSol = detail::mat_or_empty(linsolve(c, A, B, budget));
        if (!qSol.empty()) {
            for (keel::usize j = 0; j < nSz; ++j) {
                q[j + 1] = normalizeSeriesCoeff(c, qSol.at(j, 0), budget);
            }
        } else {
            // Rank-deficient Toeplitz system: solve via RREF of augmented matrix [A | B],
            // setting free trailing denominator coefficients to zero when consistent.
            SymMatrix aug(nSz, nSz + 1, c.zero());
            for (keel::usize i = 0; i < nSz; ++i) {
                for (keel::usize j = 0; j < nSz; ++j)
                    aug.at(i, j) = A.at(i, j);
                aug.at(i, nSz) = B.at(i, 0);
            }
            auto rref_res = rref(c, aug, budget);
            const SymMatrix R = rref_res.is_ok() ? keel::move(rref_res.value().matrix) : SymMatrix{};
            if (R.empty()) {
                out.reason.assign("failed to reduce Pade Toeplitz system");
                return out;
            }
            for (keel::usize r = 0; r < nSz; ++r) {
                keel::usize pivCol = nSz + 1;
                for (keel::usize col = 0; col <= nSz; ++col) {
                    if (!isZeroSeriesCoeff(c, R.at(r, col), budget)) {
                        pivCol = col;
                        break;
                    }
                }
                if (pivCol == nSz) {
                    out.reason.assign("degenerate Pade table block (inconsistent linear system)");
                    return out;
                }
                if (pivCol < nSz) {
                    q[pivCol + 1] =
                        normalizeSeriesCoeff(c, R.at(r, nSz), budget);
                }
            }
        }
    }

    // Compute numerator coefficients p_0, ..., p_m:
    //   p_k = sum_{j=0}^{min(k, n)} c_{k - j} * q_j.
    keel::Array<Expr> p(m + 1, c.zero());
    for (keel::i32 k = 0; k <= m; ++k) {
        keel::Array<Expr> terms;
        const keel::i32 jMax = keel::min(k, n);
        for (keel::i32 j = 0; j <= jMax; ++j) {
            const Expr &ckj = coeffs[keel::as<keel::usize>(k - j)];
            const Expr &qj = q[keel::as<keel::usize>(j)];
            if (!c.is_zero(ckj) && !c.is_zero(qj))
                terms.push_back(c.mul({ckj, qj}));
        }
        p[keel::as<keel::usize>(k)] =
            terms.empty() ? c.zero()
                          : normalizeSeriesCoeff(c, c.add(terms), budget);
    }

    const Expr dx = c.is_zero(x0) ? var : c.add({var, c.neg(x0)});
    out.numerator = buildPolyInDx(c, p, dx, budget);
    out.denominator = buildPolyInDx(c, q, dx, budget);
    out.value = (out.denominator == c.one())
                    ? out.numerator
                    : c.div(out.numerator, out.denominator);

    // Certificate: verify that R_{m,n}(var) - f(var) = O((var - x0)^(m + n + 1)).
    const Expr diffExpr = c.add({out.value, c.neg(f)});
    const Expr rem = detail::expr_or_null(taylor(c, diffExpr, var, x0, N, budget));
    if (rem.is_null()) {
        out.reason.assign("certificate failed: unable to expand Pade remainder");
        return out;
    }
    bool certOk = isZeroSeriesCoeff(c, rem, budget);
    if (!certOk) {
        Laurent remS;
        if (computeLaurent(c, rem, var, x0, N, budget, remS) &&
            (remS.coeffs.empty() || remS.val >= 0)) {
            certOk = true;
            for (keel::i32 k = 0; k <= N; ++k) {
                if (!isZeroSeriesCoeff(c, coeffAt(c, remS, k), budget)) {
                    certOk = false;
                    break;
                }
            }
        }
    }
    if (!certOk) {
        out.reason.assign("certificate failed: Pade Taylor remainder is non-zero");
        return out;
    }

    out.status = PadeResult::Status::ProvedSymbolic;
    return out;
}

Result<Expr> mtaylor(Ctx &c, Expr f, keel::ArrayRef<Expr> vars,
             keel::ArrayRef<Expr> x0s, keel::i32 order, Budget *budget)
{
    if (vars.size() == 1 && !f.is_null() && order >= 0 && x0s.size() == 1 &&
        !vars[0].is_null() && c.kind(vars[0]) == NodeKind::Symbol && !x0s[0].is_null()) {
        return detail::expr_or_null(taylor(c, f, vars[0], x0s[0], order, budget));
    }
    const Expr res_expr = [&]() -> Expr {
    if (f.is_null() || order < 0 || vars.size() != x0s.size())
        return Expr();
    for (keel::usize i = 0; i < vars.size(); ++i) {
        if (vars[i].is_null() || c.kind(vars[i]) != NodeKind::Symbol ||
            x0s[i].is_null())
            return Expr();
        for (keel::usize j = 0; j < i; ++j) {
            if (vars[i] == vars[j])
                return Expr();
        }
    }
    if (!checkSeriesBudget(c, budget))
        return Expr();
    if (vars.empty())
        return foldConst(c, f);

    keel::Array<Expr> dSyms(vars.size());
    keel::Array<Expr> dxExprs(vars.size());
    for (keel::usize i = 0; i < vars.size(); ++i) {
        dSyms[i] = c.symbol(keel::format("_mt_d_{}", i));
        dxExprs[i] =
            c.is_zero(x0s[i]) ? vars[i] : c.add({vars[i], c.neg(x0s[i])});
    }

    // 1. Primary path: directional homogeneous scaling
    //    var_i <- x0_i + s * d_i, expanded in s around s = 0.
    const Expr sSym = c.symbol("_s_mtaylor");
    Expr fScaled = f;
    for (keel::usize i = 0; i < vars.size(); ++i)
        fScaled = c.subs(fScaled, vars[i], dSyms[i]);
    for (keel::usize i = 0; i < vars.size(); ++i) {
        fScaled = c.subs(fScaled, dSyms[i],
                         c.add({x0s[i], c.mul({sSym, dSyms[i]})}));
    }

    for (keel::i32 pad : {8, 16}) {
        Laurent sSeries;
        if (computeLaurent(c, fScaled, sSym, c.zero(), order + pad, budget,
                           sSeries)) {
            if (!sSeries.coeffs.empty() && sSeries.val < 0)
                return Expr(); // pole at x0s
            if (sSeries.maxDeg >= order) {
                bool polyOk = true;
                const keel::i32 checkDeg = keel::max(
                    order,
                    sSeries.coeffs.empty()
                        ? order
                        : keel::min(sSeries.maxDeg, sSeries.val + 1));
                keel::Array<Expr> terms;
                for (keel::i32 m = 0; m <= checkDeg; ++m) {
                    Expr cm = coeffAt(c, sSeries, m);
                    if (isZeroCoeff(c, cm))
                        continue;
                    const Expr cmRat = simplify_rational_expr(c, cm);
                    if (!cmRat.is_null())
                        cm = cmRat;
                    cm = foldConst(c, c.expand(cm));
                    if (cm.is_null() || !isPolynomialInVars(c, cm, dSyms)) {
                        return Expr(); // directional singularity at x0s
                    }
                    if (m <= order && !isZeroCoeff(c, cm)) {
                        Expr term = cm;
                        for (keel::usize i = 0; i < vars.size(); ++i)
                            term = c.subs(term, dSyms[i], dxExprs[i]);
                        terms.push_back(term);
                    }
                }
                if (polyOk)
                    return terms.empty() ? c.zero() : c.add(terms);
            }
        }
        if (budget && !budget->is_ok())
            return Expr();
    }

    // 2. Fallback: exact iterated partial differentiation at x0s.
    keel::Array<Expr> fallbackTerms;
    if (!mtaylorRecFallback(c, f, 0, order, vars, x0s, dxExprs, BigInt(1),
                            c.one(), budget, fallbackTerms))
        return Expr();
    return fallbackTerms.empty() ? c.zero() : c.add(fallbackTerms);
    }();
    if (res_expr.is_null()) {
        if (budget && !budget->is_ok()) return budget->to_error();
        return Error{ErrorCode::InvalidArgument};
    }
    return res_expr;
}

Result<Expr> finite_diff(Ctx &c, Expr f, Expr var, keel::i32 order, Expr step)
{
    if (f.is_null() || var.is_null() || c.kind(var) != NodeKind::Symbol ||
        order < 0) {
        return Error{ErrorCode::InvalidArgument};
    }
    if (order == 0)
        return c.simplify(f);

    const Expr h = step.is_null() ? c.one() : step;
    keel::Array<Expr> terms;
    terms.reserve(order + 1);
    for (keel::i32 j = 0; j <= order; ++j) {
        Rational bin = binomRational(order, j);
        if ((order - j) % 2 != 0)
            bin = -bin;
        const Expr shiftedVar =
            (j == 0) ? var
                     : c.add({var, c.mul({c.number(keel::as<keel::i64>(j)), h})});
        const Expr fShifted = c.subs(f, var, shiftedVar);
        terms.push_back(c.mul({c.number(bin), fShifted}));
    }
    return c.simplify(c.add(terms));
}

Result<EulerMaclaurinResult> euler_maclaurin(Ctx &c, Expr f, Expr var, Expr a, Expr b,
                                    keel::i32 order, Budget *budget)
{
    EulerMaclaurinResult out;
    if (f.is_null() || var.is_null() || a.is_null() || b.is_null() ||
        c.kind(var) != NodeKind::Symbol || order < 0) {
        return Error{ErrorCode::InvalidArgument};
    }
    if (!checkSeriesBudget(c, budget))
        return budget ? budget->to_error() : Error{ErrorCode::Cancelled};

    // 1. Integral term int_a^b f(x) dx
    const RationalIntegral ir = integrate(c, f, var, budget);
    if (ir.is_proved() && !ir.antideriv.is_null()) {
        const Expr fb = c.subs(ir.antideriv, var, b);
        const Expr fa = c.subs(ir.antideriv, var, a);
        out.integral_term = c.simplify(c.add({fb, c.neg(fa)}));
    } else {
        const DefiniteIntegral defIr = definite_integrate(c, f, var, a, b, budget);
        if (defIr.is_proved() && !defIr.value.is_null())
            out.integral_term = c.simplify(defIr.value);
        else
            return Error{ErrorCode::NotConverged};
    }

    // 2. Endpoint trapezoidal term 1/2 * (f(a) + f(b))
    const Expr half = c.number(Rational(keel::i64{1}, BigInt(2)));
    const Expr fAtA = c.subs(f, var, a);
    const Expr fAtB = c.subs(f, var, b);
    out.endpoint_term = c.simplify(c.mul({half, c.add({fAtA, fAtB})}));

    // 3. Bernoulli derivative correction terms:
    //    sum_{k=1}^{order/2} (B_{2k} / (2k)!) * (f^{(2k-1)}(b) - f^{(2k-1)}(a))
    const keel::i32 maxK = order / 2;
    const keel::Array<Rational> B = bernoulliNumbers(2 * maxK);
    keel::Array<Expr> bTerms;
    Expr curDeriv = f;
    BigInt fact(1);
    for (keel::i32 k = 1; k <= maxK; ++k) {
        // Advance curDeriv from f^{(2k-2)} to f^{(2k-1)}
        if (k == 1) {
            curDeriv = c.simplify(c.diff(curDeriv, var));
            fact = BigInt(2); // (2*1)!
        } else {
            curDeriv = c.simplify(c.diff(curDeriv, var)); // 2k - 2
            curDeriv = c.simplify(c.diff(curDeriv, var)); // 2k - 1
            fact = fact * BigInt(2 * k - 1) * BigInt(2 * k);
        }
        if (curDeriv.is_null() || c.is_zero(curDeriv))
            break;
        const Rational b2k = B[keel::as<keel::usize>(2 * k)];
        const Rational coef = b2k / Rational(fact, BigInt(1));
        const Expr dAtB = c.subs(curDeriv, var, b);
        const Expr dAtA = c.subs(curDeriv, var, a);
        const Expr diffBA = c.simplify(c.add({dAtB, c.neg(dAtA)}));
        if (!c.is_zero(diffBA))
            bTerms.push_back(c.mul({c.number(coef), diffBA}));
    }

    // Check if the next derivative vanishes identically (polynomial exactness)
    Expr nextDeriv = curDeriv;
    for (keel::i32 step = (maxK == 0 ? 0 : 2 * maxK - 1); step <= order; ++step) {
        nextDeriv = c.simplify(c.diff(nextDeriv, var));
        if (nextDeriv.is_null() || c.is_zero(nextDeriv)) {
            out.exact_for_poly = true;
            break;
        }
    }

    out.bernoulli_terms =
        bTerms.empty() ? c.zero() : c.simplify(c.add(bTerms));
    out.approximation = c.simplify(
        c.add({out.integral_term, out.endpoint_term, out.bernoulli_terms}));
    return out;
}

} // namespace keel::cas
