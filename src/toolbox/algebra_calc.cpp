#include "stem/cas/toolbox/algebra_calc.h"

#include "keel/format.h"
#include "keel/math.h"
#include "keel/number.h"
#include "stem/cas/core/series.h"
#include "stem/cas/core/simplify.h"
#include "stem/cas/integrate/ratint.h"
#include "stem/cas/poly/groebner.h"
#include "stem/cas/poly/solve.h"
#include "stem/cas/poly/zassenhaus.h"

namespace stem::cas::toolbox {

namespace {

bool is_known_builtin_func(keel::StringRef name) noexcept
{
    return name == "__eq" || name == "__ne" || name == "__lt" || name == "__le" ||
           name == "__gt" || name == "__ge" || name == "diff" ||
           name == "sin" || name == "cos" || name == "tan" || name == "sec" || name == "csc" || name == "cot" ||
           name == "asin" || name == "acos" || name == "atan" || name == "acsc" || name == "asec" || name == "acot" ||
           name == "sinh" || name == "cosh" || name == "tanh" || name == "sech" || name == "csch" || name == "coth" ||
           name == "asinh" || name == "acosh" || name == "atanh" || name == "acsch" || name == "asech" || name == "acoth" ||
           name == "exp" || name == "log" || name == "sqrt" || name == "abs" || name == "sign" ||
           name == "erf" || name == "erfc" || name == "erfi" || name == "gamma" || name == "lgamma" ||
           name == "heaviside" || name == "dirac" || name == "zeta" || name == "Ei" ||
           name == "besselJ" || name == "besselY" || name == "besselI" || name == "besselK" ||
           name == "airyAi" || name == "airyBi" || name == "legendreP" || name == "legendreQ" ||
           name == "chebyshevT" || name == "chebyshevU" || name == "hermiteH" || name == "laguerreL" ||
           name == "Si" || name == "Ci" || name == "Shi" || name == "Chi" || name == "Li" || name == "li" ||
           name == "fresnelS" || name == "fresnelC" || name == "polylog" || name == "hypergeom2F1" ||
           name == "lambertw" || name == "dF" || name == "dF2" || name == "ddF" || name == "ddF2";
}

bool contains_abstract_func(const Ctx& ctx, Expr ex) noexcept
{
    if (ex.is_null())
        return false;
    if (ctx.kind(ex) == NodeKind::Func && !is_known_builtin_func(ctx.func_name(ex)))
        return true;
    for (keel::usize i = 0; i < ctx.child_count(ex); ++i) {
        if (contains_abstract_func(ctx, ctx.child(ex, i)))
            return true;
    }
    return false;
}

Expr abstract_diff_rec(Ctx& ctx, Expr ex, Expr v)
{
    if (!contains_abstract_func(ctx, ex))
        return ctx.diff(ex, v);
    switch (ctx.kind(ex)) {
    case NodeKind::Number:
    case NodeKind::RootOf:
        return ctx.zero();
    case NodeKind::Symbol:
        return (ex == v) ? ctx.one() : ctx.zero();
    case NodeKind::Add: {
        keel::Array<Expr> parts;
        parts.reserve(ctx.child_count(ex));
        for (keel::usize i = 0; i < ctx.child_count(ex); ++i) {
            Expr di = abstract_diff_rec(ctx, ctx.child(ex, i), v);
            if (di.is_null())
                return Expr{};
            parts.push_back(di);
        }
        return ctx.add(parts);
    }
    case NodeKind::Mul: {
        const keel::usize n = ctx.child_count(ex);
        keel::Array<Expr> sum_terms;
        sum_terms.reserve(n);
        for (keel::usize i = 0; i < n; ++i) {
            Expr di = abstract_diff_rec(ctx, ctx.child(ex, i), v);
            if (di.is_null())
                return Expr{};
            if (ctx.is_zero(di))
                continue;
            keel::Array<Expr> prod;
            prod.reserve(n);
            for (keel::usize j = 0; j < n; ++j)
                prod.push_back(i == j ? di : ctx.child(ex, j));
            sum_terms.push_back(ctx.mul(prod));
        }
        return sum_terms.empty() ? ctx.zero() : ctx.add(sum_terms);
    }
    case NodeKind::Pow: {
        const Expr base = ctx.child(ex, 0);
        const Expr exp_e = ctx.child(ex, 1);
        const Expr db = abstract_diff_rec(ctx, base, v);
        const Expr de = abstract_diff_rec(ctx, exp_e, v);
        if (db.is_null() || de.is_null())
            return Expr{};
        if (ctx.is_zero(de)) {
            if (ctx.is_zero(db))
                return ctx.zero();
            return ctx.mul({exp_e, ctx.pow(base, ctx.add({exp_e, ctx.neg(ctx.one())})), db});
        }
        return ctx.mul({ex, ctx.add({ctx.mul({de, ctx.func("log", base)}),
                                     ctx.div(ctx.mul({exp_e, db}), base)})});
    }
    case NodeKind::Func: {
        const keel::StringRef fn = ctx.func_name(ex);
        if (ctx.child_count(ex) == 2 &&
            (fn == "__eq" || fn == "__ne" || fn == "__lt" ||
             fn == "__le" || fn == "__gt" || fn == "__ge")) {
            Expr dl = abstract_diff_rec(ctx, ctx.child(ex, 0), v);
            Expr dr = abstract_diff_rec(ctx, ctx.child(ex, 1), v);
            if (dl.is_null() || dr.is_null())
                return Expr{};
            return ctx.func(fn, dl, dr);
        }
        if (fn == "diff" && ctx.child_count(ex) == 2) {
            if (ctx.child(ex, 1) == v)
                return ctx.func("diff", {ctx.child(ex, 0), v, ctx.number(keel::i64{2})});
            Expr df = abstract_diff_rec(ctx, ctx.child(ex, 0), v);
            return ctx.is_zero(df) ? ctx.zero() : ctx.func("diff", {ex, v});
        }
        if (fn == "diff" && ctx.child_count(ex) == 3) {
            if (ctx.child(ex, 1) == v)
                return ctx.func("diff", {ctx.child(ex, 0), v, ctx.add({ctx.child(ex, 2), ctx.one()})});
            Expr df = abstract_diff_rec(ctx, ctx.child(ex, 0), v);
            return ctx.is_zero(df) ? ctx.zero() : ctx.func("diff", {ex, v});
        }
        if (ctx.child_count(ex) == 1) {
            const Expr u = ctx.child(ex, 0);
            const Expr du = abstract_diff_rec(ctx, u, v);
            if (du.is_null())
                return Expr{};
            if (ctx.is_zero(du))
                return ctx.zero();
            if (!is_known_builtin_func(fn)) {
                return (u == v) ? ctx.func("diff", ex, v)
                                : ctx.mul({ctx.func("diff", ex, u), du});
            }
            const Expr dummy = ctx.symbol("__nk_diff_u__");
            const Expr outer_d = ctx.diff(ctx.func(fn, dummy), dummy);
            if (outer_d.is_null())
                return Expr{};
            return ctx.mul({ctx.subs(outer_d, dummy, u), du});
        }
        return Expr{};
    }
    }
    return Expr{};
}

bool mentions_rec(const Ctx& ctx, Expr node, Expr sym) noexcept
{
    if (node.is_null())
        return false;
    if (node == sym)
        return true;
    for (keel::usize i = 0; i < ctx.child_count(node); ++i) {
        if (mentions_rec(ctx, ctx.child(node, i), sym))
            return true;
    }
    return false;
}

bool is_inf_like(const Ctx& ctx, Expr node) noexcept
{
    if (node.is_null())
        return false;
    if (ctx.kind(node) == NodeKind::Symbol) {
        const keel::StringRef nm = ctx.symbol_name(node);
        return nm.equals_ignore_ascii_case("oo") || nm.equals_ignore_ascii_case("inf");
    }
    for (keel::usize i = 0; i < ctx.child_count(node); ++i) {
        if (is_inf_like(ctx, ctx.child(node, i)))
            return true;
    }
    return false;
}

bool integrate_exp_term(Ctx& ctx, Expr term, Expr v, Expr& out)
{
    keel::Array<Expr> factors;
    if (ctx.kind(term) == NodeKind::Mul) {
        factors.reserve(ctx.child_count(term));
        for (keel::usize i = 0; i < ctx.child_count(term); ++i)
            factors.push_back(ctx.child(term, i));
    } else {
        factors.push_back(term);
    }

    keel::Array<Expr> const_factors;
    keel::Array<Expr> exp_args;
    for (const Expr fac : factors) {
        if (!mentions_rec(ctx, fac, v)) {
            const_factors.push_back(fac);
        } else if (ctx.kind(fac) == NodeKind::Func &&
                   ctx.func_name(fac) == "exp" && ctx.child_count(fac) == 1) {
            exp_args.push_back(ctx.child(fac, 0));
        } else if (ctx.kind(fac) == NodeKind::Pow &&
                   ctx.kind(ctx.child(fac, 0)) == NodeKind::Func &&
                   ctx.func_name(ctx.child(fac, 0)) == "exp" &&
                   ctx.child_count(ctx.child(fac, 0)) == 1 &&
                   !mentions_rec(ctx, ctx.child(fac, 1), v)) {
            exp_args.push_back(ctx.mul({ctx.child(fac, 1), ctx.child(ctx.child(fac, 0), 0)}));
        } else {
            return false;
        }
    }
    if (exp_args.empty()) {
        out = ctx.mul({term, v});
        return true;
    }
    Expr combined_exp = (exp_args.size() == 1) ? exp_args[0] : ctx.add(exp_args);
    combined_exp = ctx.simplify(ctx.expand(combined_exp));
    Expr slope = ctx.simplify(ctx.diff(combined_exp, v));
    if (mentions_rec(ctx, slope, v))
        return false;
    Expr coeff = const_factors.empty()
                     ? ctx.one()
                     : (const_factors.size() == 1 ? const_factors[0] : ctx.mul(const_factors));
    Expr exp_node = ctx.func("exp", combined_exp);
    if (ctx.is_zero(slope))
        out = ctx.mul({coeff, exp_node, v});
    else
        out = ctx.div(ctx.mul({coeff, exp_node}), slope);
    return true;
}

bool integrate_exp_sum(Ctx& ctx, Expr expr, Expr v, Expr& out)
{
    if (ctx.kind(expr) == NodeKind::Add) {
        keel::Array<Expr> parts;
        parts.reserve(ctx.child_count(expr));
        for (keel::usize i = 0; i < ctx.child_count(expr); ++i) {
            Expr p;
            if (!integrate_exp_term(ctx, ctx.child(expr, i), v, p))
                return false;
            parts.push_back(p);
        }
        out = ctx.add(parts);
        return true;
    }
    return integrate_exp_term(ctx, expr, v, out);
}

bool is_real_eval_expr(const Ctx& c, Expr e) noexcept
{
    keel::c64 cv;
    if (!eval_complex_expr_rec(c, e, cv))
        return true;
    return keel::abs(cv.im) <= 1e-9 * keel::max(1.0, keel::abs(cv.re));
}

} // namespace

bool abstract_diff_step(Ctx& c, Expr e, Expr var, Expr& out)
{
    out = abstract_diff_rec(c, e, var);
    return !out.is_null();
}

bool apply_diff_ops(
    Ctx& c,
    Expr start,
    keel::ArrayRef<Expr> vars,
    keel::ArrayRef<keel::i32> orders,
    Expr& out
)
{
    Expr cur = start;
    for (keel::usize i = 0; i < vars.size(); ++i) {
        for (keel::i32 k = 0; k < orders[i]; ++k) {
            Expr next;
            if (!abstract_diff_step(c, cur, vars[i], next))
                return false;
            cur = next;
        }
    }
    out = cur;
    return true;
}

bool exp_product_integrate(Ctx& c, Expr expr, Expr v, Expr& out)
{
    Expr tmp;
    if (integrate_exp_sum(c, expr, v, tmp)) {
        out = c.simplify(tmp);
        return true;
    }
    if (integrate_exp_sum(c, c.expand(expr), v, tmp)) {
        out = c.simplify(tmp);
        return true;
    }
    return false;
}

bool exp_product_integrate_def(
    Ctx& c,
    Expr expr,
    Expr v,
    Expr a,
    Expr b,
    Expr& out
)
{
    if (is_inf_like(c, a) || is_inf_like(c, b))
        return false;
    Expr antideriv;
    if (!exp_product_integrate(c, expr, v, antideriv))
        return false;
    Expr upper = c.subs(antideriv, v, b);
    Expr lower = c.subs(antideriv, v, a);
    out = c.simplify(c.add({upper, c.neg(lower)}));
    return true;
}

Expr subs_multi_rec(
    Ctx& c,
    Expr e,
    keel::ArrayRef<Expr> from_list,
    keel::ArrayRef<Expr> to_list
)
{
    for (keel::usize i = 0; i < from_list.size(); ++i) {
        if (e == from_list[i])
            return to_list[i];
    }
    switch (c.kind(e)) {
    case NodeKind::Number:
    case NodeKind::Symbol:
    case NodeKind::RootOf:
        return e;
    case NodeKind::Func: {
        if (c.func_name(e) == "diff" && (c.child_count(e) == 2 || c.child_count(e) == 3)) {
            const Expr dvar = c.child(e, 1);
            for (keel::usize i = 0; i < from_list.size(); ++i) {
                if (from_list[i] == dvar && from_list[i] != to_list[i])
                    return c.func("subs", {e, from_list[i], to_list[i]});
            }
        }
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(subs_multi_rec(c, c.child(e, i), from_list, to_list));
        return c.func(c.func_name(e), kids);
    }
    case NodeKind::Pow:
        return c.pow(subs_multi_rec(c, c.child(e, 0), from_list, to_list),
                     subs_multi_rec(c, c.child(e, 1), from_list, to_list));
    case NodeKind::Add:
    case NodeKind::Mul: {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(subs_multi_rec(c, c.child(e, i), from_list, to_list));
        return c.kind(e) == NodeKind::Add ? c.add(kids) : c.mul(kids);
    }
    }
    return e;
}

Expr poly_from_coeffs(Ctx& c, keel::ArrayRef<Expr> cf, Expr var)
{
    if (cf.empty())
        return c.zero();
    const keel::usize n = cf.size();
    keel::Array<Expr> terms;
    terms.reserve(n);
    for (keel::usize i = 0; i < n; ++i) {
        const keel::usize deg = n - 1 - i;
        Expr mon = (deg == 0) ? c.one() : c.pow(var, c.number(keel::as<keel::i64>(deg)));
        terms.push_back(c.mul({cf[i], mon}));
    }
    return c.add(terms);
}

bool sym2poly_doubles(
    Ctx& c,
    Expr p,
    Expr var,
    keel::Array<keel::f64>& out_desc,
    ToolboxStatus& err
)
{
    out_desc.clear();
    PolyCoeffsResult res = coeffs(c, p, var);
    if (res.dense.empty()) {
        out_desc.push_back(0.0);
        return true;
    }
    const keel::usize n = res.dense.size();
    out_desc.resize(n);
    for (keel::usize i = 0; i < n; ++i) {
        const Expr& ce = res.dense[n - 1 - i];
        auto val_res = c.eval_f64(ce);
        if (!val_res.is_ok()) {
            err = {false, keel::String::from("nonNumericCoeff"),
                   keel::format("sym2poly: polynomial coefficient '{}' is not numeric", c.to_string(ce))};
            return false;
        }
        out_desc[i] = *val_res;
    }
    return true;
}

namespace {

bool try_split_quadratic(
    Ctx& c,
    Expr fac,
    FactorMode mode,
    Expr& a_out,
    Expr& f1_out,
    Expr& f2_out
)
{
    if (mode == FactorMode::Rational)
        return false;
    keel::Array<keel::String> syms;
    collect_symbols_rec(c, fac, syms);
    if (syms.size() != 1u)
        return false;
    const Expr var = c.symbol(syms[0].as_ref());
    const PolyCoeffsResult cr = coeffs(c, fac, var);
    if (cr.dense.size() != 3u)
        return false; // cr.dense is [c0, c1, c2] ascending
    const Expr c0 = cr.dense[0];
    const Expr c1 = cr.dense[1];
    const Expr c2 = cr.dense[2];
    if (c.kind(c0) != NodeKind::Number || c.kind(c1) != NodeKind::Number || c.kind(c2) != NodeKind::Number)
        return false;
    const Rational a = c.number_value(c2);
    const Rational b = c.number_value(c1);
    const Rational cc = c.number_value(c0);
    if (a.is_zero())
        return false;
    const Rational disc = b * b - Rational(keel::i64{4}) * a * cc;
    if (disc.signum() > 0) {
        const Expr s = c.func("sqrt", c.number(disc));
        const Expr twoA = c.number(Rational(keel::i64{2}) * a);
        const Expr negB = c.number(-b);
        const Expr r1 = c.div(c.add({negB, s}), twoA);
        const Expr r2 = c.div(c.add({negB, c.neg(s)}), twoA);
        a_out = c.number(a);
        f1_out = c.add({var, c.neg(r1)});
        f2_out = c.add({var, c.neg(r2)});
        return true;
    }
    if (disc.signum() < 0 && (mode == FactorMode::Complex || mode == FactorMode::Full)) {
        const Expr s = c.mul({c.symbol("I"), c.func("sqrt", c.number(-disc))});
        const Expr twoA = c.number(Rational(keel::i64{2}) * a);
        const Expr negB = c.number(-b);
        const Expr r1 = c.div(c.add({negB, s}), twoA);
        const Expr r2 = c.div(c.add({negB, c.neg(s)}), twoA);
        a_out = c.number(a);
        f1_out = c.add({var, c.neg(r1)});
        f2_out = c.add({var, c.neg(r2)});
        return true;
    }
    return false;
}

} // namespace

void factor_unpack(
    Ctx& c,
    Expr f,
    keel::ArrayRef<Expr> vars,
    FactorMode mode,
    keel::Array<Expr>& factors_out,
    keel::Array<keel::f64>* mults_out
)
{
    factors_out.clear();
    if (mults_out)
        mults_out->clear();

    if (vars.empty() && c.kind(f) == NodeKind::Number &&
        c.number_value(f).den() == BigInt(keel::i64{1})) {
        const BigInt& n = c.number_value(f).num();
        const BigInt absN = n.abs();
        if (absN > BigInt(keel::i64{1})) {
            auto pf = BigInt::factorize(absN);
            if (pf.is_ok()) {
                if (n.is_negative()) {
                    factors_out.push_back(c.number(keel::i64{-1}));
                    if (mults_out)
                        mults_out->push_back(1.0);
                }
                for (const auto& pe : pf.value()) {
                    const Expr pExpr = c.number(Rational(pe.prime, BigInt(keel::i64{1})));
                    if (!mults_out) {
                        for (keel::i32 m = 0; m < pe.exponent; ++m)
                            factors_out.push_back(pExpr);
                    } else {
                        factors_out.push_back(pExpr);
                        mults_out->push_back(keel::as<keel::f64>(pe.exponent));
                    }
                }
                return;
            }
        }
    }

    FactorMultiResult res = factor_multi(c, f, vars);
    if (!res.is_proved()) {
        factors_out.push_back(f);
        if (mults_out)
            mults_out->push_back(1.0);
        return;
    }

    Rational content = res.content;
    keel::Array<FactorMultiItem> expandedItems;
    for (const auto& it : res.factors) {
        Expr aLead, lin1, lin2;
        if (try_split_quadratic(c, it.factor, mode, aLead, lin1, lin2)) {
            if (c.kind(aLead) == NodeKind::Number) {
                Rational aRat = c.number_value(aLead);
                for (keel::i32 m = 0; m < it.multiplicity; ++m)
                    content = content * aRat;
            }
            expandedItems.push_back({lin1, it.multiplicity});
            expandedItems.push_back({lin2, it.multiplicity});
        } else {
            expandedItems.push_back(it);
        }
    }

    if (content != Rational(keel::i64{1}) || expandedItems.empty()) {
        factors_out.push_back(c.number(content));
        if (mults_out)
            mults_out->push_back(1.0);
    }
    if (!mults_out) {
        for (const auto& it : expandedItems) {
            for (keel::i32 m = 0; m < it.multiplicity; ++m)
                factors_out.push_back(it.factor);
        }
    } else {
        for (const auto& it : expandedItems) {
            factors_out.push_back(it.factor);
            mults_out->push_back(keel::as<keel::f64>(it.multiplicity));
        }
    }
}

void factor_unpack(
    Ctx& c,
    Expr f,
    keel::ArrayRef<Expr> vars,
    keel::Array<Expr>& factors_out,
    keel::Array<keel::f64>* mults_out
)
{
    factor_unpack(c, f, vars, FactorMode::Rational, factors_out, mults_out);
}

void numden_matrix(Ctx& c, const SymMatrix& m, SymMatrix& num_out, SymMatrix& den_out)
{
    num_out = SymMatrix(m.rows(), m.cols(), c.zero());
    den_out = SymMatrix(m.rows(), m.cols(), c.one());
    for (keel::usize r = 0; r < m.rows(); ++r) {
        for (keel::usize col = 0; col < m.cols(); ++col) {
            NumDenResult nd = numden(c, m(r, col));
            num_out(r, col) = nd.num;
            den_out(r, col) = nd.den;
        }
    }
}

void filter_real_roots(const Ctx& c, keel::ArrayRef<Expr> roots, keel::Array<Expr>& out)
{
    out.clear();
    for (Expr r : roots) {
        if (is_real_eval_expr(c, r))
            out.push_back(r);
    }
}

void filter_real_tuples(
    const Ctx& c,
    keel::ArrayRef<keel::Array<Expr>> tuples,
    keel::Array<keel::Array<Expr>>& out
)
{
    out.clear();
    for (const auto& t : tuples) {
        bool all_real = true;
        for (Expr e : t) {
            if (!is_real_eval_expr(c, e)) {
                all_real = false;
                break;
            }
        }
        if (all_real)
            out.push_back(t.clone());
    }
}

void extract_tuple_column(
    keel::ArrayRef<keel::Array<Expr>> tuples,
    keel::usize col_idx,
    keel::Array<Expr>& col_out
)
{
    col_out.clear();
    col_out.reserve(tuples.size());
    for (const auto& t : tuples) {
        if (col_idx < t.size())
            col_out.push_back(t[col_idx]);
    }
}

bool symmatrix_pow_int(
    Ctx& c,
    const SymMatrix& a,
    keel::i32 exp_val,
    SymMatrix& out,
    ToolboxStatus& err
)
{
    keel::i32 n = exp_val;
    SymMatrix base = a.clone();
    if (n < 0) {
        auto inv_res = inv(c, a);
        if (!inv_res.is_ok() || inv_res->empty()) {
            err = {false, keel::String::from("singular"),
                   keel::String::from("mpower: matrix is singular")};
            return false;
        }
        base = keel::move(*inv_res);
        n = -n;
    }
    SymMatrix res = SymMatrix::eye(c, a.rows());
    while (n > 0) {
        if (n & 1) {
            auto p = res.mul(c, base);
            if (!p.is_ok()) {
                err = {false, keel::String::from("invalidMatrixPower"),
                       keel::String::from("mpower: matrix multiplication failed")};
                return false;
            }
            res = keel::move(*p);
        }
        auto b2 = base.mul(c, base);
        if (!b2.is_ok()) {
            err = {false, keel::String::from("invalidMatrixPower"),
                   keel::String::from("mpower: matrix multiplication failed")};
            return false;
        }
        base = keel::move(*b2);
        n >>= 1;
    }
    out = keel::move(res);
    return true;
}

void eig_pairs_to_matrices(
    Ctx& c,
    keel::usize n,
    keel::ArrayRef<EigenPair> pairs,
    SymMatrix& v_out,
    SymMatrix& d_out
)
{
    keel::Array<Expr> diag_vals;
    keel::Array<SymMatrix> cols;
    for (const auto& ep : pairs) {
        if (!ep.vectors.empty()) {
            for (const auto& v : ep.vectors) {
                diag_vals.push_back(ep.lambda);
                cols.push_back(v.clone());
            }
        } else {
            for (keel::usize m = 0; m < ep.multiplicity; ++m)
                diag_vals.push_back(ep.lambda);
        }
    }
    SymMatrix v(n, cols.size(), c.zero());
    for (keel::usize j = 0; j < cols.size(); ++j) {
        for (keel::usize r = 0; r < n; ++r)
            v(r, j) = cols[j](r, 0);
    }
    v_out = keel::move(v);
    d_out = SymMatrix::diag(c, diag_vals);
}

void nullspace_to_matrix(
    Ctx& c,
    keel::usize cols,
    keel::ArrayRef<SymMatrix> basis,
    SymMatrix& z_out
)
{
    if (basis.empty()) {
        z_out = SymMatrix(cols, 0);
        return;
    }
    SymMatrix z(cols, basis.size(), c.zero());
    for (keel::usize col = 0; col < basis.size(); ++col) {
        for (keel::usize r = 0; r < cols; ++r)
            z(r, col) = basis[col](r, 0);
    }
    z_out = keel::move(z);
}

void rref_pivots_to_f64(keel::ArrayRef<keel::usize> pivots, keel::MutArrayRef<keel::f64> out)
{
    const keel::usize n = keel::min(pivots.size(), out.size());
    for (keel::usize i = 0; i < n; ++i)
        out[i] = keel::as<keel::f64>(pivots[i] + 1);
}

void reverse_exprs(keel::ArrayRef<Expr> in, keel::Array<Expr>& out)
{
    out.clear();
    out.reserve(in.size());
    for (keel::usize i = in.size(); i-- > 0;)
        out.push_back(in[i]);
}

void strip_eq_list(Ctx& c, keel::ArrayRef<Expr> in, keel::Array<Expr>& out)
{
    out.clear();
    out.reserve(in.size());
    for (Expr e : in) {
        if (c.kind(e) == NodeKind::Func && c.child_count(e) == 2 && c.func_name(e) == "__eq")
            e = c.add({c.child(e, 0), c.neg(c.child(e, 1))});
        out.push_back(e);
    }
}

bool is_sym_relational_expr(const Ctx& c, Expr e) noexcept
{
    if (e.is_null() || c.kind(e) != NodeKind::Func || c.child_count(e) != 2)
        return false;
    const keel::StringRef fn = c.func_name(e);
    return fn == "__eq" || fn == "__ne" || fn == "__lt" ||
           fn == "__le" || fn == "__gt" || fn == "__ge";
}

bool is_sym_relational_all(const Ctx& c, keel::ArrayRef<Expr> exprs) noexcept
{
    if (exprs.empty())
        return false;
    for (const Expr e : exprs) {
        if (!is_sym_relational_expr(c, e))
            return false;
    }
    return true;
}

} // namespace stem::cas::toolbox
