#include "stem/cas/toolbox/common.h"

#include "keel/algo.h"
#include "keel/format.h"
#include "keel/math.h"
#include "keel/number.h"
#include "keel/utf8.h"
#include "stem/cas/core/parser.h"
#include "stem/cas/core/simplify.h"

namespace stem::cas::toolbox {

keel::String trim_ascii(keel::StringRef s)
{
    keel::usize a = 0;
    keel::usize b = s.size();
    while (a < b && keel::is_ascii_space(s.data()[a]))
        ++a;
    while (b > a && keel::is_ascii_space(s.data()[b - 1]))
        --b;
    return keel::String::from(s.substr(a, b - a));
}

keel::String to_lower_ascii(keel::StringRef s)
{
    keel::String out = keel::String::from(s);
    for (keel::usize i = 0; i < out.size(); ++i)
        out[i] = keel::to_ascii_lower(out[i]);
    return out;
}

bool is_valid_identifier(keel::StringRef s) noexcept
{
    if (s.empty())
        return false;
    if (!(keel::is_ascii_alpha(s[0]) || s[0] == '_'))
        return false;
    for (keel::usize i = 1; i < s.size(); ++i) {
        const char ch = s[i];
        if (!(keel::is_ascii_alnum(ch) || ch == '_'))
            return false;
    }
    return true;
}

bool is_reserved_constant_symbol(keel::StringRef name) noexcept
{
    return name == "pi" || name == "e" || name == "inf" || name == "oo"
           || name == "infinity" || name == "Inf" || name == "i" || name == "j"
           || name == "I" || name == "nan" || name == "NaN" || name == "NAN";
}

keel::i32 symvar_distance(keel::StringRef a) noexcept
{
    if (a.empty())
        return 1000;
    const keel::i32 d = keel::as<keel::i32>(keel::as<keel::u8>(a[0])) - keel::as<keel::i32>('x');
    if (d == 0)
        return 0;
    return (d > 0) ? (2 * d - 1) : (-2 * d);
}

void insert_sorted_unique(keel::Array<keel::String>& items, keel::StringRef s)
{
    keel::usize pos = 0;
    while (pos < items.size()) {
        const keel::i32 cmp = items[pos].as_ref().compare(s);
        if (cmp == 0)
            return;
        if (cmp > 0)
            break;
        ++pos;
    }
    items.push_back(keel::String::from(s));
    for (keel::usize i = items.size() - 1; i > pos; --i) {
        keel::swap(items[i], items[i - 1]);
    }
}

void collect_symbols_rec(const Ctx& c, Expr e, keel::Array<keel::String>& out)
{
    if (e.is_null())
        return;
    const NodeKind k = c.kind(e);
    if (k == NodeKind::Func && c.func_name(e) == "__vpa")
        return;
    if (k == NodeKind::Symbol) {
        const keel::StringRef nm = c.symbol_name(e);
        if (!is_reserved_constant_symbol(nm))
            insert_sorted_unique(out, nm);
        return;
    }
    const keel::usize n = c.child_count(e);
    for (keel::usize i = 0; i < n; ++i)
        collect_symbols_rec(c, c.child(e, i), out);
}

Expr pick_default_symvar(Ctx& c, keel::ArrayRef<keel::String> syms, keel::StringRef fallback)
{
    if (syms.empty())
        return c.symbol(fallback);
    keel::StringRef best = syms[0].as_ref();
    for (const auto& s : syms) {
        const keel::i32 ds = symvar_distance(s.as_ref());
        const keel::i32 db = symvar_distance(best);
        if (ds < db || (ds == db && s.as_ref().compare(best) < 0))
            best = s.as_ref();
    }
    return c.symbol(best);
}

void sort_and_truncate_symvars(keel::Array<keel::String>& names, keel::usize max_count)
{
    keel::sort(names.begin(), names.end(), [](const keel::String& a, const keel::String& b) {
        const keel::i32 da = symvar_distance(a.as_ref());
        const keel::i32 db = symvar_distance(b.as_ref());
        return (da != db) ? (da < db) : (a.as_ref().compare(b.as_ref()) < 0);
    });
    while (names.size() > max_count)
        names.pop_back();
}

bool eval_complex_expr_rec(const Ctx& c, Expr e, keel::c64& out) noexcept
{
    if (e.is_null())
        return false;
    switch (c.kind(e)) {
    case NodeKind::Number:
        out = keel::c64(c.number_value(e).to_f64(), 0.0);
        return true;
    case NodeKind::Symbol: {
        const keel::StringRef nm = c.symbol_name(e);
        if (nm.equals_ignore_ascii_case("i")) { out = keel::c64(0.0, 1.0); return true; }
        if (nm.equals_ignore_ascii_case("pi")) { out = keel::c64(keel::kPi, 0.0); return true; }
        if (nm.equals_ignore_ascii_case("e")) { out = keel::c64(2.71828182845904523536, 0.0); return true; }
        if (nm.equals_ignore_ascii_case("oo") || nm.equals_ignore_ascii_case("inf")) {
            out = keel::c64(keel::kInf, 0.0);
            return true;
        }
        if (nm.equals_ignore_ascii_case("nan")) {
            out = keel::c64(keel::kNaN, 0.0);
            return true;
        }
        return false;
    }
    case NodeKind::Add: {
        keel::c64 acc(0.0, 0.0);
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            keel::c64 t;
            if (!eval_complex_expr_rec(c, c.child(e, i), t))
                return false;
            acc = acc + t;
        }
        out = acc;
        return true;
    }
    case NodeKind::Mul: {
        keel::c64 acc(1.0, 0.0);
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            keel::c64 t;
            if (!eval_complex_expr_rec(c, c.child(e, i), t))
                return false;
            acc = acc * t;
        }
        out = acc;
        return true;
    }
    case NodeKind::Pow: {
        keel::c64 b;
        keel::c64 ex;
        if (!eval_complex_expr_rec(c, c.child(e, 0), b) ||
            !eval_complex_expr_rec(c, c.child(e, 1), ex))
            return false;
        out = keel::pow(b, ex);
        return true;
    }
    case NodeKind::Func: {
        if (c.child_count(e) == 1 && c.func_name(e) == "__vpa" &&
            c.kind(c.child(e, 0)) == NodeKind::Symbol) {
            auto pr = keel::parse_f64(c.symbol_name(c.child(e, 0)));
            if (!pr.is_ok())
                return false;
            out = keel::c64(*pr, 0.0);
            return true;
        }
        if (c.child_count(e) != 1)
            return false;
        keel::c64 a;
        if (!eval_complex_expr_rec(c, c.child(e, 0), a))
            return false;
        const keel::StringRef fn = c.func_name(e);
        if (fn == "exp") { out = keel::exp(a); return true; }
        if (fn == "sin") { out = keel::sin(a); return true; }
        if (fn == "cos") { out = keel::cos(a); return true; }
        if (fn == "tan") { out = keel::tan(a); return true; }
        if (fn == "sinh") { out = keel::sinh(a); return true; }
        if (fn == "cosh") { out = keel::cosh(a); return true; }
        if (fn == "tanh") { out = keel::tanh(a); return true; }
        if (fn == "log" || fn == "ln") { out = keel::log(a); return true; }
        if (fn == "sqrt") { out = keel::sqrt(a); return true; }
        return false;
    }
    case NodeKind::RootOf:
        return false;
    }
    return false;
}

bool double_to_rational(keel::f64 v, Rational& out, ToolboxStatus& err)
{
    if (!keel::is_finite(v)) {
        err = {false, keel::String::from("nonfinite"),
               keel::String::from("sym: cannot convert non-finite value to exact rational")};
        return false;
    }
    if (v == 0.0) {
        out = Rational(keel::i64{0});
        return true;
    }
    const keel::f64 fl = keel::floor(v);
    if (fl == v && keel::abs(v) <= 9.0e15) {
        out = Rational(keel::as<keel::i64>(v));
        return true;
    }

    const keel::i32 sign = (v < 0.0) ? -1 : 1;
    const keel::f64 av = keel::abs(v);
    if (av >= 1e-6 && av <= 1e9) {
        keel::i64 p0 = 0;
        keel::i64 q0 = 1;
        keel::i64 p1 = 1;
        keel::i64 q1 = 0;
        keel::f64 x = av;
        bool converged = false;
        for (keel::i32 iter = 0; iter < 32; ++iter) {
            const keel::f64 a_dbl = keel::floor(x);
            if (a_dbl > 1.0e12)
                break;
            const keel::i64 a = keel::as<keel::i64>(a_dbl);
            const keel::i64 p2 = a * p1 + p0;
            const keel::i64 q2 = a * q1 + q0;
            if (q2 <= 0 || q2 > 1000000000LL)
                break;
            p0 = p1;
            q0 = q1;
            p1 = p2;
            q1 = q2;
            const keel::f64 approx = keel::as<keel::f64>(p1) / keel::as<keel::f64>(q1);
            if (keel::abs(approx - av) <= 1e-13 * av) {
                converged = true;
                break;
            }
            const keel::f64 rem = x - a_dbl;
            if (rem <= 1e-15) {
                converged = true;
                break;
            }
            x = 1.0 / rem;
        }
        if (converged && p1 != 0 && q1 > 0) {
            out = Rational(BigInt(sign * p1), BigInt(q1));
            return true;
        }
    }

    char buf[64];
    const keel::usize len = keel::format_f64_general(av, 15, buf, sizeof(buf));
    keel::i64 mant = 0;
    keel::i32 frac_digits = 0;
    bool in_frac = false;
    keel::i32 exp10 = 0;
    keel::usize idx = 0;
    while (idx < len && buf[idx] != 'e' && buf[idx] != 'E') {
        if (buf[idx] == '.') {
            in_frac = true;
        } else if (buf[idx] >= '0' && buf[idx] <= '9') {
            mant = mant * 10 + (buf[idx] - '0');
            if (in_frac)
                ++frac_digits;
        }
        ++idx;
    }
    if (idx < len && (buf[idx] == 'e' || buf[idx] == 'E')) {
        ++idx;
        bool neg_exp = false;
        if (idx < len && (buf[idx] == '-' || buf[idx] == '+')) {
            neg_exp = (buf[idx] == '-');
            ++idx;
        }
        while (idx < len && buf[idx] >= '0' && buf[idx] <= '9') {
            exp10 = exp10 * 10 + (buf[idx] - '0');
            ++idx;
        }
        if (neg_exp)
            exp10 = -exp10;
    }
    const keel::i32 net_exp = exp10 - frac_digits;
    BigInt num(sign < 0 ? -mant : mant);
    BigInt den(keel::i64{1});
    if (net_exp > 0) {
        num = num * BigInt::pow_u64(BigInt(keel::i64{10}), keel::as<keel::u64>(net_exp));
    } else if (net_exp < 0) {
        den = BigInt::pow_u64(BigInt(keel::i64{10}), keel::as<keel::u64>(-net_exp));
    }
    out = Rational(keel::move(num), keel::move(den));
    return true;
}

bool double_to_sym_expr(Ctx& c, keel::f64 v, Expr& out, ToolboxStatus& err)
{
    if (keel::is_nan(v)) {
        out = c.symbol("NaN");
        return true;
    }
    if (keel::is_inf(v)) {
        out = (v > 0.0) ? c.symbol("oo") : c.neg(c.symbol("oo"));
        return true;
    }
    if (keel::abs(v - keel::kPi) <= 1e-15 * keel::kPi) {
        out = c.symbol("pi");
        return true;
    }
    if (keel::abs(v + keel::kPi) <= 1e-15 * keel::kPi) {
        out = c.neg(c.symbol("pi"));
        return true;
    }
    Rational r;
    if (!double_to_rational(v, r, err))
        return false;
    out = c.number(keel::move(r));
    return true;
}

namespace {

bool double_to_exact_ieee_rational(keel::f64 v, Rational& out, ToolboxStatus& err)
{
    if (!keel::is_finite(v)) {
        err = {false, keel::String::from("nonfinite"),
               keel::String::from("sym: cannot convert non-finite value to exact rational")};
        return false;
    }
    if (v == 0.0) {
        out = Rational(keel::i64{0});
        return true;
    }
    const keel::u64 bits = keel::bit_cast<keel::u64>(v);
    const bool neg = (bits >> 63) != 0ULL;
    const keel::u64 expBits = (bits >> 52) & 0x7FFULL;
    const keel::u64 mant = bits & ((1ULL << 52) - 1ULL);
    const keel::i32 e2 = (expBits == 0ULL) ? -1074 : (keel::as<keel::i32>(expBits) - 1075);
    const keel::u64 sig = (expBits == 0ULL) ? mant : ((1ULL << 52) | mant);
    BigInt num(neg ? -keel::as<keel::i64>(sig) : keel::as<keel::i64>(sig));
    BigInt den(keel::i64{1});
    if (e2 >= 0) {
        num = num * BigInt::pow_u64(BigInt(keel::i64{2}), keel::as<keel::u64>(e2));
    } else {
        den = BigInt::pow_u64(BigInt(keel::i64{2}), keel::as<keel::u64>(-e2));
    }
    out = Rational(keel::move(num), keel::move(den));
    return true;
}

} // namespace

bool double_to_sym_expr_mode(
    Ctx& c,
    keel::f64 v,
    char mode,
    keel::i32 digits,
    Expr& out,
    ToolboxStatus& err
)
{
    const char lm = keel::to_ascii_lower(mode);
    if (lm == 'r' || lm == 'e')
        return double_to_sym_expr(c, v, out, err);
    if (lm == 'f') {
        if (keel::is_nan(v)) { out = c.symbol("NaN"); return true; }
        if (keel::is_inf(v)) { out = (v > 0.0) ? c.symbol("oo") : c.neg(c.symbol("oo")); return true; }
        Rational r;
        if (!double_to_exact_ieee_rational(v, r, err))
            return false;
        out = c.number(keel::move(r));
        return true;
    }
    if (lm == 'd') {
        if (keel::is_nan(v)) { out = c.symbol("NaN"); return true; }
        if (keel::is_inf(v)) { out = (v > 0.0) ? c.symbol("oo") : c.neg(c.symbol("oo")); return true; }
        Rational r;
        if (!double_to_exact_ieee_rational(v, r, err))
            return false;
        out = vpa_eval_expr(c, c.number(keel::move(r)), digits);
        return true;
    }
    err = {false, keel::String::from("invalidFlag"),
           keel::format("sym: unknown conversion flag '{}'", mode)};
    return false;
}

bool complex_to_sym_expr(Ctx& c, keel::c64 z, Expr& out, ToolboxStatus& err)
{
    Expr re;
    if (!double_to_sym_expr(c, z.re, re, err))
        return false;
    if (z.im == 0.0) {
        out = re;
        return true;
    }
    Expr im;
    if (!double_to_sym_expr(c, z.im, im, err))
        return false;
    const Expr im_part = c.mul({im, c.symbol("I")});
    if (z.re == 0.0) {
        out = im_part;
        return true;
    }
    out = c.add({re, im_part});
    return true;
}

bool doubles_to_sym_exprs(
    Ctx& c,
    keel::ArrayRef<keel::f64> src,
    keel::Array<Expr>& out,
    ToolboxStatus& err
)
{
    out.clear();
    out.reserve(src.size());
    for (keel::usize i = 0; i < src.size(); ++i) {
        Expr e;
        if (!double_to_sym_expr(c, src[i], e, err))
            return false;
        out.push_back(e);
    }
    return true;
}

bool complexes_to_sym_exprs(
    Ctx& c,
    keel::ArrayRef<keel::c64> src,
    keel::Array<Expr>& out,
    ToolboxStatus& err
)
{
    out.clear();
    out.reserve(src.size());
    for (keel::usize i = 0; i < src.size(); ++i) {
        Expr e;
        if (!complex_to_sym_expr(c, src[i], e, err))
            return false;
        out.push_back(e);
    }
    return true;
}

bool parse_expr_flexible(
    Ctx& c,
    keel::StringRef raw,
    keel::StringRef fn_name,
    Expr& out,
    ToolboxStatus& err
)
{
    keel::String s = trim_ascii(raw);
    if (s.empty()) {
        err = {false, keel::String::from("emptyExpr"),
               keel::format("{}: symbolic expression string must not be empty", fn_name)};
        return false;
    }

    keel::usize eq_pos = keel::kInvalidIndex;
    keel::usize eq_len = 0;
    keel::i32 depth = 0;
    for (keel::usize i = 0; i < s.size(); ++i) {
        if (s[i] == '(' || s[i] == '[')
            ++depth;
        else if (s[i] == ')' || s[i] == ']')
            --depth;
        else if (depth == 0 && s[i] == '=') {
            if (i > 0 && (s[i - 1] == '<' || s[i - 1] == '>' || s[i - 1] == '~' || s[i - 1] == '!'))
                continue;
            eq_pos = i;
            eq_len = (i + 1 < s.size() && s[i + 1] == '=') ? 2 : 1;
            break;
        }
    }

    if (eq_pos != keel::kInvalidIndex) {
        keel::String lhs_str = trim_ascii(s.as_ref().substr(0, eq_pos));
        keel::String rhs_str = trim_ascii(s.as_ref().substr(eq_pos + eq_len));
        auto lhs_res = parse_expr(c, lhs_str.as_ref());
        if (!lhs_res.is_ok()) {
            err = {false, keel::String::from("parseError"),
                   keel::format("{}: parse error in '{}': {}", fn_name, raw, lhs_res.error().message)};
            return false;
        }
        auto rhs_res = parse_expr(c, rhs_str.as_ref());
        if (!rhs_res.is_ok()) {
            err = {false, keel::String::from("parseError"),
                   keel::format("{}: parse error in '{}': {}", fn_name, raw, rhs_res.error().message)};
            return false;
        }
        out = c.add({*lhs_res, c.neg(*rhs_res)});
        return true;
    }

    auto res = parse_expr(c, s.as_ref());
    if (!res.is_ok()) {
        err = {false, keel::String::from("parseError"),
               keel::format("{}: parse error in '{}': {}", fn_name, raw, res.error().message)};
        return false;
    }
    out = *res;
    return true;
}

bool parse_sym_matrix_string(
    Ctx& c,
    keel::StringRef raw,
    keel::StringRef fn_name,
    SymMatrix& out,
    ToolboxStatus& err
)
{
    keel::String s = trim_ascii(raw);
    if (s.size() >= 2 && s[0] == '[' && s[s.size() - 1] == ']') {
        const keel::StringRef body = s.as_ref().substr(1, s.size() - 2);
        keel::Array<keel::Array<Expr>> row_vecs;
        keel::usize row_pos = 0;
        while (row_pos <= body.size()) {
            const keel::StringRef rem_rows = body.substr(row_pos);
            const keel::usize semi = rem_rows.find(';');
            const keel::StringRef row_str = (semi == keel::kInvalidIndex) ? rem_rows : rem_rows.substr(0, semi);
            keel::Array<Expr> cur_row;
            keel::usize col_pos = 0;
            while (col_pos <= row_str.size()) {
                const keel::StringRef rem_cols = row_str.substr(col_pos);
                const keel::usize comma = rem_cols.find(',');
                const keel::StringRef col_str = (comma == keel::kInvalidIndex) ? rem_cols : rem_cols.substr(0, comma);
                keel::String item = trim_ascii(col_str);
                if (!item.empty()) {
                    Expr cell_expr;
                    if (!parse_expr_flexible(c, item.as_ref(), fn_name, cell_expr, err))
                        return false;
                    cur_row.push_back(cell_expr);
                }
                if (comma == keel::kInvalidIndex)
                    break;
                col_pos += comma + 1;
            }
            if (!cur_row.empty())
                row_vecs.push_back(keel::move(cur_row));
            if (semi == keel::kInvalidIndex)
                break;
            row_pos += semi + 1;
        }
        if (row_vecs.empty()) {
            out = SymMatrix(0, 0);
            return true;
        }
        const keel::usize rows = row_vecs.size();
        const keel::usize cols = row_vecs[0].size();
        SymMatrix m(rows, cols, c.zero());
        for (keel::usize r = 0; r < rows; ++r) {
            if (row_vecs[r].size() != cols) {
                err = {false, keel::String::from("inconsistentMatrixRow"),
                       keel::format("{}: inconsistent row lengths in symbolic matrix string", fn_name)};
                return false;
            }
            for (keel::usize col = 0; col < cols; ++col)
                m(r, col) = row_vecs[r][col];
        }
        out = keel::move(m);
        return true;
    }

    Expr e;
    if (!parse_expr_flexible(c, s.as_ref(), fn_name, e, err))
        return false;
    out = SymMatrix(1, 1, {e});
    return true;
}

bool parse_assume_domain(
    keel::StringRef raw,
    AssumeDomain& dom_out,
    bool& is_clear_out
) noexcept
{
    is_clear_out = false;
    const keel::String s = to_lower_ascii(trim_ascii(raw).as_ref());
    const keel::StringRef sr = s.as_ref();
    if (sr == "clear" || sr == "any") {
        dom_out = AssumeDomain::Any;
        is_clear_out = (sr == "clear");
        return true;
    }
    if (sr == "real") { dom_out = AssumeDomain::Real; return true; }
    if (sr == "positive") { dom_out = AssumeDomain::Positive; return true; }
    if (sr == "negative") { dom_out = AssumeDomain::Negative; return true; }
    if (sr == "nonnegative") { dom_out = AssumeDomain::NonNegative; return true; }
    if (sr == "integer") { dom_out = AssumeDomain::Integer; return true; }
    return false;
}

void apply_assume_domain(Ctx& c, keel::ArrayRef<keel::String> names, AssumeDomain dom)
{
    for (const auto& nm : names)
        c.assume(nm.as_ref(), dom);
}

void assume_matrix_conditions(Ctx& c, const SymMatrix& m)
{
    auto tryFiniteConst = [&](Expr e, keel::f64& out) -> bool {
        if (auto vr = c.eval_f64(e); vr.is_ok() && keel::is_finite(*vr)) {
            out = *vr;
            return true;
        }
        keel::c64 cv;
        if (eval_complex_expr_rec(c, e, cv) && keel::is_finite(cv.re) && cv.im == 0.0) {
            out = cv.re;
            return true;
        }
        return false;
    };

    for (keel::usize r = 0; r < m.rows(); ++r) {
        for (keel::usize col = 0; col < m.cols(); ++col) {
            const Expr e = m(r, col);
            if (c.kind(e) == NodeKind::Func && c.child_count(e) == 2) {
                const keel::StringRef fn = c.func_name(e);
                const Expr lhs = c.child(e, 0);
                const Expr rhs = c.child(e, 1);
                keel::f64 val = 0.0;
                if (c.kind(lhs) == NodeKind::Symbol && tryFiniteConst(rhs, val)) {
                    const keel::StringRef nm = c.symbol_name(lhs);
                    if (fn == "__gt") {
                        c.assume_bound(nm, true, val, true);
                        if (val >= 0.0) c.assume(nm, AssumeDomain::Positive);
                        continue;
                    }
                    if (fn == "__ge") {
                        c.assume_bound(nm, true, val, false);
                        if (val > 0.0) c.assume(nm, AssumeDomain::Positive);
                        else if (val == 0.0) c.assume(nm, AssumeDomain::NonNegative);
                        continue;
                    }
                    if (fn == "__lt") {
                        c.assume_bound(nm, false, val, true);
                        if (val <= 0.0) c.assume(nm, AssumeDomain::Negative);
                        continue;
                    }
                    if (fn == "__le") {
                        c.assume_bound(nm, false, val, false);
                        continue;
                    }
                } else if (c.kind(rhs) == NodeKind::Symbol && tryFiniteConst(lhs, val)) {
                    const keel::StringRef nm = c.symbol_name(rhs);
                    if (fn == "__lt") {
                        c.assume_bound(nm, true, val, true);
                        if (val >= 0.0) c.assume(nm, AssumeDomain::Positive);
                        continue;
                    }
                    if (fn == "__le") {
                        c.assume_bound(nm, true, val, false);
                        if (val > 0.0) c.assume(nm, AssumeDomain::Positive);
                        else if (val == 0.0) c.assume(nm, AssumeDomain::NonNegative);
                        continue;
                    }
                    if (fn == "__gt") {
                        c.assume_bound(nm, false, val, true);
                        if (val <= 0.0) c.assume(nm, AssumeDomain::Negative);
                        continue;
                    }
                    if (fn == "__ge") {
                        c.assume_bound(nm, false, val, false);
                        continue;
                    }
                }
            }
            keel::Array<keel::String> syms;
            collect_symbols_rec(c, e, syms);
            apply_assume_domain(c, syms.as_ref(), AssumeDomain::Real);
        }
    }
}

SymMatrix create_prefix_symbol_matrix(
    Ctx& c,
    keel::StringRef base,
    keel::usize rows,
    keel::usize cols
)
{
    SymMatrix m(rows, cols, c.zero());
    for (keel::usize r = 0; r < rows; ++r) {
        for (keel::usize col = 0; col < cols; ++col) {
            keel::String elem_name;
            if (rows == 1 || cols == 1) {
                elem_name = keel::format("{}{}", base, keel::max(r, col) + 1);
            } else {
                elem_name = keel::format("{}{}_{}", base, r + 1, col + 1);
            }
            m(r, col) = c.symbol(elem_name.as_ref());
        }
    }
    return m;
}

keel::String format_eval_source(const Ctx& c, const SymMatrix& m)
{
    auto is_id_char = [](char ch) noexcept -> bool {
        return keel::is_ascii_alnum(ch) || ch == '_';
    };
    auto fmt_one = [&](Expr e) -> keel::String {
        keel::String s = c.to_string(e);
        keel::String out;
        out.reserve(s.size() + 8);
        for (keel::usize i = 0; i < s.size(); ++i) {
            if (s[i] == 'I') {
                const bool prev_id = (i > 0) && is_id_char(s[i - 1]);
                const bool next_id = (i + 1 < s.size()) && is_id_char(s[i + 1]);
                if (!prev_id && !next_id) {
                    out.append("1i");
                    continue;
                }
            }
            out.push_back(s[i]);
        }
        return out;
    };
    if (m.rows() == 1 && m.cols() == 1)
        return fmt_one(m(0, 0));
    keel::String out;
    out.push_back('[');
    for (keel::usize r = 0; r < m.rows(); ++r) {
        if (r > 0)
            out.append("; ");
        for (keel::usize col = 0; col < m.cols(); ++col) {
            if (col > 0)
                out.append(", ");
            out.append(fmt_one(m(r, col)));
        }
    }
    out.push_back(']');
    return out;
}

bool eval_exprs_to_complex(
    const Ctx& c,
    keel::ArrayRef<Expr> exprs,
    keel::Array<keel::c64>& out_vals,
    bool& any_complex,
    ToolboxStatus& err
)
{
    out_vals.clear();
    out_vals.reserve(exprs.size());
    any_complex = false;
    for (keel::usize i = 0; i < exprs.size(); ++i) {
        const Expr e = exprs[i];
        if (auto val_res = c.eval_f64(e); val_res.is_ok()) {
            out_vals.push_back(keel::c64(*val_res, 0.0));
            continue;
        }
        keel::c64 z;
        if (eval_complex_expr_rec(c, e, z)) {
            if (keel::abs(z.im) > 1e-15 * keel::max(1.0, keel::abs(z.re)))
                any_complex = true;
            else
                z.im = 0.0;
            out_vals.push_back(z);
            continue;
        }
        err = {false, keel::String::from("unresolvedSymbol"),
               keel::format("double: cannot convert symbolic expression '{}' to double", c.to_string(e))};
        return false;
    }
    return true;
}

namespace {

BigInt vpa_arccot(const BigInt& scale, keel::i64 x)
{
    const BigInt x2(x * x);
    BigInt sum(keel::i64{0});
    BigInt term = scale / BigInt(x);
    keel::i64 k = 1;
    bool addSign = true;
    while (!term.is_zero()) {
        const BigInt cur = term / BigInt(k);
        sum = addSign ? (sum + cur) : (sum - cur);
        addSign = !addSign;
        term = term / x2;
        k += 2;
    }
    return sum;
}

BigInt vpa_compute_pi_scaled(const BigInt& scale)
{
    return BigInt(keel::i64{4}) * (BigInt(keel::i64{4}) * vpa_arccot(scale, 5) - vpa_arccot(scale, 239));
}

BigInt vpa_compute_e_scaled(const BigInt& scale)
{
    BigInt sum = scale;
    BigInt term = scale;
    keel::i64 k = 1;
    while (!term.is_zero()) {
        term = term / BigInt(k);
        sum = sum + term;
        ++k;
    }
    return sum;
}

bool eval_vpa_scaled(const Ctx& c, Expr e, keel::i32 guardPow, const BigInt& scale, BigInt& out)
{
    switch (c.kind(e)) {
    case NodeKind::Number: {
        const Rational& r = c.number_value(e);
        out = (r.num() * scale) / r.den();
        return true;
    }
    case NodeKind::Symbol: {
        const keel::StringRef nm = c.symbol_name(e);
        if (nm.equals_ignore_ascii_case("pi")) {
            out = vpa_compute_pi_scaled(scale);
            return true;
        }
        if (nm == "e") {
            out = vpa_compute_e_scaled(scale);
            return true;
        }
        return false;
    }
    case NodeKind::Add: {
        BigInt acc(keel::i64{0});
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            BigInt t;
            if (!eval_vpa_scaled(c, c.child(e, i), guardPow, scale, t))
                return false;
            acc = acc + t;
        }
        out = acc;
        return true;
    }
    case NodeKind::Mul: {
        BigInt acc = scale;
        for (keel::usize i = 0; i < c.child_count(e); ++i) {
            BigInt t;
            if (!eval_vpa_scaled(c, c.child(e, i), guardPow, scale, t))
                return false;
            acc = (acc * t) / scale;
        }
        out = acc;
        return true;
    }
    case NodeKind::Pow: {
        const Expr b = c.child(e, 0);
        const Expr ex = c.child(e, 1);
        if (c.kind(ex) == NodeKind::Number && c.number_value(ex).den() == BigInt(1)) {
            const BigInt& en = c.number_value(ex).num();
            if (en.abs() <= BigInt(keel::i64{10000})) {
                const auto eiRes = en.to_i64();
                if (!eiRes.is_ok()) return false;
                const keel::i64 ei = *eiRes;
                if (ei == 0) {
                    out = scale;
                    return true;
                }
                BigInt bv;
                if (!eval_vpa_scaled(c, b, guardPow, scale, bv))
                    return false;
                BigInt acc = scale;
                BigInt cur = bv;
                keel::u64 p = keel::as<keel::u64>(ei < 0 ? -ei : ei);
                while (p > 0ULL) {
                    if ((p & 1ULL) != 0ULL)
                        acc = (acc * cur) / scale;
                    cur = (cur * cur) / scale;
                    p >>= 1ULL;
                }
                if (ei < 0) {
                    if (acc.is_zero()) return false;
                    acc = (scale * scale) / acc;
                }
                out = acc;
                return true;
            }
        }
        return false;
    }
    default:
        return false;
    }
    keel::unused(guardPow);
}

keel::String format_scaled_vpa_string(const BigInt& scaled, keel::i32 scalePow, keel::i32 sigDigits)
{
    if (scaled.is_zero())
        return keel::String::from("0");
    const bool neg = scaled.is_negative();
    keel::String digs = scaled.abs().to_string();
    if (digs.empty())
        return keel::String::from("0");

    keel::i32 exp10 = keel::as<keel::i32>(digs.size()) - 1 - scalePow;
    if (keel::as<keel::i32>(digs.size()) > sigDigits) {
        const keel::usize nKeep = keel::as<keel::usize>(sigDigits);
        const bool roundUp = (digs[nKeep] >= '5');
        digs.resize(nKeep);
        if (roundUp) {
            bool carry = true;
            for (keel::usize i = nKeep; i-- > 0 && carry;) {
                if (digs[i] == '9') {
                    digs[i] = '0';
                } else {
                    digs[i] = keel::as<char>(digs[i] + 1);
                    carry = false;
                }
            }
            if (carry) {
                digs = keel::format("1{}", digs);
                digs.resize(nKeep);
                exp10 += 1;
            }
        }
    }

    // Trim trailing fractional zeros cleanly so terminating values like 0.5/1.5 stay crisp,
    // while non-terminating values like 1/3 or pi retain all `sigDigits` digits.
    const keel::i32 intDigits = exp10 + 1;
    keel::usize keepLen = digs.size();
    const keel::usize minKeep = (intDigits > 0) ? keel::as<keel::usize>(intDigits) : 1u;
    while (keepLen > minKeep && digs[keepLen - 1u] == '0')
        --keepLen;
    digs.resize(keepLen);

    keel::String out;
    if (neg)
        out.push_back('-');
    if (exp10 >= 0 && exp10 < sigDigits) {
        const keel::usize nInt = keel::as<keel::usize>(exp10 + 1);
        for (keel::usize i = 0; i < nInt; ++i)
            out.push_back(i < digs.size() ? digs[i] : '0');
        if (nInt < digs.size()) {
            out.push_back('.');
            out.append(digs.as_ref().substr(nInt));
        }
    } else if (exp10 < 0 && exp10 >= -4) {
        out.append("0.");
        for (keel::i32 i = 0; i < -exp10 - 1; ++i)
            out.push_back('0');
        out.append(digs.as_ref());
    } else {
        out.push_back(digs[0]);
        if (digs.size() > 1u) {
            out.push_back('.');
            out.append(digs.as_ref().substr(1u));
        }
        keel::format_into(out, "e{}", exp10);
    }
    return out;
}

keel::String format_f64_vpa_string(keel::f64 v, keel::i32 sigDigits)
{
    char buf[64]{};
    const keel::i32 p = keel::min(keel::max(sigDigits, 2), 17);
    const keel::usize n = keel::format_f64_general(v, p, false, buf, sizeof(buf));
    return keel::String::from(keel::StringRef(buf, n));
}

Expr make_vpa_atom(Ctx& c, keel::StringRef s)
{
    return c.func("__vpa", c.symbol(s));
}

} // namespace

Expr vpa_eval_expr(Ctx& c, Expr e, keel::i32 digits)
{
    if (e.is_null())
        return e;
    const keel::i32 d = keel::max(digits, 2);
    const keel::i32 guardPow = d + 16;
    const BigInt scale = BigInt::pow_u64(BigInt(keel::i64{10}), keel::as<keel::u64>(guardPow));

    BigInt scaled;
    if (eval_vpa_scaled(c, e, guardPow, scale, scaled)) {
        return make_vpa_atom(c, format_scaled_vpa_string(scaled, guardPow, d).as_ref());
    }

    keel::c64 cv;
    if (eval_complex_expr_rec(c, e, cv) && keel::is_finite(cv.re) && keel::is_finite(cv.im)) {
        const Expr reNode = make_vpa_atom(c, format_f64_vpa_string(cv.re, d).as_ref());
        if (keel::abs(cv.im) <= 1e-15 * keel::max(1.0, keel::abs(cv.re)))
            return reNode;
        const Expr imNode = make_vpa_atom(c, format_f64_vpa_string(cv.im, d).as_ref());
        if (cv.re == 0.0)
            return c.mul({imNode, c.symbol("I")});
        return c.add({reNode, c.mul({imNode, c.symbol("I")})});
    }

    switch (c.kind(e)) {
    case NodeKind::Add: {
        keel::Array<Expr> parts;
        parts.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            parts.push_back(vpa_eval_expr(c, c.child(e, i), d));
        return c.add(parts);
    }
    case NodeKind::Mul: {
        keel::Array<Expr> parts;
        parts.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            parts.push_back(vpa_eval_expr(c, c.child(e, i), d));
        return c.mul(parts);
    }
    case NodeKind::Pow:
        return c.pow(vpa_eval_expr(c, c.child(e, 0), d), vpa_eval_expr(c, c.child(e, 1), d));
    case NodeKind::Func: {
        if (c.func_name(e) == "__vpa")
            return e;
        keel::Array<Expr> ch;
        ch.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            ch.push_back(vpa_eval_expr(c, c.child(e, i), d));
        return c.func(c.func_name(e), ch);
    }
    default:
        return e;
    }
}

keel::String format_latex_matrix(const Ctx& c, const SymMatrix& m)
{
    if (m.rows() == 1 && m.cols() == 1)
        return to_latex(c, m(0, 0));
    keel::String out = keel::String::from("\\left(\\begin{array}{");
    for (keel::usize col = 0; col < m.cols(); ++col)
        out.push_back('c');
    out.append("} ");
    for (keel::usize r = 0; r < m.rows(); ++r) {
        if (r > 0)
            out.append(" \\\\ ");
        for (keel::usize col = 0; col < m.cols(); ++col) {
            if (col > 0)
                out.append(" & ");
            out.append(to_latex(c, m(r, col)));
        }
    }
    out.append(" \\end{array}\\right)");
    return out;
}

keel::String format_ccode_matrix(const Ctx& c, const SymMatrix& m)
{
    if (m.rows() == 1 && m.cols() == 1)
        return keel::format("  t0 = {};", to_c_code(c, m(0, 0)));
    keel::String out;
    for (keel::usize r = 0; r < m.rows(); ++r) {
        for (keel::usize col = 0; col < m.cols(); ++col) {
            if (!out.empty())
                out.push_back('\n');
            keel::format_into(out, "  A0[{}][{}] = {};", r, col, to_c_code(c, m(r, col)));
        }
    }
    return out;
}

void split_top_level_commas(keel::StringRef raw, keel::Array<keel::String>& out)
{
    out.clear();
    keel::i32 depth = 0;
    keel::usize start = 0;
    for (keel::usize i = 0; i < raw.size(); ++i) {
        const char ch = raw[i];
        if (ch == '(' || ch == '[' || ch == '{')
            ++depth;
        else if (ch == ')' || ch == ']' || ch == '}')
            --depth;
        else if (ch == ',' && depth == 0) {
            keel::String item = trim_ascii(raw.substr(start, i - start));
            if (!item.empty())
                out.push_back(keel::move(item));
            start = i + 1;
        }
    }
    keel::String tail = trim_ascii(raw.substr(start));
    if (!tail.empty())
        out.push_back(keel::move(tail));
}

bool build_nd_subscript_linear_indices(
    keel::ArrayRef<keel::usize> src_dims,
    keel::ArrayRef<keel::Array<keel::usize>> dim_idxs,
    keel::Array<keel::usize>& lin_out,
    keel::Array<keel::usize>& out_dims
)
{
    const keel::usize n_idx = dim_idxs.size();
    const keel::usize src_ndim = src_dims.size();
    if (n_idx < 2)
        return false;

    keel::Array<keel::usize> src_strides;
    src_strides.reserve(n_idx);
    keel::usize stride = 1;
    keel::usize total_out = 1;
    for (keel::usize d = 0; d < n_idx; ++d) {
        keel::usize dim_size = 1;
        if (d + 1 == n_idx && src_ndim > n_idx) {
            for (keel::usize k = d; k < src_ndim; ++k)
                dim_size *= src_dims[k];
        } else if (d < src_ndim) {
            dim_size = src_dims[d];
        }
        total_out *= dim_idxs[d].size();
        src_strides.push_back(stride);
        stride *= dim_size;
    }

    lin_out.clear();
    lin_out.reserve(total_out);
    if (total_out > 0) {
        keel::Array<keel::usize> coords(n_idx, keel::usize{0});
        for (keel::usize out_k = 0; out_k < total_out; ++out_k) {
            keel::usize src_lin = 0;
            for (keel::usize d = 0; d < n_idx; ++d)
                src_lin += dim_idxs[d][coords[d]] * src_strides[d];
            lin_out.push_back(src_lin);
            for (keel::usize d = 0; d < n_idx; ++d) {
                if (++coords[d] < dim_idxs[d].size())
                    break;
                coords[d] = 0;
            }
        }
    }

    keel::usize out_ndim = n_idx;
    while (out_ndim > 2 && dim_idxs[out_ndim - 1].size() == 1)
        --out_ndim;
    out_dims.clear();
    out_dims.reserve(out_ndim);
    for (keel::usize d = 0; d < out_ndim; ++d)
        out_dims.push_back(dim_idxs[d].size());
    return true;
}

} // namespace stem::cas::toolbox
