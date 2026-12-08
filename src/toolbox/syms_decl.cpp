#include "stem/cas/toolbox/syms_decl.h"

#include "keel/format.h"
#include "keel/utf8.h"
#include "stem/cas/core/simplify.h"

namespace stem::cas::toolbox {

void extract_syms_vardecl_names(
    keel::ArrayRef<keel::StringRef> args,
    keel::Array<keel::String>& out
)
{
    auto is_flag = [](keel::StringRef s) noexcept {
        return s == "real" || s == "positive" || s == "negative"
            || s == "nonnegative" || s == "integer" || s == "clear";
    };
    auto push_tok_names = [&](keel::StringRef raw) {
        if (raw.empty() || is_flag(raw))
            return;
        const keel::usize lp = raw.find('(');
        if (lp == keel::kInvalidIndex) {
            out.push_back(keel::String::from(raw));
            return;
        }
        keel::StringRef fn = raw.substr(0, lp);
        while (!fn.empty() && fn.back() == ' ')
            fn.remove_suffix(1);
        if (!fn.empty())
            out.push_back(keel::String::from(fn));
        keel::usize rp = raw.rfind(')');
        if (rp == keel::kInvalidIndex || rp <= lp)
            rp = raw.size();
        keel::StringRef inside = raw.substr(lp + 1, rp - lp - 1);
        keel::usize p = 0;
        while (p < inside.size()) {
            keel::usize comma = inside.find(',', p);
            if (comma == keel::kInvalidIndex)
                comma = inside.size();
            keel::StringRef arg = inside.substr(p, comma - p);
            while (!arg.empty() && (arg.front() == ' ' || arg.front() == '\t'))
                arg.remove_prefix(1);
            while (!arg.empty() && (arg.back() == ' ' || arg.back() == '\t' || arg.back() == ')'))
                arg.remove_suffix(1);
            if (!arg.empty() && !is_flag(arg))
                out.push_back(keel::String::from(arg));
            p = (comma < inside.size()) ? comma + 1 : inside.size();
        }
    };

    keel::String joined;
    keel::i32 depth = 0;
    for (keel::usize i = 0; i < args.size(); ++i) {
        const keel::StringRef tok = args[i];
        if (depth > 0) {
            joined.append(tok);
            for (char c : tok) {
                if (c == '(') ++depth;
                else if (c == ')') --depth;
            }
            if (depth <= 0) {
                push_tok_names(joined.as_ref());
                joined.clear();
                depth = 0;
            }
            continue;
        }
        keel::i32 d = 0;
        for (char c : tok) {
            if (c == '(') ++d;
            else if (c == ')') --d;
        }
        if (d > 0) {
            joined = keel::String::from(tok);
            depth = d;
        } else {
            push_tok_names(tok);
        }
    }
    if (!joined.empty())
        push_tok_names(joined.as_ref());
}

bool execute_syms_command(
    Ctx& c,
    keel::ArrayRef<keel::StringRef> tokens,
    bool& cleared_out,
    keel::Array<SymsBinding>& bindings_out,
    ToolboxStatus& err
)
{
    cleared_out = false;
    bindings_out.clear();
    if (tokens.empty())
        return true;

    if (tokens.size() == 1) {
        keel::String tok = to_lower_ascii(trim_ascii(tokens[0]).as_ref());
        if (tok.as_ref() == "clear") {
            c.clear_assumptions();
            cleared_out = true;
            return true;
        }
    }

    bool has_trailing_domain = false;
    AssumeDomain trailing_dom = AssumeDomain::Any;
    bool trailing_clear = false;
    keel::usize var_end = tokens.size();
    if (tokens.size() >= 2) {
        if (parse_assume_domain(tokens[tokens.size() - 1], trailing_dom, trailing_clear)) {
            has_trailing_domain = true;
            var_end = tokens.size() - 1;
        }
    }

    keel::Array<keel::String> joined_tokens;
    {
        keel::String cur;
        keel::i32 depth = 0;
        for (keel::usize i = 0; i < var_end; ++i) {
            keel::String tok = trim_ascii(tokens[i]);
            if (depth > 0) {
                cur.append(tok);
                for (char ch : tok) {
                    if (ch == '(') ++depth;
                    else if (ch == ')') --depth;
                }
                if (depth <= 0) {
                    joined_tokens.push_back(keel::move(cur));
                    cur.clear();
                    depth = 0;
                }
                continue;
            }
            keel::i32 d = 0;
            for (char ch : tok) {
                if (ch == '(') ++d;
                else if (ch == ')') --d;
            }
            if (d > 0) {
                cur = keel::move(tok);
                depth = d;
            } else {
                joined_tokens.push_back(keel::move(tok));
            }
        }
        if (!cur.empty())
            joined_tokens.push_back(keel::move(cur));
    }

    auto has_binding = [&](keel::StringRef nm) -> bool {
        for (const auto& b : bindings_out)
            if (b.name.as_ref() == nm)
                return true;
        return false;
    };

    for (keel::usize i = 0; i < joined_tokens.size(); ++i) {
        const keel::String& raw_tok = joined_tokens[i];
        const keel::usize lp = raw_tok.as_ref().find('(');
        if (lp != keel::kInvalidIndex && !raw_tok.empty() && raw_tok.back() == ')') {
            keel::String fn_name = trim_ascii(raw_tok.as_ref().substr(0, lp));
            keel::String arg_body = trim_ascii(raw_tok.as_ref().substr(lp + 1, raw_tok.size() - lp - 2));
            if (!is_valid_identifier(fn_name.as_ref()) || arg_body.empty()) {
                err = {false, keel::String::from("invalidIdentifier"),
                       keel::format("syms: '{}' is not a valid variable name", raw_tok)};
                return false;
            }
            keel::Array<Expr> param_exprs;
            keel::usize pos = 0;
            while (pos <= arg_body.size()) {
                const keel::usize comma = arg_body.as_ref().find(',', pos);
                const keel::StringRef seg = (comma == keel::kInvalidIndex)
                                                ? arg_body.as_ref().substr(pos)
                                                : arg_body.as_ref().substr(pos, comma - pos);
                keel::String pname = trim_ascii(seg);
                if (!is_valid_identifier(pname.as_ref())) {
                    err = {false, keel::String::from("invalidIdentifier"),
                           keel::format("syms: '{}' is not a valid variable name", raw_tok)};
                    return false;
                }
                Expr psym = c.symbol(pname.as_ref());
                if (has_trailing_domain)
                    c.assume(pname.as_ref(), trailing_dom);
                if (!has_binding(pname.as_ref())) {
                    SymsBinding sb;
                    sb.name = pname.clone();
                    sb.expr = psym;
                    sb.is_fun = false;
                    bindings_out.push_back(keel::move(sb));
                }
                param_exprs.push_back(psym);
                if (comma == keel::kInvalidIndex)
                    break;
                pos = comma + 1;
            }
            Expr fn_expr = c.func(fn_name.as_ref(), param_exprs);
            SymsBinding fb;
            fb.name = keel::move(fn_name);
            fb.expr = fn_expr;
            fb.fun_params = keel::move(param_exprs);
            fb.is_fun = true;
            bindings_out.push_back(keel::move(fb));
            continue;
        }
        if (!is_valid_identifier(raw_tok.as_ref())) {
            err = {false, keel::String::from("invalidIdentifier"),
                   keel::format("syms: '{}' is not a valid variable name", raw_tok)};
            return false;
        }
        Expr s = c.symbol(raw_tok.as_ref());
        if (has_trailing_domain)
            c.assume(raw_tok.as_ref(), trailing_dom);
        SymsBinding sb;
        sb.name = raw_tok.clone();
        sb.expr = s;
        sb.is_fun = false;
        bindings_out.push_back(keel::move(sb));
    }
    return true;
}

bool expr_is_always(Ctx& c, Expr e)
{
    if (c.kind(e) == NodeKind::Func && c.child_count(e) == 2) {
        const keel::StringRef fn = c.func_name(e);
        const Expr diff = simplify(c, c.add({c.child(e, 0), c.neg(c.child(e, 1))}));
        if (fn == "__eq") return c.is_zero(diff);
        if (fn == "__ne") return !c.is_zero(diff);
        if (auto dv_res = c.eval_f64(diff); dv_res.is_ok()) {
            const keel::f64 dv = *dv_res;
            if (fn == "__lt") return dv < 0.0;
            if (fn == "__le") return dv <= 0.0;
            if (fn == "__gt") return dv > 0.0;
            if (fn == "__ge") return dv >= 0.0;
        }
        if (fn == "__gt") return c.is_assumed_positive(diff);
        if (fn == "__ge") return c.is_zero(diff) || c.is_assumed_positive(diff) || c.is_assumed_non_negative(diff);
        if (fn == "__lt") return c.is_assumed_negative(diff);
        if (fn == "__le") return c.is_zero(diff) || c.is_assumed_negative(diff);
    }
    return !c.is_zero(simplify(c, e));
}

void matrix_is_always(Ctx& c, const SymMatrix& m, keel::MutArrayRef<keel::u8> col_major_out)
{
    const keel::usize rows = m.rows();
    const keel::usize cols = m.cols();
    for (keel::usize col = 0; col < cols; ++col) {
        for (keel::usize r = 0; r < rows; ++r)
            col_major_out[col * rows + r] = expr_is_always(c, m(r, col)) ? keel::u8{1} : keel::u8{0};
    }
}

keel::String format_vectorized_function_source(
    Ctx& c,
    SymMatrix& m,
    keel::ArrayRef<keel::String> param_names,
    keel::ArrayRef<Expr> vec_from,
    keel::ArrayRef<keel::String> vec_to
)
{
    keel::Array<keel::String> ph_names;
    ph_names.reserve(vec_from.size());
    for (keel::usize i = 0; i < vec_from.size(); ++i) {
        keel::String ph = keel::format("__nk_mf_arg_{}__", i);
        Expr ph_sym = c.symbol(ph.as_ref());
        for (keel::usize r = 0; r < m.rows(); ++r)
            for (keel::usize col = 0; col < m.cols(); ++col)
                m(r, col) = c.subs(m(r, col), vec_from[i], ph_sym);
        ph_names.push_back(keel::move(ph));
    }

    auto vectorize_expr_str = [&](Expr e) -> keel::String {
        keel::String raw = c.to_string(e);
        for (keel::usize ri = 0; ri < ph_names.size(); ++ri) {
            keel::String next;
            keel::usize pos = 0;
            while (pos < raw.size()) {
                const keel::usize f = raw.as_ref().find(ph_names[ri].as_ref(), pos);
                if (f == keel::kInvalidIndex) {
                    next.append(raw.as_ref().substr(pos));
                    break;
                }
                next.append(raw.as_ref().substr(pos, f - pos));
                next.append(vec_to[ri]);
                pos = f + ph_names[ri].size();
            }
            raw = keel::move(next);
        }
        keel::String out;
        out.reserve(raw.size() + 16);
        for (keel::usize i = 0; i < raw.size(); ++i) {
            const char ch = raw[i];
            if ((ch == '*' || ch == '/' || ch == '^') && (i == 0 || raw[i - 1] != '.')) {
                out.push_back('.');
                out.push_back(ch);
            } else if (keel::is_ascii_alpha(ch) || ch == '_') {
                keel::usize j = i + 1;
                while (j < raw.size() && (keel::is_ascii_alnum(raw[j]) || raw[j] == '_'))
                    ++j;
                const keel::StringRef id = raw.as_ref().substr(i, j - i);
                if (id == "I")
                    out.append("1i");
                else if (id == "oo")
                    out.append("inf");
                else
                    out.append(id);
                i = j - 1;
            } else {
                out.push_back(ch);
            }
        }
        return out;
    };

    keel::String src = keel::String::from("@(");
    for (keel::usize i = 0; i < param_names.size(); ++i) {
        if (i > 0)
            src.append(",");
        src.append(param_names[i]);
    }
    src.append(") ");
    if (m.rows() == 1 && m.cols() == 1) {
        src.append(vectorize_expr_str(m(0, 0)));
    } else {
        src.push_back('[');
        for (keel::usize r = 0; r < m.rows(); ++r) {
            if (r > 0)
                src.append("; ");
            for (keel::usize col = 0; col < m.cols(); ++col) {
                if (col > 0)
                    src.append(", ");
                src.append(vectorize_expr_str(m(r, col)));
            }
        }
        src.push_back(']');
    }
    return src;
}

} // namespace stem::cas::toolbox
