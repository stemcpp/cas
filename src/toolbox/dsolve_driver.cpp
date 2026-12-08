#include "stem/cas/toolbox/dsolve_driver.h"

#include "keel/complex.h"
#include "keel/format.h"
#include "keel/math.h"
#include "keel/number.h"
#include "keel/utf8.h"
#include "stem/cas/core/simplify.h"
#include "stem/cas/core/symsolve.h"
#include "stem/cas/linalg/symmatrix.h"
#include "stem/cas/ode/dsolve.h"
#include "stem/cas/transform/laplace.h"

namespace stem::cas::toolbox {

namespace {

struct ParsedDsolveIc {
    keel::i32 order = 0;
    Expr x0;
    Expr val;
};

bool extract_linear_in_sym(
    Ctx& c,
    Expr expr,
    Expr sym,
    Expr& coeff_out,
    Expr& rest_out
)
{
    Expr coeff = c.simplify(c.diff(expr, sym));
    if (expr_mentions_symbol(c, coeff, sym))
        return false;
    Expr rest = c.simplify(c.add({expr, c.neg(c.mul({coeff, sym}))}));
    if (expr_mentions_symbol(c, rest, sym))
        return false;
    coeff_out = coeff;
    rest_out = rest;
    return true;
}

bool find_top_level_eq(keel::StringRef s, keel::usize& pos_out, keel::usize& len_out) noexcept
{
    keel::i32 depth = 0;
    for (keel::usize i = 0; i < s.size(); ++i) {
        if (s[i] == '(' || s[i] == '[')
            ++depth;
        else if (s[i] == ')' || s[i] == ']')
            --depth;
        else if (depth == 0 && s[i] == '=') {
            if (i > 0 && (s[i - 1] == '<' || s[i - 1] == '>' || s[i - 1] == '~' || s[i - 1] == '!'))
                continue;
            pos_out = i;
            len_out = (i + 1 < s.size() && s[i + 1] == '=') ? 2 : 1;
            return true;
        }
    }
    return false;
}

bool parse_deriv_ident(keel::StringRef id, keel::i32& order_out, keel::String& dep_out)
{
    if (id.size() < 2 || id[0] != 'D')
        return false;
    keel::usize pos = 1;
    keel::i32 ord = 0;
    while (pos < id.size() && keel::is_ascii_digit(id[pos])) {
        ord = ord * 10 + (id[pos] - '0');
        ++pos;
    }
    if (pos >= id.size())
        return false;
    keel::StringRef dep = id.substr(pos);
    if (!is_valid_identifier(dep))
        return false;
    if (pos == 1)
        ord = 1;
    if (ord < 1 || ord > 12)
        return false;
    order_out = ord;
    dep_out = keel::String::from(dep);
    return true;
}

bool try_parse_ic_clause(
    Ctx& c,
    keel::StringRef clause,
    keel::String& dep_out,
    ParsedDsolveIc& ic_out,
    ToolboxStatus& err
)
{
    keel::usize eq_pos = 0;
    keel::usize eq_len = 0;
    if (!find_top_level_eq(clause, eq_pos, eq_len))
        return false;
    keel::String lhs = trim_ascii(clause.substr(0, eq_pos));
    keel::String rhs = trim_ascii(clause.substr(eq_pos + eq_len));
    if (lhs.empty() || rhs.empty() || lhs.back() != ')')
        return false;
    const keel::usize lp = lhs.as_ref().find('(');
    if (lp == keel::kInvalidIndex || lp == 0)
        return false;
    keel::i32 depth = 0;
    for (keel::usize i = lp; i < lhs.size(); ++i) {
        if (lhs[i] == '(') ++depth;
        else if (lhs[i] == ')') --depth;
        if (depth == 0 && i + 1 < lhs.size())
            return false;
    }
    keel::String head = trim_ascii(lhs.as_ref().substr(0, lp));
    keel::String arg_str = trim_ascii(lhs.as_ref().substr(lp + 1, lhs.size() - lp - 2));
    if (!is_valid_identifier(head.as_ref()) || arg_str.empty())
        return false;
    keel::i32 ord = 0;
    keel::String dep;
    if (!parse_deriv_ident(head.as_ref(), ord, dep)) {
        ord = 0;
        dep = keel::move(head);
    }
    Expr x0_e;
    Expr val_e;
    if (!parse_expr_flexible(c, arg_str.as_ref(), "dsolve", x0_e, err) ||
        !parse_expr_flexible(c, rhs.as_ref(), "dsolve", val_e, err))
        return false;
    ic_out.order = ord;
    ic_out.x0 = x0_e;
    ic_out.val = val_e;
    if (dep_out.empty())
        dep_out = keel::move(dep);
    return true;
}

keel::String strip_dep_call_arg(keel::StringRef s, keel::StringRef dep, keel::StringRef indep)
{
    keel::String pattern = keel::format("{}({})", dep, indep);
    keel::String out;
    keel::usize pos = 0;
    while (pos < s.size()) {
        const keel::usize found = s.substr(pos).find(pattern.as_ref());
        if (found == keel::kInvalidIndex) {
            out.append(s.substr(pos));
            break;
        }
        const keel::usize abs_pos = pos + found;
        const bool prev_ident = (abs_pos > 0) && (keel::is_ascii_alnum(s[abs_pos - 1]) || s[abs_pos - 1] == '_');
        if (!prev_ident) {
            out.append(s.substr(pos, found));
            out.append(dep);
            pos = abs_pos + pattern.size();
        } else {
            out.append(s.substr(pos, found + 1));
            pos = abs_pos + 1;
        }
    }
    return out;
}

bool solve_parsed_ode_expr(
    Ctx& c,
    Expr eq,
    keel::StringRef dep_name,
    Expr x_sym,
    keel::i32 max_order,
    keel::ArrayRef<ParsedDsolveIc> ics,
    Expr& sol_out,
    ToolboxStatus& err
)
{
    Expr y_sym = c.symbol(dep_name);
    auto deriv_sym = [&](keel::i32 k) -> Expr {
        if (k == 0)
            return y_sym;
        if (k == 1)
            return c.symbol(keel::format("D{}", dep_name).as_ref());
        return c.symbol(keel::format("D{}{}", k, dep_name).as_ref());
    };

    auto apply_boundary_ics = [&](Expr general_sol) -> Expr {
        if (ics.empty())
            return general_sol;
        keel::Array<Expr> const_vars;
        for (keel::i32 k = 1; k <= max_order; ++k) {
            Expr ck = c.symbol(keel::format("C{}", k).as_ref());
            if (expr_mentions_symbol(c, general_sol, ck))
                const_vars.push_back(ck);
        }
        if (const_vars.empty() || ics.size() < const_vars.size())
            return general_sol;
        keel::Array<Expr> ic_eqs;
        for (keel::usize i = 0; i < ics.size(); ++i) {
            Expr d = general_sol;
            for (keel::i32 k = 0; k < ics[i].order; ++k)
                d = c.diff(d, x_sym);
            Expr at_x0 = c.simplify(c.subs(d, x_sym, ics[i].x0));
            ic_eqs.push_back(c.add({at_x0, c.neg(ics[i].val)}));
        }
        auto sol = solve_system(c, ic_eqs, const_vars);
        if (sol.empty() || sol[0].size() != const_vars.size())
            return general_sol;
        Expr res = general_sol;
        for (keel::usize i = 0; i < const_vars.size(); ++i)
            res = c.subs(res, const_vars[i], sol[0][i]);
        return c.simplify(res);
    };

    if (max_order == 1) {
        Expr a1;
        Expr rest;
        if (!extract_linear_in_sym(c, eq, deriv_sym(1), a1, rest) || c.is_zero(a1)) {
            err = {false, keel::String::from("failed"),
                   keel::String::from("dsolve: could not isolate 1st derivative")};
            return false;
        }
        Expr rhs = c.simplify(c.neg(c.div(rest, a1)));
        OdeResult res;
        if (ics.size() == 1 && ics[0].order == 0) {
            res = dsolve1_ivp(c, rhs, x_sym, y_sym, ics[0].x0, ics[0].val);
            if (!res.is_proved()) {
                OdeResult gen = dsolve1(c, rhs, x_sym, y_sym);
                if (gen.is_proved()) {
                    sol_out = apply_boundary_ics(gen.y);
                    return true;
                }
            }
        } else {
            res = dsolve1(c, rhs, x_sym, y_sym);
        }
        if (!res.is_proved()) {
            err = {false, keel::String::from("failed"),
                   keel::format("dsolve: could not solve 1st-order ODE ({})", res.reason)};
            return false;
        }
        sol_out = res.y;
        return true;
    }

    if (max_order == 2) {
        Expr a2;
        Expr r2;
        if (!extract_linear_in_sym(c, eq, deriv_sym(2), a2, r2) || c.is_zero(a2)) {
            err = {false, keel::String::from("failed"),
                   keel::String::from("dsolve: could not isolate 2nd derivative")};
            return false;
        }
        Expr a1;
        Expr r1;
        Expr a0;
        Expr r0;
        const bool is_lin = extract_linear_in_sym(c, r2, deriv_sym(1), a1, r1) &&
                            extract_linear_in_sym(c, r1, y_sym, a0, r0);
        if (is_lin) {
            Expr f = c.simplify(c.neg(r0));
            bool has_same_point_ivp = false;
            Expr x0;
            Expr y0;
            Expr dy0;
            if (ics.size() == 2) {
                keel::i32 i0 = -1;
                keel::i32 i1 = -1;
                for (keel::i32 k = 0; k < 2; ++k) {
                    if (ics[k].order == 0) i0 = k;
                    else if (ics[k].order == 1) i1 = k;
                }
                if (i0 >= 0 && i1 >= 0 && c.is_zero(c.simplify(c.add({ics[i0].x0, c.neg(ics[i1].x0)})))) {
                    has_same_point_ivp = true;
                    x0 = ics[i0].x0;
                    y0 = ics[i0].val;
                    dy0 = ics[i1].val;
                }
            }
            OdeResult res;
            if (has_same_point_ivp) {
                res = dsolve2_linear_ivp(c, a2, a1, a0, f, x_sym, x0, y0, dy0);
                if (!res.is_proved())
                    res = dsolve2_euler_cauchy_ivp(c, a2, a1, a0, f, x_sym, x0, y0, dy0);
                if (!res.is_proved())
                    res = dsolve2_special_ivp(c, a2, a1, a0, f, x_sym, x0, y0, dy0);
                if (!res.is_proved()) {
                    keel::Array<Expr> cf = {a2, a1, a0};
                    keel::Array<Expr> iv = {y0, dy0};
                    res = dsolve_n_linear_ivp(c, cf, f, x_sym, x0, iv);
                }
            } else {
                res = dsolve2_linear(c, a2, a1, a0, f, x_sym);
                if (!res.is_proved())
                    res = dsolve2_euler_cauchy(c, a2, a1, a0, f, x_sym);
                if (!res.is_proved())
                    res = dsolve2_special(c, a2, a1, a0, f, x_sym);
                if (!res.is_proved()) {
                    keel::Array<Expr> cf = {a2, a1, a0};
                    res = dsolve_n_linear(c, cf, f, x_sym);
                }
                if (res.is_proved() && !ics.empty())
                    res.y = apply_boundary_ics(res.y);
            }
            if (!res.is_proved()) {
                err = {false, keel::String::from("failed"),
                       keel::format("dsolve: could not solve 2nd-order ODE ({})", res.reason)};
                return false;
            }
            sol_out = res.y;
            return true;
        }
        Expr dy_sym = deriv_sym(1);
        Expr rhs = c.simplify(c.neg(c.div(r2, a2)));
        OdeResult res;
        if (ics.size() == 2) {
            keel::i32 i0 = -1;
            keel::i32 i1 = -1;
            for (keel::i32 k = 0; k < 2; ++k) {
                if (ics[k].order == 0) i0 = k;
                else if (ics[k].order == 1) i1 = k;
            }
            if (i0 >= 0 && i1 >= 0)
                res = dsolve2_nonlinear_ivp(c, rhs, x_sym, y_sym, dy_sym, ics[i0].x0, ics[i0].val, ics[i1].val);
        }
        if (!res.is_proved())
            res = dsolve2_nonlinear(c, rhs, x_sym, y_sym, dy_sym);
        if (!res.is_proved()) {
            err = {false, keel::String::from("failed"),
                   keel::format("dsolve: could not solve 2nd-order nonlinear ODE ({})", res.reason)};
            return false;
        }
        sol_out = res.y;
        return true;
    }

    keel::Array<Expr> cf;
    cf.reserve(keel::as<keel::usize>(max_order + 1));
    Expr cur = eq;
    for (keel::i32 k = max_order; k >= 0; --k) {
        Expr ck;
        Expr rk;
        if (!extract_linear_in_sym(c, cur, deriv_sym(k), ck, rk)) {
            err = {false, keel::String::from("failed"),
                   keel::String::from("dsolve: higher-order nonlinear ODE not supported")};
            return false;
        }
        cf.push_back(ck);
        cur = rk;
    }
    Expr f = c.simplify(c.neg(cur));
    OdeResult res;
    if (keel::as<keel::i32>(ics.size()) == max_order) {
        keel::Array<Expr> init_vals(keel::as<keel::usize>(max_order));
        keel::Array<bool> seen(keel::as<keel::usize>(max_order), false);
        bool same_x0 = true;
        Expr x0 = ics[0].x0;
        for (const auto& ic : ics) {
            if (ic.order < 0 || ic.order >= max_order || seen[keel::as<keel::usize>(ic.order)]) {
                same_x0 = false;
                break;
            }
            if (!c.is_zero(c.simplify(c.add({ic.x0, c.neg(x0)})))) {
                same_x0 = false;
                break;
            }
            seen[keel::as<keel::usize>(ic.order)] = true;
            init_vals[keel::as<keel::usize>(ic.order)] = ic.val;
        }
        if (same_x0)
            res = dsolve_n_linear_ivp(c, cf, f, x_sym, x0, init_vals);
    }
    if (!res.is_proved()) {
        res = dsolve_n_linear(c, cf, f, x_sym);
        if (res.is_proved() && !ics.empty())
            res.y = apply_boundary_ics(res.y);
    }
    if (!res.is_proved()) {
        err = {false, keel::String::from("failed"),
               keel::format("dsolve: N-th order ODE solve failed ({})", res.reason)};
        return false;
    }
    sol_out = res.y;
    return true;
}

DsolveDriverResult solve_ode_system(
    Ctx& c,
    keel::ArrayRef<Expr> ode_eqs,
    keel::ArrayRef<keel::String> dep_names,
    keel::ArrayRef<keel::i32> max_orders,
    Expr x_sym,
    keel::ArrayRef<keel::Array<ParsedDsolveIc>> per_dep_ics
)
{
    DsolveDriverResult out;
    const keel::usize m = dep_names.size();
    if (m < 2 || ode_eqs.size() != m || max_orders.size() != m || per_dep_ics.size() != m)
        return out;

    auto dep_deriv_sym = [&](keel::usize idx, keel::i32 ord) -> Expr {
        if (ord == 0)
            return c.symbol(dep_names[idx].as_ref());
        if (ord == 1)
            return c.symbol(keel::format("D{}", dep_names[idx]).as_ref());
        return c.symbol(keel::format("D{}{}", ord, dep_names[idx]).as_ref());
    };

    auto eq_mentions_dep = [&](Expr eq, keel::usize idx) -> bool {
        for (keel::i32 ord = 0; ord <= max_orders[idx]; ++ord) {
            if (expr_mentions_symbol(c, eq, dep_deriv_sym(idx, ord)))
                return true;
        }
        return false;
    };

    // Path A: Decoupled system
    {
        keel::Array<keel::i32> eq_for_dep(m, -1);
        bool decoupled = true;
        for (keel::usize i = 0; i < m; ++i) {
            keel::i32 owner = -1;
            for (keel::usize k = 0; k < m; ++k) {
                if (eq_mentions_dep(ode_eqs[i], k)) {
                    if (owner >= 0) {
                        decoupled = false;
                        break;
                    }
                    owner = keel::as<keel::i32>(k);
                }
            }
            if (!decoupled || owner < 0 || eq_for_dep[keel::as<keel::usize>(owner)] >= 0) {
                decoupled = false;
                break;
            }
            eq_for_dep[keel::as<keel::usize>(owner)] = keel::as<keel::i32>(i);
        }

        if (decoupled) {
            keel::i32 next_const = 1;
            for (keel::usize k = 0; k < m; ++k) {
                Expr sol;
                const keel::usize eq_idx = keel::as<keel::usize>(eq_for_dep[k]);
                if (!solve_parsed_ode_expr(c, ode_eqs[eq_idx], dep_names[k].as_ref(), x_sym,
                                           max_orders[k], per_dep_ics[k].as_ref(), sol, out.err)) {
                    out.handled = true;
                    out.ok = false;
                    return out;
                }
                keel::Array<Expr> found_consts;
                for (keel::i32 ci = 1; ci <= max_orders[k] + 2; ++ci) {
                    Expr ck = c.symbol(keel::format("C{}", ci).as_ref());
                    if (expr_mentions_symbol(c, sol, ck))
                        found_consts.push_back(ck);
                }
                if (!found_consts.empty()) {
                    keel::Array<Expr> tmp_consts;
                    tmp_consts.reserve(found_consts.size());
                    for (keel::usize j = 0; j < found_consts.size(); ++j) {
                        Expr tmp = c.symbol(keel::format("_nk_dsolve_c_{}_{}", k, j).as_ref());
                        sol = c.subs(sol, found_consts[j], tmp);
                        tmp_consts.push_back(tmp);
                    }
                    for (keel::usize j = 0; j < tmp_consts.size(); ++j) {
                        sol = c.subs(sol, tmp_consts[j], c.symbol(keel::format("C{}", next_const++).as_ref()));
                    }
                }
                out.field_names.push_back(dep_names[k].clone());
                out.field_vals.push_back(sol);
            }
            out.handled = true;
            out.ok = true;
            out.is_struct = true;
            return out;
        }
    }

    // Path B: Coupled linear constant-coefficient system (1st or 2nd order per variable)
    keel::Array<keel::usize> state_offsets(m, keel::usize{0});
    keel::Array<Expr> state_syms;
    keel::Array<Expr> high_syms;
    high_syms.reserve(m);
    for (keel::usize k = 0; k < m; ++k) {
        if (max_orders[k] < 1 || max_orders[k] > 2)
            return out;
        state_offsets[k] = state_syms.size();
        state_syms.push_back(dep_deriv_sym(k, 0));
        if (max_orders[k] == 2)
            state_syms.push_back(dep_deriv_sym(k, 1));
        high_syms.push_back(dep_deriv_sym(k, max_orders[k]));
    }
    const keel::usize n_states = state_syms.size();

    auto mentions_any_state_or_high = [&](Expr e) -> bool {
        for (const Expr s : high_syms)
            if (expr_mentions_symbol(c, e, s))
                return true;
        for (const Expr s : state_syms)
            if (expr_mentions_symbol(c, e, s))
                return true;
        return false;
    };

    SymMatrix mat_m(m, m, c.zero());
    SymMatrix mat_k(m, n_states, c.zero());
    SymMatrix f_raw(m, 1, c.zero());
    for (keel::usize i = 0; i < m; ++i) {
        Expr rem = ode_eqs[i];
        for (keel::usize j = 0; j < m; ++j) {
            Expr coeff;
            Expr rest;
            if (!extract_linear_in_sym(c, rem, high_syms[j], coeff, rest))
                return out;
            if (expr_mentions_symbol(c, coeff, x_sym) || mentions_any_state_or_high(coeff))
                return out;
            mat_m.at(i, j) = coeff;
            rem = rest;
        }
        for (keel::usize l = 0; l < n_states; ++l) {
            Expr coeff;
            Expr rest;
            if (!extract_linear_in_sym(c, rem, state_syms[l], coeff, rest))
                return out;
            if (expr_mentions_symbol(c, coeff, x_sym) || mentions_any_state_or_high(coeff))
                return out;
            mat_k.at(i, l) = c.simplify(c.neg(coeff));
            rem = rest;
        }
        if (mentions_any_state_or_high(rem))
            return out;
        f_raw.at(i, 0) = c.simplify(c.neg(rem));
    }

    const auto m_inv_res = inv(c, mat_m);
    if (!m_inv_res.is_ok() || m_inv_res->empty())
        return out;
    const auto a_top_res = m_inv_res->mul(c, mat_k);
    const auto f_top_res = m_inv_res->mul(c, f_raw);
    if (!a_top_res.is_ok() || !f_top_res.is_ok())
        return out;
    const SymMatrix& a_top = *a_top_res;
    const SymMatrix& f_top = *f_top_res;

    SymMatrix a_sys(n_states, n_states, c.zero());
    keel::Array<Expr> f_sys(n_states, c.zero());
    bool has_forcing = false;
    for (keel::usize k = 0; k < m; ++k) {
        const keel::usize off = state_offsets[k];
        const keel::usize target_row = (max_orders[k] == 1) ? off : (off + 1);
        if (max_orders[k] == 2)
            a_sys.at(off, off + 1) = c.one();
        for (keel::usize l = 0; l < n_states; ++l)
            a_sys.at(target_row, l) = c.simplify(a_top.at(k, l));
        f_sys[target_row] = c.simplify(f_top.at(k, 0));
        if (!c.is_zero(f_sys[target_row]))
            has_forcing = true;
    }

    bool has_complete_ivp = true;
    bool have_x0 = false;
    Expr common_x0;
    keel::Array<Expr> z0(n_states);
    for (keel::usize k = 0; k < m && has_complete_ivp; ++k) {
        const keel::usize off = state_offsets[k];
        for (keel::i32 ord = 0; ord < max_orders[k]; ++ord) {
            bool found_ord = false;
            for (const auto& ic : per_dep_ics[k]) {
                if (ic.order == ord) {
                    if (!have_x0) {
                        common_x0 = ic.x0;
                        have_x0 = true;
                    } else if (!c.is_zero(c.simplify(c.add({ic.x0, c.neg(common_x0)})))) {
                        has_complete_ivp = false;
                        break;
                    }
                    z0[off + keel::as<keel::usize>(ord)] = ic.val;
                    found_ord = true;
                    break;
                }
            }
            if (!found_ord) {
                has_complete_ivp = false;
                break;
            }
        }
    }

    // Sylvester 2-DOF undamped 2nd-order closed-form fast path
    if (m == 2 && max_orders[0] == 2 && max_orders[1] == 2 && !has_forcing &&
        c.is_zero(a_sys.at(1, 1)) && c.is_zero(a_sys.at(1, 3)) &&
        c.is_zero(a_sys.at(3, 1)) && c.is_zero(a_sys.at(3, 3))) {
        const Expr k00 = a_sys.at(1, 0);
        const Expr k01 = a_sys.at(1, 2);
        const Expr k10 = a_sys.at(3, 0);
        const Expr k11 = a_sys.at(3, 2);
        const Expr tr = c.simplify(c.add({k00, k11}));
        const Expr dt = c.simplify(c.add({c.mul({k00, k11}), c.neg(c.mul({k01, k10}))}));
        const Expr disc = c.simplify(c.add({c.pow(tr, c.number(keel::i64{2})),
                                            c.mul({c.number(keel::i64{-4}), dt})}));
        keel::c64 disc_num;
        if (eval_complex_expr_rec(c, disc, disc_num) &&
            keel::abs(disc_num.imag()) < 1e-12 && disc_num.real() > 1e-15) {
            const Expr half = c.number(Rational(keel::i64{1}, BigInt(keel::i64{2})));
            const Expr sqrt_disc = c.simplify(c.pow(disc, half));
            const Expr mu1 = c.simplify(c.mul({half, c.add({tr, sqrt_disc})}));
            const Expr mu2 = c.simplify(c.mul({half, c.add({tr, c.neg(sqrt_disc)})}));

            const Expr p1_00 = c.simplify(c.div(c.add({k00, c.neg(mu2)}), sqrt_disc));
            const Expr p1_01 = c.simplify(c.div(k01, sqrt_disc));
            const Expr p1_10 = c.simplify(c.div(k10, sqrt_disc));
            const Expr p1_11 = c.simplify(c.div(c.add({k11, c.neg(mu2)}), sqrt_disc));

            const Expr p2_00 = c.simplify(c.div(c.add({mu1, c.neg(k00)}), sqrt_disc));
            const Expr p2_01 = c.simplify(c.div(c.neg(k01), sqrt_disc));
            const Expr p2_10 = c.simplify(c.div(c.neg(k10), sqrt_disc));
            const Expr p2_11 = c.simplify(c.div(c.add({mu1, c.neg(k11)}), sqrt_disc));

            const Expr tau = has_complete_ivp
                                 ? c.simplify(c.add({x_sym, c.neg(common_x0)}))
                                 : x_sym;

            auto mode_pair = [&](Expr mu, Expr& c_mode, Expr& s_mode) -> bool {
                keel::c64 mu_num;
                if (!eval_complex_expr_rec(c, mu, mu_num) || keel::abs(mu_num.imag()) > 1e-12)
                    return false;
                if (mu_num.real() < -1e-15) {
                    const Expr w = c.pow(c.simplify(c.neg(mu)), half);
                    const Expr wt = c.mul({w, tau});
                    c_mode = c.func("cos", wt);
                    s_mode = c.div(c.func("sin", wt), w);
                } else if (mu_num.real() > 1e-15) {
                    const Expr a = c.pow(mu, half);
                    const Expr at = c.mul({a, tau});
                    c_mode = c.func("cosh", at);
                    s_mode = c.div(c.func("sinh", at), a);
                } else {
                    c_mode = c.one();
                    s_mode = tau;
                }
                return true;
            };

            Expr c1_mode;
            Expr s1_mode;
            Expr c2_mode;
            Expr s2_mode;
            if (mode_pair(mu1, c1_mode, s1_mode) && mode_pair(mu2, c2_mode, s2_mode)) {
                const Expr q0_0 = has_complete_ivp ? z0[0] : c.symbol("C1");
                const Expr v0_0 = has_complete_ivp ? z0[1] : c.symbol("C2");
                const Expr q0_1 = has_complete_ivp ? z0[2] : c.symbol("C3");
                const Expr v0_1 = has_complete_ivp ? z0[3] : c.symbol("C4");

                const Expr a1_0 = c.simplify(c.add({c.mul({p1_00, q0_0}), c.mul({p1_01, q0_1})}));
                const Expr a2_0 = c.simplify(c.add({c.mul({p2_00, q0_0}), c.mul({p2_01, q0_1})}));
                const Expr b1_0 = c.simplify(c.add({c.mul({p1_00, v0_0}), c.mul({p1_01, v0_1})}));
                const Expr b2_0 = c.simplify(c.add({c.mul({p2_00, v0_0}), c.mul({p2_01, v0_1})}));

                const Expr a1_1 = c.simplify(c.add({c.mul({p1_10, q0_0}), c.mul({p1_11, q0_1})}));
                const Expr a2_1 = c.simplify(c.add({c.mul({p2_10, q0_0}), c.mul({p2_11, q0_1})}));
                const Expr b1_1 = c.simplify(c.add({c.mul({p1_10, v0_0}), c.mul({p1_11, v0_1})}));
                const Expr b2_1 = c.simplify(c.add({c.mul({p2_10, v0_0}), c.mul({p2_11, v0_1})}));

                const Expr sol0 = c.add({c.mul({a1_0, c1_mode}), c.mul({a2_0, c2_mode}),
                                         c.mul({b1_0, s1_mode}), c.mul({b2_0, s2_mode})});
                const Expr sol1 = c.add({c.mul({a1_1, c1_mode}), c.mul({a2_1, c2_mode}),
                                         c.mul({b1_1, s1_mode}), c.mul({b2_1, s2_mode})});

                out.field_names.push_back(dep_names[0].clone());
                out.field_names.push_back(dep_names[1].clone());
                out.field_vals.push_back(sol0);
                out.field_vals.push_back(sol1);
                out.handled = true;
                out.ok = true;
                out.is_struct = true;
                return out;
            }
        }
    }

    OdeSystemResult sys_res;
    if (has_complete_ivp) {
        sys_res = has_forcing
                      ? dsolve_system1_linear_ivp(c, a_sys, f_sys, x_sym, common_x0, z0)
                      : dsolve_system1_linear_ivp(c, a_sys, x_sym, common_x0, z0);
    } else {
        sys_res = has_forcing
                      ? dsolve_system1_linear(c, a_sys, f_sys, x_sym)
                      : dsolve_system1_linear(c, a_sys, x_sym);
    }

    if (sys_res.is_proved() && sys_res.y.size() == n_states) {
        for (keel::usize k = 0; k < m; ++k) {
            out.field_names.push_back(dep_names[k].clone());
            out.field_vals.push_back(sys_res.y[state_offsets[k]]);
        }
        out.handled = true;
        out.ok = true;
        out.is_struct = true;
        return out;
    }

    return out;
}

void scan_sym_ode_diffs_all(
    const Ctx& c,
    Expr e,
    keel::Array<keel::String>& dep_names,
    keel::Array<keel::i32>& max_orders,
    Expr& indep_sym
)
{
    if (e.is_null())
        return;
    if (c.kind(e) == NodeKind::Func && c.func_name(e) == "diff" &&
        (c.child_count(e) == 2 || c.child_count(e) == 3)) {
        const Expr target = c.child(e, 0);
        const Expr var = c.child(e, 1);
        if (c.kind(target) == NodeKind::Func && c.child_count(target) == 1 &&
            c.kind(var) == NodeKind::Symbol && c.child(target, 0) == var) {
            keel::i32 ord = 1;
            if (c.child_count(e) == 3 && c.kind(c.child(e, 2)) == NodeKind::Number) {
                if (auto k_res = c.number_value(c.child(e, 2)).to_i64(); k_res.is_ok())
                    ord = keel::as<keel::i32>(*k_res);
            }
            if (indep_sym.is_null())
                indep_sym = var;
            if (var == indep_sym) {
                const keel::StringRef dep = c.func_name(target);
                keel::usize idx = dep_names.size();
                for (keel::usize k = 0; k < dep_names.size(); ++k) {
                    if (dep_names[k].as_ref() == dep) {
                        idx = k;
                        break;
                    }
                }
                if (idx == dep_names.size()) {
                    dep_names.push_back(keel::String::from(dep));
                    max_orders.push_back(ord);
                } else if (ord > max_orders[idx]) {
                    max_orders[idx] = ord;
                }
            }
            return;
        }
    }
    for (keel::usize i = 0; i < c.child_count(e); ++i)
        scan_sym_ode_diffs_all(c, c.child(e, i), dep_names, max_orders, indep_sym);
}

Expr replace_sym_ode_funcs(Ctx& c, Expr e, keel::StringRef dep_name, Expr indep_sym)
{
    if (e.is_null())
        return e;
    const NodeKind k = c.kind(e);
    if (k == NodeKind::Func) {
        const keel::StringRef fn = c.func_name(e);
        if (fn == "diff" && (c.child_count(e) == 2 || c.child_count(e) == 3)) {
            const Expr target = c.child(e, 0);
            const Expr var = c.child(e, 1);
            if (c.kind(target) == NodeKind::Func && c.child_count(target) == 1 &&
                c.func_name(target) == dep_name && var == indep_sym && c.child(target, 0) == indep_sym) {
                keel::i32 ord = 1;
                if (c.child_count(e) == 3 && c.kind(c.child(e, 2)) == NodeKind::Number) {
                    if (auto kv_res = c.number_value(c.child(e, 2)).to_i64(); kv_res.is_ok())
                        ord = keel::as<keel::i32>(*kv_res);
                }
                if (ord == 1)
                    return c.symbol(keel::format("D{}", dep_name).as_ref());
                return c.symbol(keel::format("D{}{}", ord, dep_name).as_ref());
            }
        }
        if (fn == dep_name && c.child_count(e) == 1 && c.child(e, 0) == indep_sym)
            return c.symbol(dep_name);
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(replace_sym_ode_funcs(c, c.child(e, i), dep_name, indep_sym));
        return c.func(fn, kids);
    }
    if (k == NodeKind::Add || k == NodeKind::Mul) {
        keel::Array<Expr> kids;
        kids.reserve(c.child_count(e));
        for (keel::usize i = 0; i < c.child_count(e); ++i)
            kids.push_back(replace_sym_ode_funcs(c, c.child(e, i), dep_name, indep_sym));
        return (k == NodeKind::Add) ? c.add(kids) : c.mul(kids);
    }
    if (k == NodeKind::Pow) {
        return c.pow(replace_sym_ode_funcs(c, c.child(e, 0), dep_name, indep_sym),
                     replace_sym_ode_funcs(c, c.child(e, 1), dep_name, indep_sym));
    }
    return e;
}

bool try_match_sym_ic(const Ctx& c, Expr eq, keel::StringRef dep_name, Expr indep_sym, ParsedDsolveIc& ic_out) noexcept
{
    if (c.kind(eq) != NodeKind::Func || c.func_name(eq) != "__eq" || c.child_count(eq) != 2)
        return false;
    auto match_side = [&](Expr side, Expr other) noexcept -> bool {
        if (c.kind(side) == NodeKind::Func && c.func_name(side) == dep_name &&
            c.child_count(side) == 1 && c.child(side, 0) != indep_sym) {
            ic_out.order = 0;
            ic_out.x0 = c.child(side, 0);
            ic_out.val = other;
            return true;
        }
        if (c.kind(side) == NodeKind::Func && c.func_name(side) == "subs" &&
            c.child_count(side) == 3) {
            const Expr inner = c.child(side, 0);
            const Expr var = c.child(side, 1);
            const Expr x0 = c.child(side, 2);
            if (var == indep_sym && x0 != indep_sym &&
                c.kind(inner) == NodeKind::Func && c.func_name(inner) == "diff" &&
                (c.child_count(inner) == 2 || c.child_count(inner) == 3) &&
                c.child(inner, 1) == indep_sym) {
                const Expr target = c.child(inner, 0);
                if (c.kind(target) == NodeKind::Func && c.func_name(target) == dep_name &&
                    c.child_count(target) == 1 && c.child(target, 0) == indep_sym) {
                    keel::i32 ord = 1;
                    if (c.child_count(inner) == 3 && c.kind(c.child(inner, 2)) == NodeKind::Number) {
                        if (auto kv_res = c.number_value(c.child(inner, 2)).to_i64(); kv_res.is_ok())
                            ord = keel::as<keel::i32>(*kv_res);
                    }
                    ic_out.order = ord;
                    ic_out.x0 = x0;
                    ic_out.val = other;
                    return true;
                }
            }
        }
        if (c.kind(side) == NodeKind::Func && c.func_name(side) == "diff" &&
            (c.child_count(side) == 2 || c.child_count(side) == 3)) {
            const Expr target = c.child(side, 0);
            const Expr x0 = c.child(side, 1);
            if (c.kind(target) == NodeKind::Func && c.func_name(target) == dep_name &&
                c.child_count(target) == 1 && x0 != indep_sym) {
                keel::i32 ord = 1;
                if (c.child_count(side) == 3 && c.kind(c.child(side, 2)) == NodeKind::Number) {
                    if (auto kv_res = c.number_value(c.child(side, 2)).to_i64(); kv_res.is_ok())
                        ord = keel::as<keel::i32>(*kv_res);
                }
                ic_out.order = ord;
                ic_out.x0 = x0;
                ic_out.val = other;
                return true;
            }
        }
        return false;
    };
    return match_side(c.child(eq, 0), c.child(eq, 1)) || match_side(c.child(eq, 1), c.child(eq, 0));
}

bool expr_has_symbol_rec(const Ctx& c, Expr e, Expr sym) noexcept
{
    if (e == sym)
        return true;
    for (keel::usize i = 0; i < c.child_count(e); ++i) {
        if (expr_has_symbol_rec(c, c.child(e, i), sym))
            return true;
    }
    return false;
}

} // namespace

bool expr_mentions_symbol(const Ctx& c, Expr e, Expr sym) noexcept
{
    if (e.is_null())
        return false;
    if (e == sym)
        return true;
    const keel::usize n = c.child_count(e);
    for (keel::usize i = 0; i < n; ++i)
        if (expr_mentions_symbol(c, c.child(e, i), sym))
            return true;
    return false;
}

DsolveDriverResult solve_string_dsolve(Ctx& c, keel::ArrayRef<keel::StringRef> str_args)
{
    DsolveDriverResult out;
    if (str_args.empty())
        return out;
    bool has_eq_arg = false;
    for (keel::usize i = 0; i < str_args.size(); ++i) {
        keel::usize p = 0;
        keel::usize l = 0;
        if (find_top_level_eq(str_args[i], p, l)) {
            has_eq_arg = true;
            break;
        }
    }
    if (!has_eq_arg)
        return out;

    keel::usize n_clause_args = str_args.size();
    keel::String indep_name = keel::String::from("t");
    if (str_args.size() >= 2) {
        keel::String last = trim_ascii(str_args[str_args.size() - 1]);
        if (is_valid_identifier(last.as_ref())) {
            indep_name = keel::move(last);
            --n_clause_args;
        }
    }

    keel::Array<keel::String> clauses;
    for (keel::usize i = 0; i < n_clause_args; ++i) {
        keel::Array<keel::String> parts;
        split_top_level_commas(str_args[i], parts);
        for (auto& p : parts)
            clauses.push_back(keel::move(p));
    }

    keel::Array<keel::String> ode_clauses;
    keel::Array<keel::String> raw_ic_deps;
    keel::Array<ParsedDsolveIc> raw_ics;
    for (const auto& cl : clauses) {
        keel::String ic_dep;
        ParsedDsolveIc ic;
        ToolboxStatus ic_err;
        if (try_parse_ic_clause(c, cl.as_ref(), ic_dep, ic, ic_err)) {
            raw_ic_deps.push_back(keel::move(ic_dep));
            raw_ics.push_back(keel::move(ic));
        } else if (!ic_err.ok) {
            out.handled = true;
            out.ok = false;
            out.err = keel::move(ic_err);
            return out;
        } else {
            ode_clauses.push_back(cl.clone());
        }
    }
    if (ode_clauses.empty())
        return out;

    keel::Array<keel::String> dep_names;
    keel::Array<keel::i32> max_orders;
    for (const auto& ode_raw : ode_clauses) {
        for (keel::usize i = 0; i < ode_raw.size();) {
            if (keel::is_ascii_alpha(ode_raw[i]) || ode_raw[i] == '_') {
                keel::usize j = i + 1;
                while (j < ode_raw.size() && (keel::is_ascii_alnum(ode_raw[j]) || ode_raw[j] == '_'))
                    ++j;
                keel::StringRef id = ode_raw.as_ref().substr(i, j - i);
                keel::i32 ord = 0;
                keel::String dep;
                if (parse_deriv_ident(id, ord, dep)) {
                    keel::usize idx = dep_names.size();
                    for (keel::usize k = 0; k < dep_names.size(); ++k) {
                        if (dep_names[k] == dep) {
                            idx = k;
                            break;
                        }
                    }
                    if (idx == dep_names.size()) {
                        dep_names.push_back(keel::move(dep));
                        max_orders.push_back(ord);
                    } else if (ord > max_orders[idx]) {
                        max_orders[idx] = ord;
                    }
                }
                i = j;
            } else {
                ++i;
            }
        }
    }

    for (keel::usize i = 1; i < dep_names.size(); ++i) {
        keel::usize j = i;
        while (j > 0 && dep_names[j].as_ref() < dep_names[j - 1].as_ref()) {
            keel::swap(dep_names[j], dep_names[j - 1]);
            keel::swap(max_orders[j], max_orders[j - 1]);
            --j;
        }
    }

    Expr x_sym = c.symbol(indep_name.as_ref());

    if (ode_clauses.size() == 1) {
        if (dep_names.empty() || max_orders[0] < 1)
            return out;
        keel::String dep_name = dep_names[0].clone();
        keel::String ode_norm = strip_dep_call_arg(ode_clauses[0].as_ref(), dep_name.as_ref(), indep_name.as_ref());
        Expr eq;
        if (!parse_expr_flexible(c, ode_norm.as_ref(), "dsolve", eq, out.err)) {
            out.handled = true;
            out.ok = false;
            return out;
        }
        Expr sol;
        out.handled = true;
        out.ok = solve_parsed_ode_expr(c, eq, dep_name.as_ref(), x_sym, max_orders[0], raw_ics.as_ref(), sol, out.err);
        out.scalar_sol = sol;
        return out;
    }

    if (ode_clauses.size() != dep_names.size())
        return out;

    keel::Array<Expr> ode_eqs;
    ode_eqs.reserve(ode_clauses.size());
    for (const auto& raw : ode_clauses) {
        keel::String norm = raw.clone();
        for (const auto& dep : dep_names)
            norm = strip_dep_call_arg(norm.as_ref(), dep.as_ref(), indep_name.as_ref());
        Expr eq;
        if (!parse_expr_flexible(c, norm.as_ref(), "dsolve", eq, out.err)) {
            out.handled = true;
            out.ok = false;
            return out;
        }
        ode_eqs.push_back(eq);
    }

    keel::Array<keel::Array<ParsedDsolveIc>> per_dep_ics(dep_names.size());
    for (keel::usize i = 0; i < raw_ics.size(); ++i) {
        for (keel::usize k = 0; k < dep_names.size(); ++k) {
            if (raw_ic_deps[i] == dep_names[k]) {
                per_dep_ics[k].push_back(raw_ics[i]);
                break;
            }
        }
    }

    return solve_ode_system(c, ode_eqs.as_ref(), dep_names.as_ref(), max_orders.as_ref(), x_sym, per_dep_ics.as_ref());
}

DsolveDriverResult solve_symeq_dsolve(Ctx& c, keel::ArrayRef<Expr> items)
{
    DsolveDriverResult out;
    if (items.empty())
        return out;

    keel::Array<keel::String> dep_names;
    keel::Array<keel::i32> max_orders;
    Expr indep_sym;
    for (const Expr e : items)
        scan_sym_ode_diffs_all(c, e, dep_names, max_orders, indep_sym);

    if (dep_names.empty() || indep_sym.is_null())
        return out;

    for (keel::usize i = 1; i < dep_names.size(); ++i) {
        keel::usize j = i;
        while (j > 0 && dep_names[j].as_ref() < dep_names[j - 1].as_ref()) {
            keel::swap(dep_names[j], dep_names[j - 1]);
            keel::swap(max_orders[j], max_orders[j - 1]);
            --j;
        }
    }

    keel::Array<Expr> ode_eqs;
    keel::Array<keel::Array<ParsedDsolveIc>> per_dep_ics(dep_names.size());
    for (const Expr e : items) {
        bool matched_ic = false;
        for (keel::usize k = 0; k < dep_names.size(); ++k) {
            ParsedDsolveIc ic;
            if (try_match_sym_ic(c, e, dep_names[k].as_ref(), indep_sym, ic)) {
                per_dep_ics[k].push_back(keel::move(ic));
                matched_ic = true;
                break;
            }
        }
        if (!matched_ic) {
            Expr norm = e;
            if (c.kind(norm) == NodeKind::Func && c.func_name(norm) == "__eq" && c.child_count(norm) == 2)
                norm = c.add({c.child(norm, 0), c.neg(c.child(norm, 1))});
            for (const auto& dep : dep_names)
                norm = replace_sym_ode_funcs(c, norm, dep.as_ref(), indep_sym);
            ode_eqs.push_back(norm);
        }
    }

    if (ode_eqs.size() == 1 && dep_names.size() == 1) {
        if (max_orders[0] < 1)
            return out;
        Expr sol;
        out.handled = true;
        out.ok = solve_parsed_ode_expr(c, ode_eqs[0], dep_names[0].as_ref(), indep_sym,
                                       max_orders[0], per_dep_ics[0].as_ref(), sol, out.err);
        out.scalar_sol = sol;
        return out;
    }

    if (ode_eqs.size() >= 2 && ode_eqs.size() == dep_names.size()) {
        return solve_ode_system(c, ode_eqs.as_ref(), dep_names.as_ref(), max_orders.as_ref(),
                                indep_sym, per_dep_ics.as_ref());
    }

    return out;
}

bool contains_abstract_func_rec(const Ctx& c, Expr e) noexcept
{
    if (e.is_null())
        return false;
    if (c.kind(e) == NodeKind::Func) {
        const keel::StringRef fn = c.func_name(e);
        if (fn == "diff" || fn == "laplace" || fn == "ilaplace")
            return true;
        const bool is_builtin =
            fn == "__eq" || fn == "__ne" || fn == "__lt" || fn == "__le" || fn == "__gt" || fn == "__ge" ||
            fn == "exp" || fn == "log" || fn == "sqrt" || fn == "abs" || fn == "sign" ||
            fn == "sin" || fn == "cos" || fn == "tan" || fn == "asin" || fn == "acos" || fn == "atan" ||
            fn == "sinh" || fn == "cosh" || fn == "tanh" || fn == "asinh" || fn == "acosh" || fn == "atanh" ||
            fn == "erf" || fn == "erfc" || fn == "erfi" || fn == "gamma" || fn == "heaviside" ||
            fn == "dirac" || fn == "zeta" || fn == "Ei";
        if (!is_builtin)
            return true;
    }
    for (keel::usize i = 0; i < c.child_count(e); ++i) {
        if (contains_abstract_func_rec(c, c.child(e, i)))
            return true;
    }
    return false;
}

Expr laplace_with_abstract_fallback(Ctx& c, Expr f, Expr t, Expr s)
{
    LaplaceResult res = laplace(c, f, t, s);
    if (res.is_proved())
        return res.expr;
    if (c.kind(f) == NodeKind::Func && c.func_name(f) == "__eq" && c.child_count(f) == 2) {
        return c.func("__eq",
                      laplace_with_abstract_fallback(c, c.child(f, 0), t, s),
                      laplace_with_abstract_fallback(c, c.child(f, 1), t, s));
    }
    if (c.kind(f) == NodeKind::Add) {
        keel::Array<Expr> parts;
        parts.reserve(c.child_count(f));
        for (keel::usize i = 0; i < c.child_count(f); ++i)
            parts.push_back(laplace_with_abstract_fallback(c, c.child(f, i), t, s));
        return c.add(parts);
    }
    if (c.kind(f) == NodeKind::Mul) {
        keel::Array<Expr> free_factors;
        keel::Array<Expr> dep_factors;
        for (keel::usize i = 0; i < c.child_count(f); ++i) {
            const Expr ch = c.child(f, i);
            if (!expr_has_symbol_rec(c, ch, t))
                free_factors.push_back(ch);
            else
                dep_factors.push_back(ch);
        }
        if (!free_factors.empty() && !dep_factors.empty()) {
            const Expr dep = (dep_factors.size() == 1) ? dep_factors[0] : c.mul(dep_factors);
            free_factors.push_back(laplace_with_abstract_fallback(c, dep, t, s));
            return c.mul(free_factors);
        }
    }
    return c.func("laplace", {f, t, s});
}

bool fourier_abs_distributional(Ctx& c, Expr f, Expr t, Expr w, Expr& out)
{
    keel::Array<Expr> factors;
    if (c.kind(f) == NodeKind::Mul) {
        for (keel::usize i = 0; i < c.child_count(f); ++i)
            factors.push_back(c.child(f, i));
    } else {
        factors.push_back(f);
    }
    keel::Array<Expr> const_factors;
    keel::usize abs_hits = 0;
    for (const Expr fac : factors) {
        if (!expr_mentions_symbol(c, fac, t)) {
            const_factors.push_back(fac);
        } else if (c.kind(fac) == NodeKind::Func && c.func_name(fac) == "abs" &&
                   c.child_count(fac) == 1) {
            const Expr arg = c.child(fac, 0);
            if (arg == t || c.is_zero(c.simplify(c.add({arg, t})))) {
                ++abs_hits;
            } else {
                return false;
            }
        } else {
            return false;
        }
    }
    if (abs_hits != 1)
        return false;
    Expr coeff = const_factors.empty()
                     ? c.one()
                     : (const_factors.size() == 1 ? const_factors[0] : c.mul(const_factors));
    out = c.simplify(c.mul({coeff, c.number(keel::i64{-2}),
                            c.pow(w, c.number(keel::i64{-2}))}));
    return true;
}

bool ifourier_inv_w2_distributional(Ctx& c, Expr f, Expr w, Expr t, Expr& out)
{
    if (c.is_zero(f))
        return false;
    Expr scaled = c.simplify(c.mul({f, c.pow(w, c.number(keel::i64{2}))}));
    if (expr_mentions_symbol(c, scaled, w))
        return false;
    out = c.simplify(c.mul({c.number(Rational(keel::i64{-1}, BigInt(keel::i64{2}))),
                            scaled, c.func("abs", t)}));
    return true;
}

} // namespace stem::cas::toolbox
