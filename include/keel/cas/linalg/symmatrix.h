#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/cas/core/expr.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace keel::cas {

class SymMatrix {
public:
    SymMatrix() noexcept = default;
    explicit SymMatrix(Allocator* alloc) noexcept : m_data(alloc) {}
    SymMatrix(const SymMatrix& o)
        : m_rows(o.m_rows), m_cols(o.m_cols), m_data(o.m_data.clone()) {}
    SymMatrix& operator=(const SymMatrix& o) {
        if (this != &o) {
            m_rows = o.m_rows;
            m_cols = o.m_cols;
            m_data = o.m_data.clone();
        }
        return *this;
    }
    SymMatrix(SymMatrix&&) noexcept = default;
    SymMatrix& operator=(SymMatrix&&) noexcept = default;

    SymMatrix(usize rows, usize cols, Expr fill = Expr{}, Allocator* alloc = nullptr);
    SymMatrix(usize rows, usize cols, ArrayRef<Expr> entries, Allocator* alloc = nullptr);

    template <typename Arr>
        requires(IsSame<RemoveCvRef<Arr>, Array<Expr>> && !IsLvalueRef<Arr>)
    SymMatrix(usize rows, usize cols, Arr&& entries)
        : m_rows(rows), m_cols(cols), m_data(keel::move(entries)) {
        KEEL_CAS_ASSERT(m_data.size() == m_rows * m_cols);
    }

    [[nodiscard]] static SymMatrix zeros(Ctx& c, usize rows, usize cols);
    [[nodiscard]] static SymMatrix eye(Ctx& c, usize n);
    [[nodiscard]] static SymMatrix diag(Ctx& c, ArrayRef<Expr> d);
    [[nodiscard]] static SymMatrix column(ArrayRef<Expr> v);
    [[nodiscard]] static SymMatrix row(ArrayRef<Expr> v);

    [[nodiscard]] usize rows() const noexcept { return m_rows; }
    [[nodiscard]] usize cols() const noexcept { return m_cols; }
    [[nodiscard]] bool empty() const noexcept { return m_rows == 0 || m_cols == 0; }
    [[nodiscard]] bool is_square() const noexcept { return m_rows == m_cols; }

    [[nodiscard]] Expr& at(usize r, usize c) noexcept {
        return m_data[r * m_cols + c];
    }
    [[nodiscard]] const Expr& at(usize r, usize c) const noexcept {
        return m_data[r * m_cols + c];
    }
    [[nodiscard]] Expr& operator()(usize r, usize c) noexcept { return at(r, c); }
    [[nodiscard]] const Expr& operator()(usize r, usize c) const noexcept { return at(r, c); }

    [[nodiscard]] ArrayRef<Expr> data() const noexcept { return m_data; }

    [[nodiscard]] SymMatrix transpose() const;
    [[nodiscard]] SymMatrix add(Ctx& c, const SymMatrix& other) const;
    [[nodiscard]] SymMatrix sub(Ctx& c, const SymMatrix& other) const;
    [[nodiscard]] SymMatrix mul(Ctx& c, const SymMatrix& other) const;
    [[nodiscard]] SymMatrix scale(Ctx& c, Expr scalar) const;

    [[nodiscard]] SymMatrix expand(Ctx& c) const;
    [[nodiscard]] SymMatrix diff(Ctx& c, Expr var) const;
    [[nodiscard]] SymMatrix subs(Ctx& c, Expr from, Expr to) const;

    [[nodiscard]] Result<Expr> trace(Ctx& c) const;
    [[nodiscard]] String to_string(const Ctx& c, Allocator* alloc = nullptr) const;

private:
    usize m_rows = 0;
    usize m_cols = 0;
    Array<Expr> m_data;
};

[[nodiscard]] Expr simplify_rational_expr(Ctx& c, Expr e);

[[nodiscard]] SymMatrix jacobian(Ctx& c, ArrayRef<Expr> funcs, ArrayRef<Expr> vars);
[[nodiscard]] SymMatrix gradient(Ctx& c, Expr f, ArrayRef<Expr> vars);
[[nodiscard]] SymMatrix hessian(Ctx& c, Expr f, ArrayRef<Expr> vars);
[[nodiscard]] Expr divergence(Ctx& c, ArrayRef<Expr> field, ArrayRef<Expr> vars);
[[nodiscard]] SymMatrix curl(Ctx& c, ArrayRef<Expr> field, ArrayRef<Expr> vars);
[[nodiscard]] Expr laplacian(Ctx& c, Expr f, ArrayRef<Expr> vars);

[[nodiscard]] SymMatrix wronskian_matrix(Ctx& c, ArrayRef<Expr> funcs, Expr var);
[[nodiscard]] Expr wronskian(Ctx& c, ArrayRef<Expr> funcs, Expr var, Budget* budget = nullptr);

struct PotentialResult {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    Expr phi{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] PotentialResult scalar_potential(
    Ctx& c,
    ArrayRef<Expr> field,
    ArrayRef<Expr> vars,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> charpoly(Ctx& c, const SymMatrix& a, Expr lambda, Budget* budget = nullptr);
[[nodiscard]] Result<SymMatrix> adjugate(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);
[[nodiscard]] Result<Expr> det(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);
[[nodiscard]] Result<SymMatrix> inv(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);
[[nodiscard]] Result<SymMatrix> linsolve(
    Ctx& c,
    const SymMatrix& a,
    const SymMatrix& b,
    Budget* budget = nullptr
);
[[nodiscard]] Array<SymMatrix> nullspace(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

struct EigenPair {
    Expr lambda{};
    usize multiplicity = 1;
    Array<SymMatrix> vectors{};
};

[[nodiscard]] Array<Expr> eigenvalues(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);
[[nodiscard]] Array<EigenPair> eigenvectors(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

[[nodiscard]] Result<SymMatrix> matrix_exp(
    Ctx& c,
    const SymMatrix& a,
    Expr t,
    Budget* budget = nullptr
);

struct RrefResult {
    SymMatrix matrix{};
    Array<usize> pivot_cols{};
};

[[nodiscard]] Result<RrefResult> rref(
    Ctx& c,
    const SymMatrix& a,
    Budget* budget = nullptr
);

[[nodiscard]] usize rank(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

struct LuDecomposition {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    SymMatrix l{};
    SymMatrix u{};
    SymMatrix p{};
    Array<usize> perm{};
    i32 sign = 1;
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] LuDecomposition lu(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

[[nodiscard]] Array<SymMatrix> gram_schmidt(
    Ctx& c,
    ArrayRef<SymMatrix> cols,
    bool normalize = true,
    Budget* budget = nullptr
);

struct QrDecomposition {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    SymMatrix q{};
    SymMatrix r{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] QrDecomposition qr(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

struct JordanDecomposition {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    SymMatrix j{};
    SymMatrix p{};
    SymMatrix p_inv{};
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] JordanDecomposition jordan_form(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

struct ExtremumPoint {
    enum class Classification : u8 {
        Unknown = 0,
        LocalMinimum,
        LocalMaximum,
        SaddlePoint,
    };

    Array<Expr> point{};
    Array<Expr> multipliers{};
    Expr value{};
    Classification kind = Classification::Unknown;
};

struct LagrangeExtremaResult {
    enum class Status : u8 { Unevaluated = 0, ProvedSymbolic };

    Status status = Status::Unevaluated;
    Array<ExtremumPoint> points{};
    bool certified = false;
    String reason{};

    [[nodiscard]] bool is_proved() const noexcept { return status == Status::ProvedSymbolic; }
    [[nodiscard]] bool is_ok() const noexcept { return is_proved(); }
};

[[nodiscard]] LagrangeExtremaResult lagrange_extrema(
    Ctx& c,
    Expr f,
    ArrayRef<Expr> vars,
    ArrayRef<Expr> constraints = {},
    Budget* budget = nullptr
);

[[nodiscard]] Expr poisson_bracket(
    Ctx& c,
    Expr f,
    Expr g,
    ArrayRef<Expr> q,
    ArrayRef<Expr> p
);

[[nodiscard]] inline Expr poisson_bracket(Ctx& c, Expr f, Expr g, Expr q, Expr p) {
    return poisson_bracket(c, f, g, ArrayRef<Expr>(&q, 1), ArrayRef<Expr>(&p, 1));
}

struct VariationalField {
    Expr q{};
    Array<Expr> derivatives{};
};

struct EulerLagrangeResult {
    Array<Expr> equations{};
    Array<Expr> momenta{};
    Expr energy{};
    Array<Expr> cyclic_coords{};
    Array<Expr> conserved_momenta{};
    bool autonomous = false;
};

[[nodiscard]] EulerLagrangeResult euler_lagrange(
    Ctx& c,
    Expr lagrangian,
    Expr t,
    ArrayRef<VariationalField> fields
);

[[nodiscard]] EulerLagrangeResult euler_lagrange(
    Ctx& c,
    Expr lagrangian,
    Expr t,
    ArrayRef<Expr> q,
    ArrayRef<Expr> dq,
    ArrayRef<Expr> ddq = {}
);

[[nodiscard]] inline EulerLagrangeResult euler_lagrange(
    Ctx& c,
    Expr lagrangian,
    Expr t,
    Expr q,
    Expr dq,
    Expr ddq = Expr{}
) {
    return euler_lagrange(
        c,
        lagrangian,
        t,
        ArrayRef<Expr>(&q, 1),
        ArrayRef<Expr>(&dq, 1),
        ddq.is_null() ? ArrayRef<Expr>{} : ArrayRef<Expr>(&ddq, 1)
    );
}

struct HamiltonEquationsResult {
    Expr hamiltonian{};
    Array<Expr> dqdt{};
    Array<Expr> dpdt{};
    Array<Expr> q_dot_from_p{};
    bool certified = false;
    String reason{};
};

[[nodiscard]] HamiltonEquationsResult hamilton_equations(
    Ctx& c,
    Expr hamiltonian,
    ArrayRef<Expr> q,
    ArrayRef<Expr> p
);

[[nodiscard]] inline HamiltonEquationsResult hamilton_equations(
    Ctx& c,
    Expr hamiltonian,
    Expr q,
    Expr p
) {
    return hamilton_equations(c, hamiltonian, ArrayRef<Expr>(&q, 1), ArrayRef<Expr>(&p, 1));
}

[[nodiscard]] HamiltonEquationsResult legendre_transform(
    Ctx& c,
    Expr lagrangian,
    ArrayRef<Expr> q,
    ArrayRef<Expr> dq,
    ArrayRef<Expr> p,
    Budget* budget = nullptr
);

[[nodiscard]] inline HamiltonEquationsResult legendre_transform(
    Ctx& c,
    Expr lagrangian,
    Expr q,
    Expr dq,
    Expr p,
    Budget* budget = nullptr
) {
    return legendre_transform(
        c,
        lagrangian,
        ArrayRef<Expr>(&q, 1),
        ArrayRef<Expr>(&dq, 1),
        ArrayRef<Expr>(&p, 1),
        budget
    );
}

struct FrenetSerretResult {
    Array<Expr> tangent{};
    Array<Expr> normal{};
    Array<Expr> binormal{};
    Expr speed{};
    Expr curvature{};
    Expr torsion{};
    bool certified = false;
    String reason{};
};

[[nodiscard]] FrenetSerretResult frenet_serret(
    Ctx& c,
    ArrayRef<Expr> curve,
    Expr t,
    Budget* budget = nullptr
);

struct SurfaceCurvatureResult {
    Expr e{};
    Expr f{};
    Expr g{};
    SymMatrix first_form{};
    Expr area_element{};
    Array<Expr> normal{};
    Expr l{};
    Expr m{};
    Expr n{};
    SymMatrix second_form{};
    SymMatrix shape_operator{};
    Expr gaussian_curvature{};
    Expr mean_curvature{};
    bool certified = false;
    String reason{};
};

[[nodiscard]] SurfaceCurvatureResult surface_curvature(
    Ctx& c,
    ArrayRef<Expr> surface,
    Expr u,
    Expr v,
    Budget* budget = nullptr
);

struct ChristoffelResult {
    SymMatrix metric{};
    SymMatrix inverse_metric{};
    Array<SymMatrix> first_kind{};
    Array<SymMatrix> second_kind{};
    bool certified = false;
    String reason{};
};

[[nodiscard]] ChristoffelResult christoffel_symbols(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

struct RiemannCurvatureResult {
    ChristoffelResult christoffel{};
    Array<Array<SymMatrix>> riemann{};
    SymMatrix ricci{};
    Expr scalar_curvature{};
    SymMatrix einstein{};
    bool certified = false;
    String reason{};
};

[[nodiscard]] RiemannCurvatureResult riemann_tensor(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

[[nodiscard]] SymMatrix ricci_tensor(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

[[nodiscard]] Expr scalar_curvature(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

struct GeodesicResult {
    Array<Expr> equations{};
    Array<Expr> rhs{};
    bool certified = false;
    String reason{};
};

[[nodiscard]] GeodesicResult geodesic_equations(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    ArrayRef<Expr> velocities = {},
    ArrayRef<Expr> accelerations = {},
    Budget* budget = nullptr
);

} // namespace keel::cas
