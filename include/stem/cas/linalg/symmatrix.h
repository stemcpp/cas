#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "stem/cas/core/expr.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/md_ref.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

using keel::MatRef;
using keel::MutMatRef;

// Symbolic matrix stored in column-major layout (m_data[c * m_rows + r]),
// matching keel::MatRef<Expr> / stem::linalg / stem::control / keel::matfile.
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
    SymMatrix(usize rows, usize cols, ArrayRef<Expr> col_major_entries, Allocator* alloc = nullptr);

    template <typename Arr>
        requires(IsSame<RemoveCvRef<Arr>, Array<Expr>> && !IsReference<Arr>)
    SymMatrix(usize rows, usize cols, Arr&& col_major_entries)
        : m_rows(rows), m_cols(cols), m_data(keel::move(col_major_entries)) {
        KEEL_DEBUG_ASSERT(m_data.size() == m_rows * m_cols);
    }

    [[nodiscard]] static SymMatrix from_row_major(
        usize rows,
        usize cols,
        ArrayRef<Expr> row_major_entries,
        Allocator* alloc = nullptr
    );

    [[nodiscard]] SymMatrix clone(Allocator* alloc = nullptr) const {
        return SymMatrix(m_rows, m_cols, m_data.as_ref(), alloc);
    }

    [[nodiscard]] static SymMatrix zeros(Ctx& c, usize rows, usize cols, Allocator* alloc = nullptr);
    [[nodiscard]] static SymMatrix eye(Ctx& c, usize n, Allocator* alloc = nullptr);
    [[nodiscard]] static SymMatrix diag(Ctx& c, ArrayRef<Expr> d, Allocator* alloc = nullptr);
    [[nodiscard]] static SymMatrix column(ArrayRef<Expr> v, Allocator* alloc = nullptr);
    [[nodiscard]] static SymMatrix row(ArrayRef<Expr> v, Allocator* alloc = nullptr);

    [[nodiscard]] usize rows() const noexcept { return m_rows; }
    [[nodiscard]] usize cols() const noexcept { return m_cols; }
    [[nodiscard]] bool empty() const noexcept { return m_rows == 0 || m_cols == 0; }
    [[nodiscard]] bool is_square() const noexcept { return m_rows == m_cols; }

    [[nodiscard]] Expr& at(usize r, usize c) noexcept {
        KEEL_DEBUG_ASSERT(r < m_rows && c < m_cols);
        return m_data[c * m_rows + r];
    }
    [[nodiscard]] const Expr& at(usize r, usize c) const noexcept {
        KEEL_DEBUG_ASSERT(r < m_rows && c < m_cols);
        return m_data[c * m_rows + r];
    }
    [[nodiscard]] Expr& operator()(usize r, usize c) noexcept { return at(r, c); }
    [[nodiscard]] const Expr& operator()(usize r, usize c) const noexcept { return at(r, c); }

    [[nodiscard]] ArrayRef<Expr> data() const noexcept KEEL_LIFETIMEBOUND { return m_data; }
    [[nodiscard]] MatRef<Expr> view() const noexcept KEEL_LIFETIMEBOUND {
        return MatRef<Expr>(m_data, m_rows, m_cols);
    }
    [[nodiscard]] MutMatRef<Expr> mut_view() noexcept KEEL_LIFETIMEBOUND {
        return MutMatRef<Expr>(m_data, m_rows, m_cols);
    }

    [[nodiscard]] SymMatrix transpose() const;
    [[nodiscard]] Result<SymMatrix> add(Ctx& c, const SymMatrix& other) const;
    [[nodiscard]] Result<SymMatrix> sub(Ctx& c, const SymMatrix& other) const;
    [[nodiscard]] Result<SymMatrix> mul(Ctx& c, const SymMatrix& other) const;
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
    CasStatus status = CasStatus::Unevaluated;
    Expr phi{};
    String reason{};

    PotentialResult() noexcept = default;
    explicit PotentialResult(Allocator* alloc) noexcept : reason(alloc) {}
    PotentialResult(const PotentialResult& o)
        : status(o.status), phi(o.phi), reason(o.reason.clone()) {}
    PotentialResult& operator=(const PotentialResult& o) {
        if (this != &o) {
            status = o.status;
            phi = o.phi;
            reason = o.reason.clone();
        }
        return *this;
    }
    PotentialResult(PotentialResult&&) noexcept = default;
    PotentialResult& operator=(PotentialResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
    [[nodiscard]] Result<Expr> to_result() const noexcept {
        if (!is_proved()) return to_error();
        return phi;
    }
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

    EigenPair() noexcept = default;
    explicit EigenPair(Allocator* alloc) noexcept : vectors(alloc) {}
    EigenPair(const EigenPair& o)
        : lambda(o.lambda), multiplicity(o.multiplicity), vectors(o.vectors.clone()) {}
    EigenPair& operator=(const EigenPair& o) {
        if (this != &o) {
            lambda = o.lambda;
            multiplicity = o.multiplicity;
            vectors = o.vectors.clone();
        }
        return *this;
    }
    EigenPair(EigenPair&&) noexcept = default;
    EigenPair& operator=(EigenPair&&) noexcept = default;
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

    RrefResult() noexcept = default;
    explicit RrefResult(Allocator* alloc) noexcept : matrix(alloc), pivot_cols(alloc) {}
    RrefResult(const RrefResult& o)
        : matrix(o.matrix.clone()), pivot_cols(o.pivot_cols.clone()) {}
    RrefResult& operator=(const RrefResult& o) {
        if (this != &o) {
            matrix = o.matrix.clone();
            pivot_cols = o.pivot_cols.clone();
        }
        return *this;
    }
    RrefResult(RrefResult&&) noexcept = default;
    RrefResult& operator=(RrefResult&&) noexcept = default;
};

[[nodiscard]] Result<RrefResult> rref(
    Ctx& c,
    const SymMatrix& a,
    Budget* budget = nullptr
);

[[nodiscard]] usize rank(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

struct LuDecomposition {
    CasStatus status = CasStatus::Unevaluated;
    SymMatrix l{};
    SymMatrix u{};
    SymMatrix p{};
    Array<usize> perm{};
    i32 sign = 1;
    String reason{};

    LuDecomposition() noexcept = default;
    explicit LuDecomposition(Allocator* alloc) noexcept
        : l(alloc), u(alloc), p(alloc), perm(alloc), reason(alloc) {}
    LuDecomposition(const LuDecomposition& o)
        : status(o.status)
        , l(o.l.clone())
        , u(o.u.clone())
        , p(o.p.clone())
        , perm(o.perm.clone())
        , sign(o.sign)
        , reason(o.reason.clone()) {}
    LuDecomposition& operator=(const LuDecomposition& o) {
        if (this != &o) {
            status = o.status;
            l = o.l.clone();
            u = o.u.clone();
            p = o.p.clone();
            perm = o.perm.clone();
            sign = o.sign;
            reason = o.reason.clone();
        }
        return *this;
    }
    LuDecomposition(LuDecomposition&&) noexcept = default;
    LuDecomposition& operator=(LuDecomposition&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] LuDecomposition lu(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

[[nodiscard]] Array<SymMatrix> gram_schmidt(
    Ctx& c,
    ArrayRef<SymMatrix> cols,
    bool normalize = true,
    Budget* budget = nullptr
);

struct QrDecomposition {
    CasStatus status = CasStatus::Unevaluated;
    SymMatrix q{};
    SymMatrix r{};
    String reason{};

    QrDecomposition() noexcept = default;
    explicit QrDecomposition(Allocator* alloc) noexcept : q(alloc), r(alloc), reason(alloc) {}
    QrDecomposition(const QrDecomposition& o)
        : status(o.status), q(o.q.clone()), r(o.r.clone()), reason(o.reason.clone()) {}
    QrDecomposition& operator=(const QrDecomposition& o) {
        if (this != &o) {
            status = o.status;
            q = o.q.clone();
            r = o.r.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    QrDecomposition(QrDecomposition&&) noexcept = default;
    QrDecomposition& operator=(QrDecomposition&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] QrDecomposition qr(Ctx& c, const SymMatrix& a, Budget* budget = nullptr);

struct JordanDecomposition {
    CasStatus status = CasStatus::Unevaluated;
    SymMatrix j{};
    SymMatrix p{};
    SymMatrix p_inv{};
    String reason{};

    JordanDecomposition() noexcept = default;
    explicit JordanDecomposition(Allocator* alloc) noexcept
        : j(alloc), p(alloc), p_inv(alloc), reason(alloc) {}
    JordanDecomposition(const JordanDecomposition& o)
        : status(o.status)
        , j(o.j.clone())
        , p(o.p.clone())
        , p_inv(o.p_inv.clone())
        , reason(o.reason.clone()) {}
    JordanDecomposition& operator=(const JordanDecomposition& o) {
        if (this != &o) {
            status = o.status;
            j = o.j.clone();
            p = o.p.clone();
            p_inv = o.p_inv.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    JordanDecomposition(JordanDecomposition&&) noexcept = default;
    JordanDecomposition& operator=(JordanDecomposition&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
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

    ExtremumPoint() noexcept = default;
    explicit ExtremumPoint(Allocator* alloc) noexcept : point(alloc), multipliers(alloc) {}
    ExtremumPoint(const ExtremumPoint& o)
        : point(o.point.clone())
        , multipliers(o.multipliers.clone())
        , value(o.value)
        , kind(o.kind) {}
    ExtremumPoint& operator=(const ExtremumPoint& o) {
        if (this != &o) {
            point = o.point.clone();
            multipliers = o.multipliers.clone();
            value = o.value;
            kind = o.kind;
        }
        return *this;
    }
    ExtremumPoint(ExtremumPoint&&) noexcept = default;
    ExtremumPoint& operator=(ExtremumPoint&&) noexcept = default;
};

struct LagrangeExtremaResult {
    CasStatus status = CasStatus::Unevaluated;
    Array<ExtremumPoint> points{};
    String reason{};

    LagrangeExtremaResult() noexcept = default;
    explicit LagrangeExtremaResult(Allocator* alloc) noexcept : points(alloc), reason(alloc) {}
    LagrangeExtremaResult(const LagrangeExtremaResult& o)
        : status(o.status)
        , points(o.points.clone())
        , reason(o.reason.clone()) {}
    LagrangeExtremaResult& operator=(const LagrangeExtremaResult& o) {
        if (this != &o) {
            status = o.status;
            points = o.points.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    LagrangeExtremaResult(LagrangeExtremaResult&&) noexcept = default;
    LagrangeExtremaResult& operator=(LagrangeExtremaResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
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

    EulerLagrangeResult() noexcept = default;
    explicit EulerLagrangeResult(Allocator* alloc) noexcept
        : equations(alloc)
        , momenta(alloc)
        , cyclic_coords(alloc)
        , conserved_momenta(alloc) {}
    EulerLagrangeResult(const EulerLagrangeResult& o)
        : equations(o.equations.clone())
        , momenta(o.momenta.clone())
        , energy(o.energy)
        , cyclic_coords(o.cyclic_coords.clone())
        , conserved_momenta(o.conserved_momenta.clone())
        , autonomous(o.autonomous) {}
    EulerLagrangeResult& operator=(const EulerLagrangeResult& o) {
        if (this != &o) {
            equations = o.equations.clone();
            momenta = o.momenta.clone();
            energy = o.energy;
            cyclic_coords = o.cyclic_coords.clone();
            conserved_momenta = o.conserved_momenta.clone();
            autonomous = o.autonomous;
        }
        return *this;
    }
    EulerLagrangeResult(EulerLagrangeResult&&) noexcept = default;
    EulerLagrangeResult& operator=(EulerLagrangeResult&&) noexcept = default;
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
    CasStatus status = CasStatus::Unevaluated;
    Expr hamiltonian{};
    Array<Expr> dqdt{};
    Array<Expr> dpdt{};
    Array<Expr> q_dot_from_p{};
    String reason{};

    HamiltonEquationsResult() noexcept = default;
    explicit HamiltonEquationsResult(Allocator* alloc) noexcept
        : dqdt(alloc), dpdt(alloc), q_dot_from_p(alloc), reason(alloc) {}
    HamiltonEquationsResult(const HamiltonEquationsResult& o)
        : status(o.status)
        , hamiltonian(o.hamiltonian)
        , dqdt(o.dqdt.clone())
        , dpdt(o.dpdt.clone())
        , q_dot_from_p(o.q_dot_from_p.clone())
        , reason(o.reason.clone()) {}
    HamiltonEquationsResult& operator=(const HamiltonEquationsResult& o) {
        if (this != &o) {
            status = o.status;
            hamiltonian = o.hamiltonian;
            dqdt = o.dqdt.clone();
            dpdt = o.dpdt.clone();
            q_dot_from_p = o.q_dot_from_p.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    HamiltonEquationsResult(HamiltonEquationsResult&&) noexcept = default;
    HamiltonEquationsResult& operator=(HamiltonEquationsResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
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
    CasStatus status = CasStatus::Unevaluated;
    Array<Expr> tangent{};
    Array<Expr> normal{};
    Array<Expr> binormal{};
    Expr speed{};
    Expr curvature{};
    Expr torsion{};
    String reason{};

    FrenetSerretResult() noexcept = default;
    explicit FrenetSerretResult(Allocator* alloc) noexcept
        : tangent(alloc), normal(alloc), binormal(alloc), reason(alloc) {}
    FrenetSerretResult(const FrenetSerretResult& o)
        : status(o.status)
        , tangent(o.tangent.clone())
        , normal(o.normal.clone())
        , binormal(o.binormal.clone())
        , speed(o.speed)
        , curvature(o.curvature)
        , torsion(o.torsion)
        , reason(o.reason.clone()) {}
    FrenetSerretResult& operator=(const FrenetSerretResult& o) {
        if (this != &o) {
            status = o.status;
            tangent = o.tangent.clone();
            normal = o.normal.clone();
            binormal = o.binormal.clone();
            speed = o.speed;
            curvature = o.curvature;
            torsion = o.torsion;
            reason = o.reason.clone();
        }
        return *this;
    }
    FrenetSerretResult(FrenetSerretResult&&) noexcept = default;
    FrenetSerretResult& operator=(FrenetSerretResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] FrenetSerretResult frenet_serret(
    Ctx& c,
    ArrayRef<Expr> curve,
    Expr t,
    Budget* budget = nullptr
);

struct SurfaceCurvatureResult {
    CasStatus status = CasStatus::Unevaluated;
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
    String reason{};

    SurfaceCurvatureResult() noexcept = default;
    explicit SurfaceCurvatureResult(Allocator* alloc) noexcept
        : first_form(alloc)
        , normal(alloc)
        , second_form(alloc)
        , shape_operator(alloc)
        , reason(alloc) {}
    SurfaceCurvatureResult(const SurfaceCurvatureResult& o)
        : status(o.status)
        , e(o.e)
        , f(o.f)
        , g(o.g)
        , first_form(o.first_form.clone())
        , area_element(o.area_element)
        , normal(o.normal.clone())
        , l(o.l)
        , m(o.m)
        , n(o.n)
        , second_form(o.second_form.clone())
        , shape_operator(o.shape_operator.clone())
        , gaussian_curvature(o.gaussian_curvature)
        , mean_curvature(o.mean_curvature)
        , reason(o.reason.clone()) {}
    SurfaceCurvatureResult& operator=(const SurfaceCurvatureResult& o) {
        if (this != &o) {
            status = o.status;
            e = o.e;
            f = o.f;
            g = o.g;
            first_form = o.first_form.clone();
            area_element = o.area_element;
            normal = o.normal.clone();
            l = o.l;
            m = o.m;
            n = o.n;
            second_form = o.second_form.clone();
            shape_operator = o.shape_operator.clone();
            gaussian_curvature = o.gaussian_curvature;
            mean_curvature = o.mean_curvature;
            reason = o.reason.clone();
        }
        return *this;
    }
    SurfaceCurvatureResult(SurfaceCurvatureResult&&) noexcept = default;
    SurfaceCurvatureResult& operator=(SurfaceCurvatureResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] SurfaceCurvatureResult surface_curvature(
    Ctx& c,
    ArrayRef<Expr> surface,
    Expr u,
    Expr v,
    Budget* budget = nullptr
);

struct ChristoffelResult {
    CasStatus status = CasStatus::Unevaluated;
    SymMatrix metric{};
    SymMatrix inverse_metric{};
    Array<SymMatrix> first_kind{};
    Array<SymMatrix> second_kind{};
    String reason{};

    ChristoffelResult() noexcept = default;
    explicit ChristoffelResult(Allocator* alloc) noexcept
        : metric(alloc)
        , inverse_metric(alloc)
        , first_kind(alloc)
        , second_kind(alloc)
        , reason(alloc) {}
    ChristoffelResult(const ChristoffelResult& o)
        : status(o.status)
        , metric(o.metric.clone())
        , inverse_metric(o.inverse_metric.clone())
        , first_kind(o.first_kind.clone())
        , second_kind(o.second_kind.clone())
        , reason(o.reason.clone()) {}
    ChristoffelResult& operator=(const ChristoffelResult& o) {
        if (this != &o) {
            status = o.status;
            metric = o.metric.clone();
            inverse_metric = o.inverse_metric.clone();
            first_kind = o.first_kind.clone();
            second_kind = o.second_kind.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    ChristoffelResult(ChristoffelResult&&) noexcept = default;
    ChristoffelResult& operator=(ChristoffelResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] ChristoffelResult christoffel_symbols(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

struct RiemannCurvatureResult {
    CasStatus status = CasStatus::Unevaluated;
    ChristoffelResult christoffel{};
    Array<Array<SymMatrix>> riemann{};
    SymMatrix ricci{};
    Expr scalar_curvature{};
    SymMatrix einstein{};
    String reason{};

    RiemannCurvatureResult() noexcept = default;
    explicit RiemannCurvatureResult(Allocator* alloc) noexcept
        : christoffel(alloc)
        , riemann(alloc)
        , ricci(alloc)
        , einstein(alloc)
        , reason(alloc) {}
    RiemannCurvatureResult(const RiemannCurvatureResult& o)
        : status(o.status)
        , christoffel(o.christoffel)
        , riemann(o.riemann.clone())
        , ricci(o.ricci.clone())
        , scalar_curvature(o.scalar_curvature)
        , einstein(o.einstein.clone())
        , reason(o.reason.clone()) {}
    RiemannCurvatureResult& operator=(const RiemannCurvatureResult& o) {
        if (this != &o) {
            status = o.status;
            christoffel = o.christoffel;
            riemann = o.riemann.clone();
            ricci = o.ricci.clone();
            scalar_curvature = o.scalar_curvature;
            einstein = o.einstein.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    RiemannCurvatureResult(RiemannCurvatureResult&&) noexcept = default;
    RiemannCurvatureResult& operator=(RiemannCurvatureResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] RiemannCurvatureResult riemann_tensor(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

[[nodiscard]] Result<SymMatrix> ricci_tensor(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

[[nodiscard]] Result<Expr> scalar_curvature(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    Budget* budget = nullptr
);

struct GeodesicResult {
    CasStatus status = CasStatus::Unevaluated;
    Array<Expr> equations{};
    Array<Expr> rhs{};
    String reason{};

    GeodesicResult() noexcept = default;
    explicit GeodesicResult(Allocator* alloc) noexcept
        : equations(alloc), rhs(alloc), reason(alloc) {}
    GeodesicResult(const GeodesicResult& o)
        : status(o.status)
        , equations(o.equations.clone())
        , rhs(o.rhs.clone())
        , reason(o.reason.clone()) {}
    GeodesicResult& operator=(const GeodesicResult& o) {
        if (this != &o) {
            status = o.status;
            equations = o.equations.clone();
            rhs = o.rhs.clone();
            reason = o.reason.clone();
        }
        return *this;
    }
    GeodesicResult(GeodesicResult&&) noexcept = default;
    GeodesicResult& operator=(GeodesicResult&&) noexcept = default;

    [[nodiscard]] constexpr bool is_proved() const noexcept { return status == CasStatus::Proved; }
    [[nodiscard]] constexpr bool is_divergent() const noexcept { return status == CasStatus::Divergent; }
    [[nodiscard]] constexpr bool is_unevaluated() const noexcept { return status == CasStatus::Unevaluated; }
    [[nodiscard]] constexpr bool is_ok() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr bool is_err() const noexcept { return !is_proved(); }
    [[nodiscard]] explicit constexpr operator bool() const noexcept { return is_proved(); }
    [[nodiscard]] constexpr Error to_error() const noexcept { return cas_status_to_error(status); }
};

[[nodiscard]] GeodesicResult geodesic_equations(
    Ctx& c,
    const SymMatrix& metric,
    ArrayRef<Expr> coords,
    ArrayRef<Expr> velocities = {},
    ArrayRef<Expr> accelerations = {},
    Budget* budget = nullptr
);

[[nodiscard]] SymMatrix sym_diag(Ctx& c, const SymMatrix& a, i64 k = 0);
[[nodiscard]] SymMatrix sym_sum(Ctx& c, const SymMatrix& a, i32 dim = 0);
[[nodiscard]] SymMatrix sym_prod(Ctx& c, const SymMatrix& a, i32 dim = 0);

} // namespace stem::cas
