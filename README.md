# stem::cas

Zero-STL, exception-free C++20 Computer Algebra System (CAS) library built on [`keel`](https://github.com/keelcpp/keel) and [`keel::bignum`](https://github.com/keelcpp/bignum).

## SAST Tools

[![PVS-Studio](https://img.shields.io/badge/PVS--Studio-SAST%20Verified-01a8e5?style=for-the-badge)](https://pvs-studio.com/pvs-studio/?utm_source=website&utm_medium=github&utm_campaign=open_source)

[PVS-Studio](https://pvs-studio.com/pvs-studio/?utm_source=website&utm_medium=github&utm_campaign=open_source) - static code analyzer for Enterprise (C, C++, C#, Go, and Java) and Web (JS and TS) development.

## Capabilities

- **Expression DAG & Canonicalization** (`stem/cas/core/expr.h`, `simplify.h`, `series.h`, `symsolve.h`): hash-consed immutable DAG, differentiation, substitution, Taylor/Laurent series, algebraic/trigonometric/logarithmic simplification, symbolic equation solver.
- **Exception-Free Pratt Parser** (`stem/cas/core/parser.h`): `parse_expr` parsing directly into a `Ctx`.
- **Exact Polynomial Algebra** (`stem/cas/poly/*`): univariate polynomials over Q and F_p, Sturm root isolation, algebraic numbers (`RootOf`), modular/Zassenhaus factorization, Groebner bases.
- **Symbolic Integration** (`stem/cas/integrate/*`, `stem/cas/rubi/*`): rational function integration (Hermite/Rothstein–Trager), heuristic & Rubi rule-based integration, derivative verification.
- **Symbolic Linear Algebra** (`stem/cas/linalg/symmatrix.h`): determinant, inverse, rank, RREF, nullspace, characteristic polynomial, eigenvalues/eigenvectors.
- **ODE, PDE & Integral Transforms** (`stem/cas/ode/dsolve.h`, `stem/cas/pde/pdsolve.h`, `stem/cas/transform/*`): symbolic ODE/PDE solvers, Laplace, Fourier, and Z-transforms (forward & inverse).

## Build & Test

```bash
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build -j
ctest --test-dir build --output-on-failure
```

`-fno-exceptions -fno-rtti` build:

```bash
cmake -S . -B build-noeh -DCMAKE_BUILD_TYPE=Release -DSTEM_CAS_NO_EXCEPTIONS_RTTI=ON
cmake --build build-noeh -j
ctest --test-dir build-noeh --output-on-failure
```
