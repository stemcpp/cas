# Changelog

All notable changes to `keelcpp/cas` are documented in this file.

## [1.1.0] - 2026-11-30

### Changed & Fixed
- **Macro hygiene (`keel/cas/core/budget.h`)**:
  - Removed the public `#define KEEL_CAS_ASSERT` macro from `budget.h` and standardized internal debug assertions on `KEEL_DEBUG_ASSERT` from `keel/core.h`.
- **Canonical multiplication re-absorption (`src/core/expr.cpp`)**:
  - Re-absorb folded power/product factors in `Ctx::make_mul` (such as `(-1)^(1/2) * (-1)^(1/2) -> -1` or `(x^2)^(1/2) * (x^2)^(1/2) -> x^2`) and propagate null terms in `Ctx::make_add`, preserving strict canonical `Mul`/`Add` invariants under `KEEL_DEBUG_ASSERT`.
