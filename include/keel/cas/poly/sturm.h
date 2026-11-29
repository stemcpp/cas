#pragma once

#include "keel/array.h"
#include "keel/cas/poly/upoly.h"
#include "keel/core.h"

namespace keel::cas {

struct RootInterval {
    Rational lo{};
    Rational hi{};
    [[nodiscard]] bool is_exact() const noexcept { return lo == hi; }
};

[[nodiscard]] Array<UPoly> sturm_sequence(const UPoly& p);
[[nodiscard]] Rational cauchy_root_bound(const UPoly& p);
[[nodiscard]] usize count_real_roots(ArrayRef<UPoly> sturm, const Rational& a, const Rational& b);
[[nodiscard]] Array<RootInterval> isolate_real_roots(const UPoly& p);
[[nodiscard]] RootInterval refine_root(const UPoly& p, RootInterval iv, const Rational& target_width);

} // namespace keel::cas
