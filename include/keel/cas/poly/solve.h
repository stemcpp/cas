#pragma once

#include "keel/array.h"
#include "keel/cas/poly/sturm.h"
#include "keel/cas/poly/upoly.h"

namespace keel::cas {

struct RealRootSolution {
    bool is_rational = false;
    Rational value{};
    UPoly carrier{};
    i32 real_index = 0;
    RootInterval interval{};
};

[[nodiscard]] Array<RealRootSolution> solve_real_roots(const UPoly& p);

} // namespace keel::cas
