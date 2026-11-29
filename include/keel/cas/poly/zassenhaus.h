#pragma once

#include "keel/array.h"
#include "keel/cas/core/budget.h"
#include "keel/cas/poly/upoly.h"

namespace keel::cas {

[[nodiscard]] Array<Array<BigInt>> factor_primitive_integer(
    ArrayRef<BigInt> f,
    Budget* budget = nullptr
);

[[nodiscard]] Array<UPoly> factor_over_q(const UPoly& f, Budget* budget = nullptr);

} // namespace keel::cas
