#pragma once

#include "keel/array.h"
#include "stem/cas/core/budget.h"
#include "stem/cas/poly/upoly.h"

namespace stem::cas {

[[nodiscard]] Array<Array<BigInt>> factor_primitive_integer(
    ArrayRef<BigInt> f,
    Budget* budget = nullptr
);

[[nodiscard]] Array<UPoly> factor_over_q(const UPoly& f, Budget* budget = nullptr);

} // namespace stem::cas
