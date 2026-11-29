// Shared helpers for num-layer tests: gtest printers (ADL) and
// seeded PRNG generators for property tests.
#pragma once

#include "gtest/gtest.h"
#include <keel/core.h>
#include "keel/cas/core/budget.h"

#include <cstdint>
#include <string>

namespace cas_test {

using keel::cas::BigInt;
using keel::cas::Rational;

inline keel::u64 nextU64(keel::u64 &state)
{
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1DULL;
}

inline BigInt parse(const std::string &s)
{
    auto r = BigInt::parse(keel::StringRef(s.data(), s.size()));
    if (r.is_err()) {
        ADD_FAILURE() << "BigInt::parse failed on: " << s.c_str();
        return BigInt{};
    }
    return keel::move(r.value());
}

inline Rational parseR(const std::string &s)
{
    auto r = Rational::parse(keel::StringRef(s.data(), s.size()));
    if (r.is_err()) {
        ADD_FAILURE() << "Rational::parse failed on: " << s.c_str();
        return Rational{};
    }
    return keel::move(r.value());
}

inline BigInt randomBig(keel::u64 &state, int maxLimbs)
{
    static const char *nasty[] = {
        "0", "1", "-1", "2", "-2", "18446744073709551615",
        "18446744073709551616", "9223372036854775807",
        "-9223372036854775808", "999999999999999999",
        "1000000000000000000", "-1000000000000000000",
    };
    if (nextU64(state) % 8 == 0)
        return parse(nasty[nextU64(state) % 12]);

    const int limbs = static_cast<int>(nextU64(state) % (maxLimbs + 1));
    BigInt out;
    for (int i = 0; i < limbs; ++i) {
        const keel::u64 limb = nextU64(state) | (i + 1 == limbs ? 1 : 0);
        out = (out << 64) + BigInt(limb);
    }
    if (!out.is_zero() && nextU64(state) & 1)
        out = -out;
    return out;
}

inline Rational randomRational(keel::u64 &state, int maxLimbs)
{
    BigInt den = randomBig(state, maxLimbs).abs();
    if (den.is_zero())
        den = BigInt(1);
    return Rational(randomBig(state, maxLimbs), den);
}

} // namespace cas_test
