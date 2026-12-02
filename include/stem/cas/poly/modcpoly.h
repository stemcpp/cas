#pragma once

#include "keel/array.h"
#include "stem/cas/poly/upoly.h"
#include "keel/core.h"
#include "keel/error.h"
#include "keel/result.h"
#include "keel/string.h"

namespace stem::cas {

class ModCRing {
public:
    explicit ModCRing(UPoly c);

    [[nodiscard]] const UPoly& modulus() const noexcept KEEL_LIFETIMEBOUND { return m_c; }
    [[nodiscard]] usize dim() const noexcept { return as<usize>(m_c.deg()); }

    [[nodiscard]] UPoly reduce(const UPoly& a) const { return a % m_c; }
    [[nodiscard]] UPoly add(const UPoly& a, const UPoly& b) const;
    [[nodiscard]] UPoly sub(const UPoly& a, const UPoly& b) const;
    [[nodiscard]] UPoly neg(const UPoly& a) const;
    [[nodiscard]] UPoly mul(const UPoly& a, const UPoly& b) const;
    [[nodiscard]] Result<UPoly> div(const UPoly& a, const UPoly& b) const;
    [[nodiscard]] Result<UPoly> inv(const UPoly& a) const;

    [[nodiscard]] bool is_one(const UPoly& a) const;

    [[nodiscard]] const UPoly& zero() const noexcept KEEL_LIFETIMEBOUND { return m_zero; }
    [[nodiscard]] const UPoly& one() const noexcept KEEL_LIFETIMEBOUND { return m_one; }

private:
    UPoly m_c{};
    UPoly m_zero{};
    UPoly m_one{};
};

struct ModCPolyDivMod;

class ModCPoly {
public:
    ModCPoly() noexcept = default;
    explicit ModCPoly(Allocator* alloc) noexcept : m_c(alloc) {}
    ModCPoly(const ModCPoly& o) : m_ring(o.m_ring), m_c(o.m_c.clone()) {}
    ModCPoly& operator=(const ModCPoly& o) {
        if (this != &o) {
            m_ring = o.m_ring;
            m_c = o.m_c.clone();
        }
        return *this;
    }
    ModCPoly(ModCPoly&&) noexcept = default;
    ModCPoly& operator=(ModCPoly&&) noexcept = default;

    ModCPoly(const ModCRing& ring, ArrayRef<UPoly> coeffs, Allocator* alloc = nullptr);
    ModCPoly(const ModCRing& ring, Array<UPoly>&& coeffs);

    [[nodiscard]] static ModCPoly constant(const ModCRing& ring, UPoly c0);
    [[nodiscard]] static ModCPoly monomial(const ModCRing& ring, UPoly c0, usize exp);

    [[nodiscard]] bool has_ring() const noexcept { return m_ring != nullptr; }
    [[nodiscard]] const ModCRing& ring() const;
    [[nodiscard]] i32 deg() const noexcept { return as<i32>(m_c.size()) - 1; }
    [[nodiscard]] bool is_zero() const noexcept { return m_c.empty(); }
    [[nodiscard]] UPoly coeff(usize i) const {
        return i < m_c.size() ? m_c[i] : (m_ring != nullptr ? m_ring->zero() : UPoly());
    }
    [[nodiscard]] const UPoly& lc() const KEEL_LIFETIMEBOUND;

    friend ModCPoly operator+(const ModCPoly& a, const ModCPoly& b);
    friend ModCPoly operator-(const ModCPoly& a, const ModCPoly& b);
    friend ModCPoly operator*(const ModCPoly& a, const ModCPoly& b);
    [[nodiscard]] ModCPoly operator-() const;

    [[nodiscard]] static Result<ModCPolyDivMod> div_mod(const ModCPoly& a, const ModCPoly& b);
    [[nodiscard]] static ModCPoly gcd(const ModCPoly& a, const ModCPoly& b);

    friend bool operator==(const ModCPoly& a, const ModCPoly& b);
    friend bool operator!=(const ModCPoly& a, const ModCPoly& b);

    [[nodiscard]] String to_string(Allocator* alloc = nullptr) const;

private:
    friend struct ModCPolyOps;
    static void check_same_ring(const ModCPoly& a, const ModCPoly& b);
    void trim();
    void make_monic();

    const ModCRing* m_ring = nullptr;
    Array<UPoly> m_c;
};

[[nodiscard]] ModCPoly operator+(const ModCPoly& a, const ModCPoly& b);
[[nodiscard]] ModCPoly operator-(const ModCPoly& a, const ModCPoly& b);
[[nodiscard]] ModCPoly operator*(const ModCPoly& a, const ModCPoly& b);
[[nodiscard]] bool operator==(const ModCPoly& a, const ModCPoly& b);
[[nodiscard]] bool operator!=(const ModCPoly& a, const ModCPoly& b);

struct ModCPolyDivMod {
    ModCPoly q{};
    ModCPoly r{};
};

} // namespace stem::cas
