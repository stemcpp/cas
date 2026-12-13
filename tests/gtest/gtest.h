#pragma once

#include "keel/core.h"
#include "keel/format.h"
#include "keel/math.h"
#include "keel/string.h"

#include <algorithm>
#include <string>
#include <vector>

namespace testing {

class Test {
protected:
    virtual ~Test() = default;
    virtual void SetUp() {}
    virtual void TearDown() {}
};

namespace detail {

using TestFn = void (*)();

struct TestEntry {
    const char* suite = nullptr;
    const char* name = nullptr;
    TestFn fn = nullptr;
};

void register_test(const char* suite, const char* name, TestFn fn);
void record_failure();

struct Registrar {
    Registrar(const char* suite, const char* name, TestFn fn) {
        register_test(suite, name, fn);
    }
};

class FailMessage {
public:
    FailMessage(const char* file, int line, const char* expr) noexcept
        : m_file(file), m_line(line), m_expr(expr) {}

    ~FailMessage() noexcept {
        record_failure();
        if (m_extra.empty()) {
            keel::eprintln("[FAIL] {}:{}: {}", m_file, m_line, m_expr);
        } else {
            keel::eprintln("[FAIL] {}:{}: {} ({})", m_file, m_line, m_expr, m_extra.as_ref());
        }
    }

    FailMessage& operator<<(const char* s) {
        if (s) m_extra.append(keel::StringRef(s));
        return *this;
    }
    FailMessage& operator<<(keel::StringRef s) {
        m_extra.append(s);
        return *this;
    }
    FailMessage& operator<<(const keel::String& s) {
        m_extra.append(s.as_ref());
        return *this;
    }
    template <typename T>
        requires requires(const T& v) {
            { v.data() } -> keel::detail::ConvertibleTo<const char*>;
            { v.size() };
        } && (!keel::IsSame<keel::RemoveCvRef<T>, keel::StringRef>) &&
                 (!keel::IsSame<keel::RemoveCvRef<T>, keel::String>)
    FailMessage& operator<<(const T& s) {
        m_extra.append(keel::StringRef(s.data(), static_cast<keel::usize>(s.size())));
        return *this;
    }
    template <typename T>
        requires(keel::IsIntegral<T> || keel::IsFloatingPoint<T>)
    FailMessage& operator<<(T v) {
        m_extra.append(keel::format("{}", v));
        return *this;
    }
    template <typename T>
        requires(!keel::IsIntegral<T> && !keel::IsFloatingPoint<T> &&
                 !requires(const T& v) {
                     { v.data() } -> keel::detail::ConvertibleTo<const char*>;
                     { v.size() };
                 })
    FailMessage& operator<<(const T&) {
        return *this;
    }

private:
    const char* m_file = "";
    int m_line = 0;
    const char* m_expr = "";
    keel::String m_extra{};
};

struct SkipMessage {
    template <typename T>
    const SkipMessage& operator<<(const T&) const noexcept {
        return *this;
    }
};

struct Voidify {
    void operator&(const FailMessage&) const noexcept {}
    void operator&(const SkipMessage&) const noexcept {}
};

template <typename A, typename B>
[[nodiscard]] inline bool cmp_eq(const A& a, const B& b) {
    if constexpr (keel::IsIntegral<A> && keel::IsIntegral<B> &&
                  !keel::IsSame<A, bool> && !keel::IsSame<B, bool> &&
                  keel::IsSigned<A> != keel::IsSigned<B>) {
        if constexpr (keel::IsSigned<A>) {
            return a >= 0 && static_cast<keel::u64>(a) == static_cast<keel::u64>(b);
        } else {
            return b >= 0 && static_cast<keel::u64>(a) == static_cast<keel::u64>(b);
        }
    } else {
        return a == b;
    }
}

template <typename A, typename B>
[[nodiscard]] inline bool cmp_ne(const A& a, const B& b) {
    return !cmp_eq(a, b);
}

template <typename A, typename B>
[[nodiscard]] inline bool cmp_lt(const A& a, const B& b) {
    if constexpr (keel::IsIntegral<A> && keel::IsIntegral<B> &&
                  !keel::IsSame<A, bool> && !keel::IsSame<B, bool> &&
                  keel::IsSigned<A> != keel::IsSigned<B>) {
        if constexpr (keel::IsSigned<A>) {
            return a < 0 || static_cast<keel::u64>(a) < static_cast<keel::u64>(b);
        } else {
            return b > 0 && static_cast<keel::u64>(a) < static_cast<keel::u64>(b);
        }
    } else {
        return a < b;
    }
}

template <typename A, typename B>
[[nodiscard]] inline bool cmp_le(const A& a, const B& b) {
    return cmp_lt(a, b) || cmp_eq(a, b);
}

template <typename A, typename B>
[[nodiscard]] inline bool cmp_gt(const A& a, const B& b) {
    return cmp_lt(b, a);
}

template <typename A, typename B>
[[nodiscard]] inline bool cmp_ge(const A& a, const B& b) {
    return !cmp_lt(a, b);
}

[[nodiscard]] inline bool cmp_double_eq(keel::f64 a, keel::f64 b) noexcept {
    if (!keel::is_finite(a) || !keel::is_finite(b)) return a == b;
    const keel::f64 diff = keel::abs(a - b);
    const keel::f64 scale = keel::max(1.0, keel::max(keel::abs(a), keel::abs(b)));
    return diff <= 1e-12 * scale;
}

} // namespace detail
} // namespace testing

#define TEST(Suite, Name)                                                                 \
    static void keel_test_##Suite##_##Name();                                             \
    static ::testing::detail::Registrar keel_reg_##Suite##_##Name(                        \
        #Suite, #Name, &keel_test_##Suite##_##Name);                                      \
    static void keel_test_##Suite##_##Name()

#define TEST_F(Fixture, Name)                                                             \
    struct KeelFixture_##Fixture##_##Name : public Fixture {                              \
        void TestBody();                                                                  \
        static void Run() {                                                               \
            KeelFixture_##Fixture##_##Name inst;                                          \
            inst.SetUp();                                                                 \
            inst.TestBody();                                                              \
            inst.TearDown();                                                              \
        }                                                                                 \
    };                                                                                    \
    static ::testing::detail::Registrar keel_reg_##Fixture##_##Name(                      \
        #Fixture, #Name, &KeelFixture_##Fixture##_##Name::Run);                           \
    void KeelFixture_##Fixture##_##Name::TestBody()

#define EXPECT_TRUE(cond)                                                                 \
    switch (0) case 0: default:                                                           \
        if (static_cast<bool>(cond)) {}                                                   \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_TRUE(" #cond ")")

#define EXPECT_FALSE(cond)                                                                \
    switch (0) case 0: default:                                                           \
        if (!static_cast<bool>(cond)) {}                                                  \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_FALSE(" #cond ")")

#define EXPECT_EQ(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_eq((a), (b))) {}                                       \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_EQ(" #a ", " #b ")")

#define EXPECT_NE(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_ne((a), (b))) {}                                       \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_NE(" #a ", " #b ")")

#define EXPECT_LT(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_lt((a), (b))) {}                                       \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_LT(" #a ", " #b ")")

#define EXPECT_LE(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_le((a), (b))) {}                                       \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_LE(" #a ", " #b ")")

#define EXPECT_GT(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_gt((a), (b))) {}                                       \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_GT(" #a ", " #b ")")

#define EXPECT_GE(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_ge((a), (b))) {}                                       \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_GE(" #a ", " #b ")")

#define EXPECT_NEAR(a, b, tol)                                                            \
    switch (0) case 0: default:                                                           \
        if (keel::abs(static_cast<keel::f64>(a) - static_cast<keel::f64>(b)) <=           \
            static_cast<keel::f64>(tol)) {}                                               \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_NEAR(" #a ", " #b ", " #tol ")")

#define EXPECT_DOUBLE_EQ(a, b)                                                            \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_double_eq(static_cast<keel::f64>(a),                   \
                                             static_cast<keel::f64>(b))) {}               \
        else ::testing::detail::Voidify{} &                                               \
             ::testing::detail::FailMessage(__FILE__, __LINE__, "EXPECT_DOUBLE_EQ(" #a ", " #b ")")

#define ASSERT_TRUE(cond)                                                                 \
    switch (0) case 0: default:                                                           \
        if (static_cast<bool>(cond)) {}                                                   \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_TRUE(" #cond ")")

#define ASSERT_FALSE(cond)                                                                \
    switch (0) case 0: default:                                                           \
        if (!static_cast<bool>(cond)) {}                                                  \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_FALSE(" #cond ")")

#define ASSERT_EQ(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_eq((a), (b))) {}                                       \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_EQ(" #a ", " #b ")")

#define ASSERT_NE(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_ne((a), (b))) {}                                       \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_NE(" #a ", " #b ")")

#define ASSERT_LT(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_lt((a), (b))) {}                                       \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_LT(" #a ", " #b ")")

#define ASSERT_LE(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_le((a), (b))) {}                                       \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_LE(" #a ", " #b ")")

#define ASSERT_GT(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_gt((a), (b))) {}                                       \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_GT(" #a ", " #b ")")

#define ASSERT_GE(a, b)                                                                   \
    switch (0) case 0: default:                                                           \
        if (::testing::detail::cmp_ge((a), (b))) {}                                       \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_GE(" #a ", " #b ")")

#define ASSERT_NEAR(a, b, tol)                                                            \
    switch (0) case 0: default:                                                           \
        if (keel::abs(static_cast<keel::f64>(a) - static_cast<keel::f64>(b)) <=           \
            static_cast<keel::f64>(tol)) {}                                               \
        else return ::testing::detail::Voidify{} &                                        \
                    ::testing::detail::FailMessage(__FILE__, __LINE__, "ASSERT_NEAR(" #a ", " #b ", " #tol ")")

#define SUCCEED() ::keel::unused()

#define ADD_FAILURE()                                                                     \
    ::testing::detail::Voidify{} & ::testing::detail::FailMessage(__FILE__, __LINE__, "ADD_FAILURE()")

#define FAIL()                                                                            \
    return ::testing::detail::Voidify{} & ::testing::detail::FailMessage(__FILE__, __LINE__, "FAIL()")

#define GTEST_SKIP()                                                                      \
    return ::testing::detail::Voidify{} & ::testing::detail::SkipMessage{}
