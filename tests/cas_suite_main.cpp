#include "gtest/gtest.h"
#include "keel/array.h"
#include "keel/format.h"
#include "keel/string.h"

namespace testing::detail {

namespace {

keel::Array<TestEntry>& registry() {
    static keel::Array<TestEntry> entries;
    return entries;
}

keel::usize g_failures = 0;

} // namespace

void register_test(const char* suite, const char* name, TestFn fn) {
    registry().push_back(TestEntry{suite, name, fn});
}

void record_failure() {
    ++g_failures;
}

} // namespace testing::detail

int main(int argc, char** argv) {
    keel::StringRef filter{};
    if (argc >= 2) {
        filter = keel::StringRef(argv[1]);
    }

    auto& tests = testing::detail::registry();
    keel::usize ran = 0;
    for (keel::usize i = 0; i < tests.size(); ++i) {
        const auto& t = tests[i];
        if (!filter.empty()) {
            const keel::String full = keel::format("{}.{}", t.suite, t.name);
            if (!full.as_ref().contains(filter)) continue;
        }
        ++ran;
        t.fn();
    }

    if (testing::detail::g_failures != 0) {
        keel::eprintln(
            "test_cas_suite: {} assertion failure(s) across {} test(s)",
            testing::detail::g_failures,
            ran
        );
        return 1;
    }
    keel::println("test_cas_suite: all {} tests passed", ran);
    return 0;
}
