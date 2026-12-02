// corpus_runner_test.cpp — three layers per AGENTS.md for the §7
// corpus machinery (apps/corpus_runner.cpp compiled directly into
// this binary):
//   1. fixed vectors: line parsing, order statistics, statuses and
//      report arithmetic on a hand-built mini corpus;
//   2. property: random rational tasks built as TEXT through the
//      poly->Expr->string pipeline all come back PROVED (the full
//      parse -> integrate -> certificate path, fixed seed);
//   3. boundary: blank/comment-only corpora, malformed lines, empty
//      fields, division-free edge expressions.
#include <keel/core.h>
#include "corpus_runner.hpp"

#include "test_parse_helper.hpp"
#include "stem/cas/integrate/ratint.h"

#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>
#include "cas_internal.h"

namespace {

using namespace nkcorpus;

CorpusTask task(const char *id, const char *var, const char *expr)
{
    return CorpusTask{id, var, expr};
}

// ── layer 1: fixed vectors ─────────────────────────────────────

TEST(CorpusLine, ParsesTsvWithSpacesInExpr)
{
    CorpusTask t;
    EXPECT_TRUE(parseCorpusLine("r0001\tx\t1/(x^2 + 2)", t));
    EXPECT_EQ(t.id, "r0001");
    EXPECT_EQ(t.var, "x");
    EXPECT_EQ(t.expr, "1/(x^2 + 2)");
}

TEST(CorpusLine, TrimsFieldsAndKeepsInnerSpaces)
{
    CorpusTask t;
    EXPECT_TRUE(parseCorpusLine("  id7 \t  y \t x + 1 + sin( y ) ", t));
    EXPECT_EQ(t.id, "id7");
    EXPECT_EQ(t.var, "y");
    EXPECT_EQ(t.expr, "x + 1 + sin( y )");
}

TEST(CorpusLine, SkipsCommentsAndBlanks)
{
    CorpusTask t;
    EXPECT_FALSE(parseCorpusLine("", t));
    EXPECT_FALSE(parseCorpusLine("   ", t));
    EXPECT_FALSE(parseCorpusLine("# a comment", t));
    EXPECT_FALSE(parseCorpusLine("   # indented comment", t));
    EXPECT_EQ(lineKind(""), LineKind::Skip);
    EXPECT_EQ(lineKind("# c"), LineKind::Skip);
}

TEST(CorpusLine, RejectsMalformed)
{
    const char *bad[] = {
        "no tabs at all",
        "only\tone tab",
        "a\tb\tc\td\te\tf",  // six columns (3, 4, 5 are legal)
        "\tx\t1/x",          // empty id
        "id\t\t1/x",         // empty var
        "id\tx\t",           // empty expr
        "id\tx\t   ",        // whitespace-only expr
        "a\tx\tb\t",         // four columns, empty expr
        "a\tx\trubi\tx\t",   // five columns, empty ref
        "a\tx\t\tx\tx^2/2",  // five columns, empty op
    };
    for (const char *s : bad) {
        CorpusTask t;
        EXPECT_FALSE(parseCorpusLine(s, t)) << "line: '" << s << "'";
        EXPECT_EQ(lineKind(s), LineKind::Malformed) << "line: '" << s << "'";
    }
    // Four columns are the rubi-op form: legal.
    CorpusTask t;
    EXPECT_TRUE(parseCorpusLine("a\tx\trubi\tx^2", t));
}

TEST(CorpusStats, MedianVectors)
{
    EXPECT_EQ(medianOf({}), 0u);
    EXPECT_EQ(medianOf({7}), 7u);
    EXPECT_EQ(medianOf({3, 1, 2}), 2u);
    EXPECT_EQ(medianOf({4, 1, 3, 2}), 3u); // (2+3+1)/2 rounded up
    EXPECT_EQ(medianOf({1, 2, 3, 10}), 3u);
}

TEST(CorpusStats, PercentileNearestRank)
{
    EXPECT_EQ(percentileOf({}, 0.95), 0u);
    EXPECT_EQ(percentileOf({42}, 0.95), 42u);
    EXPECT_EQ(percentileOf({1}, 1.0), 1u);
    std::vector<keel::u64> v;
    for (keel::u64 i = 1; i <= 20; ++i)
        v.push_back(i);
    EXPECT_EQ(percentileOf(v, 0.95), 19u); // ceil(0.95*20)=19th smallest
    EXPECT_EQ(percentileOf(v, 1.0), 20u);
    EXPECT_EQ(percentileOf(v, 0.5), 10u);
    EXPECT_EQ(percentileOf(v, 0.0), 0u); // p out of (0,1] rejected
}

TEST(CorpusTask, StatusesOnFixedInputs)
{
    const TaskOutcome proved = runTask(task("t1", "x", "1/x^2"));
    EXPECT_EQ(proved.status, TaskStatus::Proved);
    EXPECT_GT(proved.answerNodes, 0u);

    const TaskOutcome zero = runTask(task("t2", "x", "0"));
    EXPECT_EQ(zero.status, TaskStatus::Proved);

    const TaskOutcome trans = runTask(task("t3", "x", "sin(x)/x"));
    EXPECT_EQ(trans.status, TaskStatus::Unevaluated);
    EXPECT_FALSE(trans.detail.empty());

    const TaskOutcome otherSym = runTask(task("t4", "x", "1/y"));
    EXPECT_EQ(otherSym.status, TaskStatus::Unevaluated);

    const TaskOutcome bad = runTask(task("t5", "x", "1/(x"));
    EXPECT_EQ(bad.status, TaskStatus::ParseError);
    EXPECT_FALSE(bad.detail.empty());
}

TEST(CorpusReport, CountsAndRates)
{
    keel::Array<TaskOutcome> o;
    // sin(x)/x stays Unevaluated (bare x outside trig: the sine
    // integral), keeping the 1/1/1 status mix intact now that plain
    // sin(x) integrates via the trig storey.
    const CorpusReport rep = runCorpus(
        {task("a", "x", "1/x"), task("b", "x", "sin(x)/x"),
         task("c", "x", "1/(")},
        &o);
    EXPECT_EQ(rep.total, 3u);
    EXPECT_EQ(rep.proved, 1u);
    EXPECT_EQ(rep.unevaluated, 1u);
    EXPECT_EQ(rep.parseErrors, 1u);
    EXPECT_EQ(rep.malformedLines, 0u);
    EXPECT_DOUBLE_EQ(rep.passRatePct(), 100.0 / 3.0);
    EXPECT_DOUBLE_EQ(rep.verificationRatePct(), 50.0);
    ASSERT_EQ(o.size(), 3u);
    EXPECT_EQ(o[0].id, "a");
    EXPECT_EQ(o[2].status, TaskStatus::ParseError);
}

TEST(CorpusReport, DegenerateRatesAreZeroNotNaN)
{
    const CorpusReport empty = runCorpus({});
    EXPECT_EQ(empty.total, 0u);
    EXPECT_DOUBLE_EQ(empty.passRatePct(), 0.0);
    EXPECT_DOUBLE_EQ(empty.verificationRatePct(), 0.0);
    EXPECT_EQ(empty.medianMicros, 0u);
    // All-parse-error corpus: unmeasurable, not "0% verified".
    const CorpusReport allBad = runCorpus({task("e", "x", "@@")});
    EXPECT_EQ(allBad.parseErrors, 1u);
    EXPECT_DOUBLE_EQ(allBad.verificationRatePct(), 0.0);
}

// ── layer 2: property — text tasks through the whole pipeline ──

keel::u64 nextU64(keel::u64 &state)
{
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545F4914F6CDD1DULL;
}

TEST(CorpusProperty, RandomRationalTextAllProved)
{
    // Same shape as the C1 capstone: products of linear^m, irreducible
    // quadratics and cubics; the task text is the PRINTED form of the
    // fraction, so this exercises parse -> toRational -> Hermite ->
    // Trager -> gate end to end.
    keel::u64 st = 0x5EEDC0DEBA5EULL;
    keel::usize proved = 0, total = 0;
    for (int iter = 0; iter < 150; ++iter) {
        using stem::cas::Rational;
        using stem::cas::UPoly;
        auto rr = [&](int lim) {
            const keel::i64 q = 1 + static_cast<keel::i64>(nextU64(st) % 3);
            const keel::i64 p =
                static_cast<keel::i64>(nextU64(st) % (2 * lim + 1)) - lim;
            return Rational(stem::cas::BigInt(p), stem::cas::BigInt(q));
        };
        UPoly den(Rational(keel::i64{1}));
        const int nLin = static_cast<int>(nextU64(st) % 3);
        const int nQuad = static_cast<int>(nextU64(st) % 2);
        const int nCub = static_cast<int>(nextU64(st) % 2);
        for (int i = 0; i < nLin; ++i) {
            Rational r = rr(5);
            if (r.is_zero())
                r = Rational(keel::i64{1});
            const int m = 1 + static_cast<int>(nextU64(st) % 3);
            den = den * UPoly(keel::Array<Rational>{Rational(-r),
                Rational(keel::i64{1})}).pow_u64(m);
        }
        for (int i = 0; i < nQuad; ++i) {
            while (true) {
                const Rational b = rr(4), c = rr(4);
                bool red = false;
                for (keel::i64 r0 = -8; r0 <= 8; ++r0)
                    if (c + b * Rational(r0) + Rational(r0 * r0) == 0)
                        red = true;
                if (!red) {
                    den = den * UPoly(keel::Array<Rational>{c, b,
                        Rational(keel::i64{1})});
                    break;
                }
            }
        }
        for (int i = 0; i < nCub; ++i) {
            while (true) {
                const Rational b = rr(3), c = rr(3);
                bool red = false;
                for (keel::i64 r0 = -8; r0 <= 8; ++r0)
                    if (c + b * Rational(r0) +
                            Rational(r0 * r0 * r0) == 0)
                        red = true;
                if (!red) {
                    den = den * UPoly(keel::Array<Rational>{c, b,
                        Rational(keel::i64{0}), Rational(keel::i64{1})});
                    break;
                }
            }
        }
        if (den.is_const() || den.deg() < 3)
            continue;
        const int nn = static_cast<int>(nextU64(st) % den.deg());
        keel::Array<Rational> ncs;
        for (int i = 0; i <= nn; ++i)
            ncs.push_back(rr(5));
        const UPoly num(std::move(ncs));
        if (num.is_zero())
            continue;

        stem::cas::Ctx ctx;
        const stem::cas::Expr var = ctx.symbol("x");
        const std::string text(ctx.to_string(ctx.div(
            stem::cas::to_expr(ctx, num, var),
            stem::cas::to_expr(ctx, den, var))).as_ref());
        ++total;
        const TaskOutcome o = runTask(task("p", "x", text.c_str()));
        if (o.status == TaskStatus::Proved)
            ++proved;
        else
            ADD_FAILURE() << "not proved on: " << text << " (" << o.detail.c_str() << ")";
    }
    EXPECT_EQ(proved, total);
    EXPECT_GT(total, 100u);
}

// ── layer 3: boundary ──────────────────────────────────────────

TEST(CorpusBoundary, ConstAndDeepTasks)
{
    // Constant task: 7 -> 7*x, proved trivially.
    EXPECT_EQ(runTask(task("c1", "x", "7")).status, TaskStatus::Proved);
    // Non-monic denominator with big multiplicities.
    EXPECT_EQ(runTask(task("c2", "x", "1/(2*x^2 + 2)^3")).status,
              TaskStatus::Proved);
    // Whitespace-heavy but valid text.
    EXPECT_EQ(runTask(task("c3", "x", "  ( 1 ) / ( x + 1 )  ")).status,
              TaskStatus::Proved);
    // Unknown command-like text is just a parse error, never a crash.
    EXPECT_EQ(runTask(task("c4", "x", "integrate x dx")).status,
              TaskStatus::ParseError);
}

} // namespace

// ── Rubi-op routing (C2 metrics groundwork) ────────────────────

TEST(CorpusLine, ParsesFourColumnRubiOp)
{
    CorpusTask t;
    EXPECT_TRUE(parseCorpusLine("rs1\tx\trubi\tx^7", t));
    EXPECT_EQ(t.id, "rs1");
    EXPECT_EQ(t.var, "x");
    EXPECT_EQ(t.op, "rubi");
    EXPECT_EQ(t.expr, "x^7");
    EXPECT_EQ(t.ref, "");
    // Legacy 3-column lines keep working (op empty -> integrate).
    EXPECT_TRUE(parseCorpusLine("r1\tx\t1/x", t));
    EXPECT_EQ(t.op, "");
    EXPECT_EQ(t.expr, "1/x");
    EXPECT_EQ(t.ref, "");
    // Five columns carry the reference antiderivative for Mean Leaf Ratio.
    CorpusTask t5;
    EXPECT_TRUE(parseCorpusLine("rs1\tx\trubi\tx^7\t1/8*x^8", t5));
    EXPECT_EQ(t5.id, "rs1");
    EXPECT_EQ(t5.var, "x");
    EXPECT_EQ(t5.op, "rubi");
    EXPECT_EQ(t5.expr, "x^7");
    EXPECT_EQ(t5.ref, "1/8*x^8");
    // Six columns stay malformed.
    CorpusTask t6;
    EXPECT_FALSE(parseCorpusLine("a\tx\trubi\tb\tc\td", t6));
}

TEST(CorpusReport, MeanLeafRatioAndCascadeOp)
{
    CorpusTask t1, t2;
    ASSERT_TRUE(parseCorpusLine("m1\tx\trubi\tx^3\t1/4*x^4", t1));
    ASSERT_TRUE(parseCorpusLine(
        "m2\tx\tcascade\t(1 + 2*x)^(-3/2) + exp(x)/(1 + exp(x))\t-(1 + 2*x)^(-1/2) + log(1 + exp(x))",
        t2));
    keel::Array<TaskOutcome> outcomes;
    const CorpusReport rep = runCorpus({t1, t2}, &outcomes);
    EXPECT_EQ(rep.total, 2u);
    EXPECT_EQ(rep.proved, 2u);
    EXPECT_EQ(rep.withReference, 2u);
    EXPECT_DOUBLE_EQ(rep.meanLeafRatio, 1.0);
    ASSERT_EQ(outcomes.size(), 2u);
    EXPECT_GT(outcomes[0].answerLeaves, 0u);
    EXPECT_EQ(outcomes[0].answerLeaves, outcomes[0].refLeaves);
    EXPECT_DOUBLE_EQ(outcomes[0].leafRatio, 1.0);
    EXPECT_EQ(outcomes[1].answerLeaves, outcomes[1].refLeaves);
    EXPECT_DOUBLE_EQ(outcomes[1].leafRatio, 1.0);
}

TEST(CorpusTask, RubiRoutingStatuses)
{
    const TaskOutcome proved = runTask(task("t1", "x", "x^7"));
    (void)proved;
    // op lives on the task; helper constructs without op, so build
    // the 4-column path through parseCorpusLine for the rubi route.
    CorpusTask t;
    ASSERT_TRUE(parseCorpusLine("t1\tx\trubi\tx^7", t));
    const TaskOutcome p = runTask(t);
    EXPECT_EQ(p.status, TaskStatus::Proved);
    EXPECT_GT(p.answerNodes, 0u);

    ASSERT_TRUE(parseCorpusLine("t2\tx\trubi\tsin(x)", t));
    const TaskOutcome p2 = runTask(t);
    EXPECT_EQ(p2.status, TaskStatus::Proved);
    EXPECT_GT(p2.answerNodes, 0u);

    ASSERT_TRUE(parseCorpusLine("t3\tx\trubi\tsin(x^2)", t));
    const TaskOutcome u = runTask(t);
    EXPECT_EQ(u.status, TaskStatus::Unevaluated);
    EXPECT_FALSE(u.detail.empty());
}

TEST(CorpusProperty, RubiSliceShapesCoverage)
{
    // The shapes of the committed slices: all certify through the
    // rule engine; anything the slice cannot serve declines
    // honestly (Sum-based rules are outside step 3 by design).
    keel::u64 st = 0x5EED202610ULL;
    keel::usize proved = 0, total = 0;
    for (int iter = 0; iter < 300; ++iter) {
        const int a = 1 + static_cast<int>(nextU64(st) % 6);
        const int b = 1 + static_cast<int>(nextU64(st) % 6);
        std::string expr;
        switch (nextU64(st) % 3) {
        case 0: {
            const int m = 2 + static_cast<int>(nextU64(st) % 8);
            expr = "x^" + std::to_string(m);
            break;
        }
        case 1:
            expr = "1/(" + std::to_string(a) + " + " +
                   std::to_string(b) + "*x)";
            break;
        default:
            expr = "1/(" + std::to_string(a) + " + " +
                   std::to_string(b) + "*x^2)";
            break;
        }
        CorpusTask t;
        ASSERT_TRUE(parseCorpusLine(
            "p\tx\trubi\t" + expr, t));
        const TaskOutcome o = runTask(t);
        ++total;
        if (o.status == TaskStatus::Proved)
            ++proved;
        else
            ADD_FAILURE() << "shape declined: " << expr;
    }
    EXPECT_EQ(proved, total);
}
