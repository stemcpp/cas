// poly/solve.cpp — exact real-root solving over the Sturm machinery.
#include "keel/core.h"
#include "keel/algo.h"
#include "stem/cas/poly/solve.h"

#include "stem/cas/poly/zassenhaus.h"


#include "cas_internal.h"

using namespace keel;

namespace stem::cas {

keel::Array<RealRootSolution> solve_real_roots(const UPoly &p)
{
    KEEL_DEBUG_ASSERT(!p.is_zero() && "solveRealRoots of the zero polynomial");
    keel::Array<RealRootSolution> out;
    if (p.deg() < 1)
        return out; // non-zero constant: no roots

    UPoly sq = p.squarefree_part();
    sq.make_monic();
    const keel::Array<RootInterval> ivs = isolate_real_roots(sq); // ascending

    // Exact rational roots through the full factorization: a root r
    // of the linear factors of the squarefree part. The interval
    // bracket identifies which isolated root it is.
    keel::Array<Rational> rationals;
    for (const UPoly &f : factor_over_q(sq))
        if (f.deg() == 1)
            rationals.push_back(f.coeff(0) * Rational(keel::i64{-1}));
    keel::sort(rationals.begin(), rationals.end());

    out.reserve(ivs.size());
    keel::usize nextRational = 0;
    for (keel::usize k = 0; k < ivs.size(); ++k) {
        RealRootSolution s;
        s.carrier = sq;
        s.real_index = keel::as<keel::i32>(k);
        s.interval = ivs[k];
        // Matching rules against boundary ambiguity: a rational root
        // sitting ON a bracket boundary belongs to ITS OWN exact
        // interval (r, r], never to the neighbour whose hi (or lo)
        // merely touches it. Exact brackets match by value; a
        // non-exact bracket only matches a rational STRICTLY inside,
        // and then the bracket sharpens to the exact point.
        bool matched = false;
        if (nextRational < rationals.size()) {
            const Rational &r = rationals[nextRational];
            if (ivs[k].is_exact()) {
                matched = r == ivs[k].hi;
            } else if (r > ivs[k].lo && r < ivs[k].hi) {
                matched = true;
                s.interval = RootInterval{r, r}; // sharpen
            }
        }
        if (matched) {
            s.is_rational = true;
            s.value = rationals[nextRational];
            KEEL_DEBUG_ASSERT(sq.eval(s.value).is_zero() &&
                   "matched rational is not a root");
            ++nextRational;
        } else {
            KEEL_DEBUG_ASSERT(!ivs[k].is_exact() &&
                   "exact interval without a rational root: inconsistent");
        }
        out.push_back(keel::move(s));
    }
    KEEL_DEBUG_ASSERT(nextRational == rationals.size() &&
           "unmatched rational root: isolation inconsistent");
    return out;
}

} // namespace stem::cas
