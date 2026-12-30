# Exact one-letter supports force a large decision tree

Consider a particular way of trying to bound [(75)](../sign_carry.md). Given earlier data and supports, reveal individual sign bits in any adaptive order. At each node compute the **exact** possibilities for each unrounded letter separately, restricting that letter to the passing range. Take the Cartesian product, retaining each letter's low, middle and high digits jointly. Prune by proving that every array in this product either has direct price U at most T or has no unavoidable ordered hits. Even exact graph minimization is allowed.

On the original [rank-zero replay](../residual.md#a-rank-zero-exposure-in-the-original-folds) with the supports of [the sign experiment](../sign_energy.md), this test leaves more than \((1-2^{-11})2^{234}\) nodes at depth 234, regardless of the sign order. Residual affine image rank is zero and binary energy rank is 929. These ranks refer to different maps.

This is a computational obstruction for that test only. Other tests, including earlier exclusion, joint feasibility, window bounds, coverage, q₀, or a budget for a whole node, can bypass it. The replay is a rare earlier observation. Nothing here lower bounds the stock charge or the probability of exhaustion.

## Counting surviving prefixes

Fix the actual 30 supports obtained by decoding 30 consecutive 129-bit words from Python Random(69). For every letter write the unrounded integer response as a signed sum of 930 coefficients c. The largest sum of squared coefficients over the 131072 letters is 32586. Independence before passage and the power series inequality cosh(x) ≤ exp(x²/2) give

    Pr[any |Y| ≥ 1152] ≤ 2 · 131072 · exp(−1152²/(2·32586)) < 2⁻¹¹.

Indeed apply exponential Markov with parameter 1152/32586 in both directions. The checker uses the first 41 terms of the positive exponential series for the strict comparison. Call all other assignments good. Every node at depth k has probability 2⁻ᵏ under the fair sign law, even if its choice of new bit depends on earlier answers. It suffices to show that no node containing a good assignment can be pruned at k ≤ 234.

## A simultaneous test within each letter

For b equal to 5 or 6 and magnitude a, let n be the shortest run such that every sequence y, y+2a, …, y+2an includes a value with both low and middle digit of absolute value at least b. Check all 256 initial residues. Discard a unless 2an ≤ 760. If n unfixed coefficients have this magnitude, changing only these signs visits the entire progression from its minimum, regardless of their original orientations. Starting at a good assignment, every value stays within [−1911,1911] inside the passing range [−2184,1911].

With multiplicities cₐ before branching, losing this guarantee requires at least

    D(b) = ∑ over retained a of max(0, cₐ − n(a,b) + 1)

fixed signs at that letter, as the magnitude classes are disjoint. The minimum D(5) is 256. Force 6 where D(6) > 234, and 5 elsewhere. This gives a lower bound on both squares in the **same** scalar completion. The product test can select these scalar completions simultaneously. They need not agree on the underlying signs.

Weight the two squares exactly as in the stock placement at 3t and 3t+1 modulo 512, dropping the nonnegative high square. Even with that loss the minimum column energy is 29253, so all 512·511 ordered pairs hit. With the fixed offsets the direct price is at least 738313217058, above 499200000000. Among feasible graphs the minimum directed count would be 251462 if needed. The node survives. At 235 the same energy certificate gives a minimum of 29143, which by itself does not force all pairs.

## Reproduction

Run `python3 -B diagnostics/sign_projection.py` from the original challenge directory. It rebuilds the two earlier folds with [the stock replay](../residual_tape.py), checks both trace hashes, counts the absolute coefficients of each negacyclic shift and evaluates [the actual direct tables and all graph tests](../band_rows.py). The fixed opening and images are reused only where independent of the fresh signs. These are integer calculations and a written proof. No stock hypothesis is discharged. A useful computation needs either cross-letter dependence or a budget for whole groups of signs.

## Stopping early

Give each terminal leaf of an adaptive tree a nonnegative price p at least the largest feasible minimum count on scalar completions with U above T, ignoring other gates. A leaf priced below 251462 either contains no good assignment or fixes more than 234 signs. Its original good mass is at most 2⁻²³⁴. Thus with N leaves,

    E p > 251462 (2047/2048 − N/2²³⁴).

The private Lean lemma [`sign_projection_limit`](../SignCarryScope.lean.in) proves this implication from the good mass, the per-leaf bound, nonnegativity and an indicator bounded above by one. It applies to arbitrary finite labels. The numerical inputs above and the interpretation as a decision tree are outside Lean. This conditional lower bound applies to the relaxed computation for the fixed earlier data and supports. An average over earlier data can afford to leave this particular leaf expensive.
