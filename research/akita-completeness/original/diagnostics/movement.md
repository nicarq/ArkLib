# Direct prices at every sign prefix

Start at `6a00f00fb`. Fix the actual shared setup, points, earlier proposals through X₂, the actual L₂ supports and the auxiliary pairing. This fixes the [earlier offsets](offset_tile.md) g, including all 300 image products, openings and the bit allowance. In particular this applies on a leaf of residual image rank zero. Conditioning on the rest of the tape extends the same argument to every other rank. [Stock.laterMask and Stock.masks](../StockSampler.lean) leave 930 independent fair signs before L₂ passage. No acceptance, price, coverage or score indicator is used to condition their distribution.

For the [surviving count K](sign_score.md), positive charge requires the actual direct price U ≥ T+1, with T = 499200000000. Use any fixed order of the signs. A quote P is any real function of the prefix and fixed data with final value U. In the calculation below the quotes use the original response at all three digit planes. Other gates remain in K. Neither K nor its minimizing graph is recomputed after a test.

## A test with an optional stopping time

At a node let P₊ and P₋ be its two child quotes. Put

    d = (P₊ − P₋)/2,    b = (P₊ + P₋)/2 − P,    f(x) = min(|x|, x²/2).

For a positive rate q fixed at a chosen starting prefix a, accumulate along a path through b′

    S = q (P(b′) − P(a) − ∑ b) − ∑ f(q d).

The exponential of S is a nonnegative supermartingale. Each fair step adds ±qd−f(qd), regardless of how the prices of the two children were calculated. The predictable drift b includes **all** rounding, saturation and approximation effects. Stop at the first S ≥ 129. The conditional probability of ever stopping is at most exp(−129) < 2⁻¹⁸⁶. Equivalently use the scaled prefix function zero until a and q(P−P(a)) in its subtree. One test may use a different rate at every node at the same starting depth, fixed before the next sign. The disjoint prefix masses sum to one.

Use up to 32768 tests across all orders, starts and prices. Restrict K to the [original good submeasure](survivor_load.md#combining-actual-earlier-comparisons) and delete an occurrence if any test stopped on its path. Call the remaining count M. The additional charge in E K is at most 512·511·32768/2¹⁸⁶. Together with the earlier exceptions this still costs below 2/2¹⁵⁰. Consequently

    E[M] ≤ 4054/2¹⁵⁰    implies    E[K] ≤ 4056/2¹⁵⁰.

The first inequality is open. This discharges the whole contribution of detected price movements without a union over stopping depths. It leaves the original first-passing budget, (33), and later stages unchanged. It does not claim the deleted set itself retains the sign alternatives proved for K. Apply those requirements to K before deletion.

One useful choice is q = 258/G at any node with G = T+1−P(a) > 0. Use the zero scaled quote at starting nodes without positive gap. A remaining charge must satisfy, on the suffix from each tested start,

    ∑ b + ∑ min(|d|, 129 d²/G) > G/2.

The same necessity holds up to each earlier crossing of T+1 following a. In particular when the cumulative drift is at most G/4, the sum of squared half-differences must exceed G²/516. A test from each of 930 depths plus 20 fixed rates fits for each of 32 combinations of order and quote. The observed path approximations need no probabilistic error allowance.

[SignScore.lean](SignScore.lean) proves `moving_price_pay` for an arbitrary finite family on the fair tree. Its hypotheses are the leaf cost cap and a prefix witness on every positively charged leaf of the deleted cost. Lists store the newest bit first. The proof constructs a score stopped at its first crossing. The theorem `price_budget` assumes the preceding exception bound, the new payment, the remaining estimate and the decomposition of the total. It verifies their addition. These are conditional Lean theorems. The stock interpretation, the sign paths below and the new numerical measurements are separate.
