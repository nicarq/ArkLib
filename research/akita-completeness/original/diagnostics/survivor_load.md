# A simultaneous sign movement requirement for K

Keep the earlier law, exceptional sets and predetermined assignments of [the paired calculation](survivor_mean.md). Use these improved thresholds **in place of** its four cutoffs. The combined loss in E K is still strictly below 2 units of 2⁻¹⁵⁰. All inputs are included. In particular an absent source is still charged at 9408 per low position. Write eⱼ for the actual sum of positive excesses over 4928 in the two low cells.

| Comparison | New cutoff | Rate times 128 | Exponent paid per comparison |
|---|---:|---:|---:|
| Whole grid, 128 cells | 6875 | 201 | 181 |
| Partial grid, eight cells | 6618 | 208 | 181 |
| Opposite positions, two cells | 6400 | 212 | 178 |
| Two donors in a group, up to 128 cells | 3180 | 413 | 174 |

Thus μⱼ ≤ 22186 + eⱼ and ∑ eⱼ ≤ 6875 W + 6618 P + 9408 M with the original assignment counts. On covered columns eⱼ ≤ 6400. Every pair of covered endpoints has gap at least 1130. At nine whole grids five disjoint pairs starting above the hit threshold remain impossible. Using only the total budget still gives 2038 pairs before enforcing the individual caps.

## Integrating the actual mask support

The two independent refinements are [counting pack pairs across translates](survivors/27.md) and [charging support residues](survivors/33.md). To combine them, condition first on the actual supports. Each donor cell uses one row with 31 distinct taps. A given packed coordinate at r appears at total weight 62 minus the number of taps congruent to −r modulo four. Take i the minimum residue count over all rows used in the comparison and put L = 62−i. A whole grid can cross a mask boundary and uses at most two rows. A partial grid uses at most two. The opposite positions and the two donors within one group also use at most two. Hence the two Hölder loads can be taken to be L and 2L.

For d donors at a site let Aₖ denote the rounded parity moment of the [two-step calculation](survivor_mean.md) for 31d taps and k complete pack pairs. The weighted average of k per cell is at most 45d/4 by summing the translate count in note 27 over its d donors. The exact checks give a nondecreasing chord from A₀ to A₁₅d dominating every Aₖ at each rate used here. Weighted AM–GM therefore gives a moment bound with A = (A₀+3 A₁₅d)/4. Round A up at scale 10⁷. No independence between supports or sites was used to take this average.

For each cutoff c and rate q/128 the marginal cost at fixed supports is bounded above by

    1.001 (A^(224n) · 2^(−qc/64))^(1/(2L)).

Here n is the number of cells. The factor in parentheses is below one. The checker uses E with 1.001¹²⁴ A^(224n) < 2ᴱ, so the displayed expression is below 2^((64E−qc)/(128L)). This last bound is largest for the smallest i. To dominate the one-row case include a second independent dummy row when necessary.

One original row is uniform on the first 2⁹⁸ weight-31 subsets in colex order. Count these exactly by taking complete initial intervals of k-subsets of [0,n), then fixing n in the remaining ranks and recursing with k−1. For each interval enumerate the four counts by residue with multiplicity equal to the product of the four binomial coefficients. Add the already fixed residues before taking the minimum. If Tᵢ counts supports with minimum at least i, the probability of minimum i across two independent rows is (Tᵢ²−Tᵢ₊₁²)/2¹⁹⁶. Average the fixed-support upper bounds with these probabilities, rounding each exponential upward by its chord on a unit interval. This is before passage and before the auxiliary pairings. The resulting bound is strictly below the cost in the table for each comparison. No averaging over a newly sampled support after selection is involved.

## Consequence on sign paths

For endpoints i,j choose t > 0 with eᵢ + eⱼ ≤ 13930−t. Then the true starting gap g = 58302−μᵢ−μⱼ is at least t. For a K hit, the original statistic for the positive actual gap survives. With d the half-differences of the conditional **pair** means on its sign path, this forces

    t/2 < ∑ min(|d|, 129 d²/t),          t² < 258 ∑ d².

Indeed the first inequality at g follows from A(g) > g. Lowering g to t decreases the left side and increases each summand. The second follows by dropping the linear alternative. One may always take t = 1130 on covered pairs. The [Lean check](SurvivorMean.lean) proves the revised arithmetic and both implications under the stated hypotheses. In particular the statistic still uses the original gap, with no new tilt or union cost. This is a restriction on the path, not a tail estimate for its frequency.

Run `python3 -B diagnostics/survivor_load.py` from original. The exact check compares all 792 nonempty colex prefixes of weight five on twelve sites, enumerates the stock histogram, and compares eight candidate rates per row of the table. The grid integrations remain written arguments.
