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

## Why the endpoint budget alone stops short

Here is a sharp limitation of the endpoint information. It also bounds how many edges can evade a given movement test. For n columns with nonnegative excesses of total at most B and each at most P, consider edges whose endpoint excess sums to at least 2h. For P < 2h call a column heavy if its excess is at least h. There are k ≤ B/h such columns. Sort their excesses x₁ ≥ … ≥ xₖ. Every other column with d > 0 heavy neighbors spends at least 2h−x_d. There are no light-light edges. Thus the number of unordered pairs is at most

    binom(k,2) + min(k(n−k), floor(max over 1 ≤ d ≤ k of
                   d (B−(k−d)h−d x_d)/(2h−x_d))).

For k = 0 use zero. Indeed the best ratio d/(2h−x_d) times the remaining budget bounds all cross edges, and the heavy columns have already spent at least d x_d + (k−d)h. Each displayed ratio with its budget is monotone or constant in x_d. Check h and min(P,(B−(k−d)h)/d). This general test never requires a rank condition. If the individual cap is unavailable one can revert to [the total budget](survivors/01.md) or simply count all pairs.

At one eligible whole grid for each physical group, take B = 61875, P = 13750, n = 512. Even a grid crossing a row boundary uses at most one support per endpoint position. For h = 6965 the formula gives at most 382. Only k = d = 2 can exceed 381. If x₂ ≤ 13749 using that smaller endpoint in the d = 2 ratio gives fewer than 381 cross edges. Otherwise less than 34377 remains, each light neighbor costs at least 180, and there are at most 190 such neighbors. Thus at most **381 unordered pairs** start at or above 58302. In particular only 762 ordered charges can avoid the positive-gap test for this reason. For h = 6920 the formula gives 764 unordered pairs. Outside these pairs the sign movement inequalities hold with t = 90 on every K hit. These are counts on the same earlier data and support, including across sign completions.

The 381 bound is sharp for the nine single-group caps alone. The [exact construction](survivor_pairs.py) assigns excess 13750 to two columns and 180 to 190 other columns. It splits each across its actual two low positions so all nine budgets hold. Put the hypothetical starting means at their caps. The two heavy columns match each other and every one of the 190 light columns. This is an extremizer of the inequalities only. A real X₂ and its setup are not supplied. In particular the construction ignores any additional pair comparisons, sign paths, graph and price restrictions. It supplies **no lower bound on K**.

Run `python3 -B diagnostics/survivor_pairs.py` from original to check the endpoint calculation, all 1716 sorted six-column vectors in the reduced instance and the physical assignment.

## Combining actual earlier comparisons

Use also [the two-group test](survivors/48.md), picking at most one product pair for each of 36 pairs of distinct groups before setup. Each comparison costs less than 2⁻¹⁷⁷ on the common good measure. If two endpoints share such a pair of groups, eᵢ + eⱼ ≤ 6805. This gives the movement test at t = 7125.

Apply [the support test](survivors/40.md) at a smaller cost. At position t let L count odd entries in the 30 packed input cells before the fresh supports. For each site let N count tapped odd coefficients. For an integer k from 2 through 16 use

    Pr(N < b) ≤ k^(b−1) (binom(128,31)/2⁹⁸)^30 (1−(k−1)L/(3840 k))^930

when b is positive. The proof of note 40 uses weights 1 and 1/k and works unchanged. Take the largest b up to 930 for which some k gives a bound at most 2⁻¹⁸⁸, with fallback zero. This choice depends only on the earlier cell, so no union over k or b is needed. Its low excess is at most 224 times

    32·(924/1000)^b + 8·(708/1000)^b + 2·1{b=0}

outside these events. Add the four actual cell bounds and subtract from 13930 to get another movement threshold. For example, if all four counts L are at least 1461 one can take t = 13928. Smaller counts incur no extra structural assumption. Use whichever of the valid bounds is strongest.

The [trace checker](survivor_odd.py) verifies the combined exceptional budget

    2⁻¹⁶⁸ + 65·44·2⁻⁴⁰⁹⁵⁸ + 2⁻³²⁰ + 229·2⁻¹⁸¹ + 512·2⁻¹⁷⁸
    + 9·2⁻¹⁷⁴ + 36·2⁻¹⁷⁷ + 2¹⁷·2⁻¹⁸⁸ < 2⁻¹⁶⁷.

Use these events once inside E K. On their complement retain K itself, with thresholds derived above at each sampled history. Thus **4054/2¹⁵⁰ for that remaining submeasure suffices** by the pointwise bound K ≤ 512·511. This charges no conditional normalization and makes no additional selection of passing attempts. None of the other optional pruning costs in the ledger is being added here.

Run `python3 -B diagnostics/survivor_odd.py` from original with the existing C++ replay toolchain. For the [first replay](residual.md), the 1024 counts L range from 1461 through 1811. For the [dense lift](joint_gate.md) they range from zero through 67, so this particular test supplies zero positive tap guarantees there. These are observations on two earlier histories. Neither estimates their probability or the frequency of surviving movements. The [exact translation refinement](survivors/49.md) can separately replace 6875 by 6872 at the same cost. The 381 example above concerns the displayed 6875 relaxation only.
