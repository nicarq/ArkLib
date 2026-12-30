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

## Computing a whole price path

Run `python3 -B diagnostics/movement.py` from original with NumPy and a C++20 compiler. The driver rebuilds two [earlier replays](sign_score.md#computing-the-path-exactly) and compiles the [integer calculation](movement.cpp). Input consists of the actual packed X₂ and an ordered list of 930 signed taps. First use natural order leaving the first eight taps of row 25 last. Then reverse the other 922. Each split evaluates both children of the observed prefix, including the one not taken. All visits to the same tap use the same sign.

For each unrounded letter and a given partial sum x, the yet unobserved signs have known coefficient magnitudes. Average their squared digits backwards on the 128 representatives of the reachable parity modulo 256. For magnitude a the update averages the entries at x−a and x+a. The low and middle squares are periodic. For the high digit h keep its first moment m and second moment s. On replacing x by x+256q they become m+q and s+2qm+q². At each step store fixed-point entries with denominator 2³⁶ rounded down on the canonical residues, extending the resulting table by that same translation rule. This uses the prefix and remaining magnitudes only. The implementation uses 64-bit signed integers. Absolute raw sums are at most 14880. For example the magnitude of the stored first moment in units of 2³⁶ is at most 60 plus 930/2³⁶. During averaging the errors in the canonical second moment accumulate at most ∑_{j=1}^{930}(2j+1)/2³⁶ from the operations above. A three-plane column sum is well within 64 bits even with a 4096 bound per squared digit and six cells of weight 224. Exact martingale identities for rounded tables are unnecessary.

Form the per-column price from this proxy energy using the original offsets. Test the usual upward bin, linear interpolation, and interpolation with a half-bin shift on nonintegral bins. Interpolation weights are rounded down at denominator 16384 and each increment rounded down to an integer. Clamp negative proxies to zero, and at the leaf use the exact upward price in all versions. The experiment checks both children at each of the last eight splits against the independently enumerated 256 completions.

For a fixed q = 1/h, the quoted upper figure along a path is

    P(root) + ∑ b + 129 h + ∑ min(|d|, d²/(2h)).

Use the minimum for h = 2¹⁵,…,2³⁴ and round up. Except for the paid paths, U cannot exceed this figure. The figure depends on the sampled signs. It is **not** a bound for every completion of the tape.

| Earlier replay | Actual U | Upward | Linear interpolation | Half-bin |
|---|---:|---:|---:|---:|
| First | 75208853047 | 80983742059 | 79861679561 | 80237140747 |
| Dense | 409307275505 | 1287243494814 | 1285146149951 | 1286538591490 |
| Dense with all row 25 signs negative | 1130082988467 | 3634493792012 | 3629160767385 | 3632788476869 |

The table uses the first order. The other order also clears the first path and fails to clear the second. The direct reprice is much looser than the earlier fixed linear statistic on the dense path. Neither of the first two paths even satisfies U > T.

## A genuine fixed-image obstruction to dropping earlier costs

Keep the same support words and image as in the dense replay. All signs pass the raw L₂ range test by the deterministic absolute bound 323 checked on X₂. The 601 positions of [the dense construction](joint_gate.md) have only row 25 nonzero, constant −8. Their low energies are fixed at 14336. Their common middle energy Z depends only on the 31 signs in row 25. The direct price using just these low and middle energies, zeros elsewhere and the true offsets is 499059293559 at Z = 4889 and 501466327516 at Z = 4890. Thus Z ≥ 4890 forces U > T regardless of the other 899 signs.

For this **fixed** support split the taps into 15 and 16 in spatial order. Write a and b for their two sign sums. For each half tabulate the signed prefix sums at its sites. Up to the first tap in the second half, the middle digit is the balanced reduction of (a+b+1)/2 minus the first prefix. Afterwards subtract a and the second prefix. Group by a and b. The two contributions to Z now add. Sorting the second list and counting strict lower tails for the first counts every sign choice exactly once. The [checker](movement.py) finds

    Pr(U > T | these earlier folds and supports) ≥ 89413744 / 2³¹ > 1/25.

On the all-negative row example the existing row calculator gives 175668 ordered raw hits and exactly 164268 minimum hits under the ten graph constraints. These are prices and graph statistics before the other charge indicators. Neither number is a lower bound on K. The [earlier grid exception](sign_score.md#results-and-decision) already excludes this history and support independently of the signs. This disproves a uniform conditional small-tail argument on unrestricted fixed images if it drops the earlier good-event restriction. It leaves the actual required mean on the surviving submeasure open.
