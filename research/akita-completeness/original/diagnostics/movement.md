# Direct prices at every sign prefix

Start at `6a00f00fb`. Fix the actual shared setup, points, earlier proposals through X₂, the actual L₂ supports and the auxiliary pairing. This fixes the [earlier offsets](offset_tile.md) g, including all 300 image products, openings and the bit allowance. In particular this applies on a leaf of residual image rank zero. Conditioning on the rest of the tape extends the same argument to every other rank. [Stock.laterMask and Stock.masks](../StockSampler.lean) leave 930 independent fair signs before L₂ passage. No acceptance, price, coverage or score indicator is used to condition their distribution.

For the [surviving count K](sign_score.md), positive charge requires the actual direct price U ≥ T+1, with T = 499200000000. Use any fixed order of the signs. A quote P is any real function of the prefix and fixed data with final value U. In the calculation below the quotes use the original response at all three digit planes. Other gates remain in K. Neither K nor its minimizing graph is recomputed after a test.

## What remains to prove

The target E[K] ≤ 4056/2¹⁵⁰ remains open. On the actual earlier good submeasure, retain a charged edge in M if none of the allocated tests below removes it. A sufficient remaining inequality is **E[M] ≤ 4054/2¹⁵⁰**. The budget applies to any fixed choice of tests with the stated measurability and size. It does not pay for choosing the best order after seeing the signs.

| Deduction | What is removed from the required mean | What survives |
|---|---|---|
| [Stopped price](#a-test-with-an-optional-stopping-time) | Charges whose adapted price score crosses 129 at any depth | Large price with too much drift or accumulated fee |
| [Stopped low cells](#keeping-the-earlier-comparisons-during-the-sign-exposure) | Tested positive-gap hits with insufficient movement after reserving donor signs | Large joint movements and all untested edges |
| [Weighted residues](#pricing-nearly-maximal-lows-without-a-rank-assumption) | Near-maximal lows that violate the rank-dependent cap | The rest, including every edge where the bound is deterministic |
| [Pair-law limitation](#even-a-sum-of-arbitrary-pair-functions-has-a-floor) | No charge removed | A necessary earlier-mass condition for using a sum of pair functions |

The comparison uses three different levels of evidence. The [private Lean checks](sign_score.md#verification-scope) verify abstract fair-tree implications and arithmetic. The identification of the stock hypotheses is a written proof. The two fixed replays test the hypotheses and limitations of candidate methods. They are not samples from which the probability of an earlier history can be inferred.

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

## Keeping the earlier comparisons during the sign exposure

At a low cell t, let R be any reserved subset of the actual taps. Put

    W(t,R) = ∑ᵢ wᵢ ∑_{h=1}^7 bₕ ∏_{k∈R} |cos(πh cᵢₖ/8)|.

Here c includes the tap's negacyclic wrap and [the seven coefficients](sign_center.md#low-means-using-one-earlier-product-at-a-time) b sum to 42. Write Dₜ(p) for the low cell's conditional mean after prefix p. Until the first sign in R is read, inclusive of the prefix just before that read,

    Dₜ(p) ≤ 4928 + W(t,R).

In fact the Euclidean length of the vector of Dₜ increments up to any such prefix is at most W(t,R), and the sum of their absolute values is at most 101 W(t,R)/20. These statements are pointwise on every path. For one site and one harmonic, exposing k multiplies the character by a phase in place of its mean cosine. The change has modulus |sin θₖ| times the product of the remaining cosine moduli, with θₖ = πh cᵢₖ/8. The squares telescope because sin²θ = 1−cos²θ. For absolute values use |sin θ| ≤ (101/20)(1−|cos θ|). A nonunit cosine here has modulus at most cos(π/8) < 924/1000, and 1924/76 < (101/20)². Telescope again, then use the triangle inequality for the sum of harmonics. The constant and parity terms never move and total at most 224·22. Remaining unrevealed signs outside R only decrease the bounds. This argument uses single sign reveals, without a change of coordinates.

For a whole donor row W is exactly the [grid envelope](survivor_mean.md#keeping-the-fourth-harmonic) using B plus the fourth harmonic. Thus [the earlier payments](survivor_load.md) bound the same sums of W even at different stopping prefixes for different cells, provided the assigned donors are still unread. No union over prefixes or new comparison is needed. Use W = 9408 for an empty reserve. One can always stop at the root and use Dₜ([]) itself. This removes an assumption of small early low movements. It gives no automatic control over the last donor signs.

For each ordered edge use its two columns with two cells per plane in each. Choose for each low cell a stopping time σₜ and a deterministic upper bound Bₜ on Dₜ(σₜ) from the fixed pre-sign data, for instance the bound above. A single sign order serves the edge. Take the sum of the following processes.

* For each middle or high cell, take the change in its conditional mean from the root.
* For each low cell, take Dₜ(p) minus its value at the earlier of p and σₜ.

The sum Y starts at zero and is a martingale. Each low increment is either retained or dropped before reading the bit. At a charged leaf, [the two other means](survivor_mean.md) give

    Y ≥ g = 58302 − 4(5444+721) − ∑ₜ Bₜ.

For g > 0 apply the stopping test to 258 Y/g with cost at most one for this edge. For g ≤ 0 skip that test and keep its entire charge. The same argument works for every residual rank. For each schedule one test on each ordered edge together costs as much as one test at the full cap in the preceding budget. For example 30400 common tests and 2368 schedules per edge fit. Here M deletes individual detected edges as well as edges detected by a common test. On every remaining tested hit, the half-differences r of Y satisfy

    ∑ min(|r|,129r²/g) > g/2,    258∑ r² > g².

This removes the contribution of hits violating either necessary condition. It gives the actual earlier offsets and other gates their original mass. It does not bound the undetected count or allow us to rerun an earlier exclusion on M.

## When a low statistic can first change

Fix any set of m low letters. Collect their signed input coefficients in a matrix C with one column per sign. Conditional on an ordinary sign prefix, the residues of the unrounded letters modulo 16 have a fixed parity in each coordinate. Subtract these parities and divide by two to obtain an eight-valued letter in each coordinate. The conditional distribution of this vector is uniform on the product if and only if

    for every nonzero h in (ℤ/8)^m there is an unread k with h·Cₖ = 4 modulo 8.

Indeed up to a fixed complex phase each character mean is the product over unread k of cos(π h·Cₖ/8). A finite law is uniform exactly when all its nonconstant character means vanish, by summing the geometric series for every coordinate. This equivalence needs no independence between the letters. It tests the original shared signs. If it fails, retain the actual product, including its phase when needed.

For m = 1 this requires taps divisible by precisely 1, 2 and 4 among the powers of two. The eight sign choices of three such taps already give all residues of the fixed parity. The first differing valuation distinguishes any two sums modulo 16. For m = 2 test the axes and 15 representatives with both entries nonzero after identifying odd multiples. Multiplication by an odd unit fixes the residue 4. In particular pairwise uniformity does not assert uniformity of the whole row.

The [low checker](movement_low.py) runs within the price replay. It exhausts all 4096 coefficient triples modulo 16 and checks every translation for triples giving eight residues. In the following checks the natural order means row order then increasing support position without the eight-tap permutation of the price table.

* On the [first rank-zero replay](residual.md#a-rank-zero-exposure-in-the-original-folds), the final 106 taps pass all singleton tests across 131072 letters. At 105, two letters fail. Greedy selection by most uncovered site and valuation pairs gives a sufficient set of 56 taps, checked by a second union. It need not be minimal. Reading these last keeps every individual low law fixed throughout the first 874 reveals on **all** paths.
* The four low cells of columns 0 and 1 have indices 0, 512, 171 and 683. For their 512 letters all 130816 unordered pairs pass with the last 124 natural taps. Thus every function of their single and pair distributions is fixed through the first 806 reveals, including every conditional moment of degree at most two in the individual squared low digits.
* On the dense replay even all 930 taps leave 129756 singleton tests failing, and 130753 of the same 130816 pairs fail. No independent-letter substitution is valid there. These counts concern the fixed folds and supports only.

In the score used here each increase is at most 1/2, since ±x−min(|x|,x²/2) ≤ 1/2. This is [`score_capacity`](SignScore.lean), for an arbitrary real prefix function. While the two children have identical quotes the score does not change. So any quote depending only on the indicated single laws in the greedy order can reach at most 28, and one depending only on the indicated single and pair laws in the natural order at most 62. Both fall short of 129 even with optimal scaling. The statement requires identical quotes on equal summaries at the same depth. It leaves open different orders, earlier dependence on other planes and higher interactions. A late change to the true price as terminal quote cannot recover the lost steps.

## An obstruction independent of sign order

On any fiber with pairwise uniform eight-valued letters Xᵢ, take any additive function F = a + ∑ dᵢ(Xᵢ), centered so E dᵢ = 0. Assume F ≥ 0 only on the actual sign support. For any reachable z put cᵢ = 8·1{Xᵢ = Xᵢ(z)} − 1. Then E cᵢ = 0 and E cᵢ dⱼ is dᵢ(Xᵢ(z)) for i = j and zero otherwise. Hence

    F(z) = E[(1+∑ cᵢ)F] ≤ (1+7m) E F.

[Lean](SignScore.lean) proves `additive_floor` from these centering, cross-moment, pointwise and mass hypotheses. The implication from the actual tap test is the written argument above. The constant can be sharp. The checker constructs nine pairwise uniform letters on 64 equally likely outcomes from the two coordinates and the eight slopes over the field of eight elements. The additive function 1+∑ cᵢ at the origin is 64 there and zero elsewhere. Both the pair counts and all 64 function values are checked directly.

Thus on the first replay an additive majorant using the 512 indicated letters would cost at least 1/3585 if it covered even one actual hit at value one. This exceeds the whole remaining bound 4054/2¹⁵⁰ by a factor greater than 2¹²⁶ **before** weighting the earlier fiber. This does not exhibit a hit, impose a separate bound on each fiber or exclude summing sufficiently rare fibers. It rules out buying such a local bound merely by restricting additive majorants to the true sign support.

The next calculation should retain the dependence of the direct price on the middle and high digits at the same taps. For example test the conditional price changes after exposing the shared raw sums, with the low character factors above for unresolved taps. Include actual earlier grid weights and retain the charged edge and price on the same completion. The unresolved estimate is the expectation of M on that prior. The 50 [research notes](movements/README.md) explore alternatives. Their optional extra payments are not in the budget used here.

## Even a sum of arbitrary pair functions has a floor

A sharper test of the missing information uses **only actual sign completions**. Whenever a set of h signs supplies all the preceding single and pair zeros, a sum F of arbitrary functions of at most two of these low letters has the same expectation on every subcube obtained by fixing the other signs. The functions may use the fixed earlier tape and supports. They must stay fixed when the first signs change. If F is nonnegative on all reachable leaves and covers even one hit at value one, fix that hit's other signs. The subcube has an atom contributing at least 2⁻ʰ. Thus the full mean is at least 2⁻ʰ too. The same proof works whenever these conditional expectations agree, with no uniformity or rank assumption.

With h = 124 this exceeds 4054/2¹⁵⁰ by a factor 2²⁶/4054 > 16553. More generally the original budget permits at most 4054/2²⁶ in earlier mass where a bound of this form pays for even one hit per fiber, if using only the remaining allowance. When applied edge by edge this is a bound on the **sum** of those masses. It is a necessary condition for this technique. There is no corresponding lower bound on actual failure. [Lean](SignScore.lean) proves `leaf_capacity`, `pair_floor` and the separate numerical comparison `compare_bound` from nonnegativity, a hit, suffix length and the expectation equality.

The first replay gives a direct check that these two measures can disagree on a real sign observable. Write the signs as 1−2b. The raw vector modulo four is determined by Cb modulo two and the all-positive raw vector. The 512 rows have binary rank 512 over all signs and 124 over the last 124. A fixed reachable pattern of low digits modulo four therefore has probability 2⁻⁵¹² under the true law. On the subcube through its witness that probability is 2⁻¹²⁴. Both laws have identical one-letter and two-letter marginals. Only the former has the actual distribution of all signs. Using this subcube as the protocol law would be incorrect.

## Pricing nearly maximal lows without a rank assumption

At any edge choose independent binary rows of C among sites of even raw parity. The choice uses only the earlier data and actual supports. Each of these r sites has a fair, independent residue choice between 0 and 2 modulo four, by surjectivity with equal fibers. For a letter of parity even its maximum square is 64, but at residue 2 its maximum is 36. Odd letters have maximum 49. Denote the weighted sum of these unrestricted maxima by A. Use the polynomial

    H(z) = ∏ over chosen sites i of (1 + z^wᵢ).

Let m be the least nonnegative integer with 2¹⁸⁶ ∑_{j≤m} [zʲ]H > 2ʳ. Except with probability at most 2⁻¹⁸⁶, total low energy is at most A−28m. Indeed the total weight of residue-2 sites in this basis has law H/2ʳ. A failure of the cap needs weight strictly below m. If r < 186, including r = 0, m = 0 gives the deterministic cap. Charge the violations as one of the 32768 full-cap allowances, summing the unit cap over ordered edges. For example keep 30400 common tests, 2367 stopped schedules per edge and this one test. This removes these extreme low outcomes for arbitrary inputs. The remaining bound is still E[M] ≤ 4054/2¹⁵⁰, now deleting these violations too.

For the first two columns in the first replay, 257 even rows are independent, with 64 weights one and 193 weights two. The integer coefficients give m = 21 and A = 50654, leaving a cap of 50066. Just counting mismatches would only force 13. On the dense replay the 425 even rows have rank 65. They get the deterministic fallback. This comparison is independent of residual setup rank.

To see the quantitative gap, suppose middle and high together contribute at most their combined root **bound** 24660 at the leaf. A hit would then need at least 33642 from the four low cells. The new cap does not suffice even in this subproblem. To measure the loss of dropping the common sign constraints, take a uniform four-vector over the eight-element field defined by x³+x+1. Use as output letters all 512 linear forms with coefficient vectors (1,a,b,c), one per site in physical order 0, 512, 171, 683. Every two forms are independent. Translate each by a field constant and convert its three-bit value x to the balanced residue of 2x plus the actual parity. These single and pair laws match the first replay exactly.

The checker enumerates all 4096 vectors. Translating each letter by field element 4 gives two low sums at least 33642 and a maximum of 50654. The second translation, 512 consecutive randrange(8) calls on one Random(69) stream, gives none and a maximum of 22106. The first maximum fails a real constraint. On the prefix with the first 806 signs positive, making every even letter equal −8 requires Cb = C1/2 modulo two on the even rows with variables only in the suffix. The coefficient rank is 124 and the augmented rank is 125. Over all signs the even residue pattern has probability only 2⁻²⁵⁷. These are counterexamples to inferring the low tail from pair marginals alone. Neither synthetic law is used in the claimed payment.
