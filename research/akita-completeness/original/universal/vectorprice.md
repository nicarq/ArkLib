# One fresh tail with alternative scores

Fix any input and ordinary query in [Stock.Challenge](../Challenge.lean). Use the same setup and one original fresh attempt at each of L0, L1 and L2. Denote the event of these three successes by S. A sufficient remaining hypothesis for stage three is

    Pr_fresh[S and V₁₇₇ > 39/40 and W₁₄₅ > 39/40] ≤ 0.975·2⁻¹³⁶.

This **is still open**. One can use either score in isolation. [Stock.third_of_scores](../DrawLaw.lean) checks the probability implication given the four displayed budgets there and the implications from passing each score. The score comparisons are written proofs with arithmetic checks. No change to the protocol, parameters or proof length is used.

**Which hypotheses does this remove?**

* V₁₇₇ uses the actual six response contributions in each column and only 123 T₂ image values at the valid positions. It removes three additional fourth-image values compared with [tier174](tier174.md).
* W₁₄₅ needs the actual low and middle response planes and 155 T₂ image values. It uses the preceding X₂ in place of all 1024 high response planes by [highpair](highpair.md).
* Both tests omit all opening values at L2, using the known prefix. Neither needs native surjectivity, an exceptional-input allowance, a local extension, a distributional hypothesis on directions or a hypothesis that any observable rank check passes. The positions may depend on the earlier observations. The maximum over all permitted positions is a sufficient, stronger diagnostic and can read more values.

## Tests on the physical columns

Use the exact selection and tie convention of [ordinary174](ordinary174.md). In V₁₇₇ keep the same 150 primaries and use a **fourth** position on each of the eight response rows by [fourthpair](fourthpair.md), in addition to all 19 positions of [sorttile](sorttile.md). There are now 27 secondaries. On some fourth positions the two parts are not consecutive. Each has the same 16 single and 48 double weights, which suffices for the exact energy identity, digit grid and prices. Both parts can therefore use the HALF table of sorttile. Use the corresponding two separate comparisons. In W₁₄₅ use just the 126 fixed primaries and 19 secondaries of highpair. Apply its Hₚ at column (3p+2) mod 512 and keep the actual low and middle contributions at their own addresses.

Use the first available opening rule in [open8](open8.md), replacing the fallback for rows 16–28 by the smaller [rawsix](rawsix.md) table. Use the normalized primary prices D and the fees of tier174 and highpair respectively. The number n of primary planes is constant across a tile, meaning eight consecutive columns starting at a multiple of eight. The score is the sum of its tile prices and its fee, divided by 512. On every tile the earlier price by subset sums remains valid. Take the minimum with the following additional price on tiles where the opening is absent, zero or certified by open8. All prices use the same binary caps, same nonnegative residuals and same positions.

## Eight simultaneous energy prices

For a 64-word half or a certified 32-word opening group let hᵢ count the ways to get energy i in one plane on the uniform digit grid. In n words there are n/4 single and 3n/4 double weights. Write M=max hᵢ and take the first maximizer m. For an attainable energy i give it charge zero up through m, and ⌊4 log₂(M/hᵢ)⌋ above m. This is a nonnegative integer, calculated by bit length. No monotonicity of the histogram is needed.

Under the grid law the eight charges are independent, each with the counts obtained by summing hᵢ by charge. Convolve eight times. The excluded mass is at most 2⁻¹⁶⁶ above total charge 710 on a half, and 2⁻¹⁷⁸ above 755 on an opening group. The checker subtracts the counted lower tail from the full mass, so coefficients outside the computed range are included in the upper bound. The same per-group comparison factors as for the 255 nonempty subsets apply to this one additional event. Zero substituted groups obey all the bounds.

For the price, multiply the 64-word charges and budgets by three and the 32-word ones by two. There are two halves per secondary and four groups per certified opening. Sum their budgets on the tile to B, to be shared across columns. For each group, at each charge up to its budget, bound the energy by the largest attainable at that or a lower charge. Take the increasing concave majorant of these pairs, continued flat at its maximum. To add the majorants with a common charge constraint, add the intercepts and concatenate their linear segments in decreasing slope order. This maximizes the sum, since any allocation carrying part of a smaller slope while a larger one is free can be improved by a transfer. In the same group slopes already decrease. This gives an upper bound U(y) on the total erased energy x in a column with charge y.

Use v=⌈x/50⌉. At charge zero allow v₀=⌈U(0)/50⌉. For larger v, obtaining that index requires x≥50v−49. Invert U for the least charge reaching 50v−49 and round **down** to thousandths. Stop when that rounded charge exceeds B, when U stops, or when the sum of singleton caps is exceeded. This creates a list of lower costs for each relevant v. For each column of retained energy r and n primary contributions, replace v on this list by the normalized price D(n,⌈r/50⌉+v) in the appropriate region. D is nondecreasing by its definition. Take the increasing concave majorant again, including the zero-cost point. The sum of the costs of actual indices on the eight lists is at most 1000B in thousandths. Fill that budget over the eight majorants by the same slope order and round up the last contribution. This upper bounds the sum of the eight prices even with arbitrary dependence. The routine parts orders integer ratios by the floor after scaling by 2⁶⁴. It checks that all positive denominators are below 2³², so unequal slopes cannot have the same key.

## Charges on the fresh law

Use P of [highpair](highpair.md), allowing the union of its two underlying normalized primary tests. P uses the actual unpriced values of all the other cells and has cost below 2⁻¹⁴³ jointly with admission below 1/40. Changing how the nonprimary cells are bounded does not add another primary test. The common auxiliary exclusion E costs at most

    76·2⁻¹⁵⁰ + 2·8·12·256·η⁶⁴·2⁻¹⁶⁶
      + 2⁻¹⁵⁰ + 48·η⁶⁴·2⁻¹⁶⁶ + 512·2⁻¹⁶⁰ < .005·2⁻¹³⁶.

Here the [fourth positions](fourthpair.md) have eight rows, the late positions use all 48 candidate halves for their one new vector test, and the [high pairs](highpair.md) cost only the last term. Use η of [sorttile](sorttile.md). For O use [bank24](bank24.md), [rawsix](rawsix.md) and the 120 groups of [open8](open8.md). Writing Q=q⁴ their total is at most

    2⁻¹⁴⁵ + 2⁻¹⁴⁶ + 120(65²/Q² + 2·256·8!·η³²·2⁻¹⁷⁸) < .004·2⁻¹³⁶.

On complementary histories each score at most 39/40 implies P. The condition at the top, these two exclusions and 2⁻¹⁴³ together cost less than .992·2⁻¹³⁶. Apply third_of_scores.

## Replay

Run [vectorprice.py](vectorprice.py) with no arguments to check charges, prices and the selected-position deletion test. The optional replay uses the executables of highpair.

    python3 -B vectorprice.py ../Roots.lean /tmp/highpair /tmp/open8 /path/to/runs ...

On 142 saved histories the largest scores maximized over permitted placements are below .959293 for V₁₇₇ and .759683 for W₁₄₅. Using both the larger deletion and the high substitution in a single score exceeds the threshold for 128 of 142 worst placements. These are diagnostics on records used in choosing the tests. They give no guarantee about the probability on fresh histories.
