# Joint comparison of 300 images under the weak root test

Fix the original request, the ordinary point and a returned root mask meeting [the weak lift](suffix.md). That test asks that T₀ be onto and that all possible joint changes to T₀ and the upper product with Z₀ can be made through setup slots [1408,2560). The statement allows every pattern of the first 65 T₁ rows, arbitrary root opening and the original table of L1 points. Its proof is for [the honest experiment](../Challenge.lean). The root test itself can fail on valid inputs.

Use [the seven groups of tiles](group29.md), a rearrangement of the layout in [grouped.md](grouped.md). A tile consists of eight consecutive columns. All thirty rows and all ten bands are included. For each k, take exactly the T₂ products Y(r,b) for which tile (30+10r+b) mod 64 lies in group k. Use the structural zeros in grouped.md at rows 12,13,16,…,22. For a zero row the products are identically zero and one may pad with independent fictitious products in an increasing energy bound.

On arrival at L3 one may discard a common submeasure of mass **below 2⁻¹⁷³**. On the retained mass, in each group separately, a nonnegative test of the indicated products is dominated by its expectation on independent uniform field words, excluding structural zeros. The event is restricted to reached paths and not renormalized. Thus one can extend to the independent radix-16 grids at cost below 1.001 after paying the exception for bounded scores. The groups may be dependent. This comparison does not retain the actual response, its opening, or other observations. It is designed for [the separated image average](separate.md).

[The integer checks](together.py) use [response.py](response.py), [grouped.py](grouped.py) and the entropy certificate of [fullrank.py](../rank/fullrank.py). No probability estimate on the complement of the root test is included. The order of conditioning is part of this argument.

## Layout and comparison order

Use [the root comparison](response.md#setup-directions) through big slot 639 and its rank-failure price. In calculating ranks on the true affine leaf one may change those slots subject to D₀, lifting corrections through [640,1408) for B₀ and on the far tail for T₀ and the high product. Observe D₀, B₀, the true quotient and the compression products in the order of [StockFold](../StockFold.lean). Preserve both full first compression products and just the upper readings in the second. This uses 2·255+2·63=636 scalar equations after the bits have been determined. The direction maps are fixed by the earlier observations. To bound the probability of a later rank failure use the independent B₀ comparison before dropping its success indicator. The data determining the compression equations, along with the prefix and D₀, are then independent of T₀. The first root quotient may depend on T₀ and is handled separately.

Fix the L1 point, proposal tables and the actual selected L1 mask for the affine observations. X₁ and the L1 response are fixed from the root observations. In rank-failure probabilities below use all 4096 prospective L1 proposals if the tested condition uses that mask. If the condition does not use the mask, no such multiplier is needed. The estimate for the row-15 test integrates the independent L1 point after removing irrelevant indicators. L2 admission is not needed to calculate any of the listed images. Discard the L2 search indicator for these upper bounds.

At a fixed group k and band b use the row set H of bands(k,b) in the checker, excluding 29. There is exactly one raw row from 16 through 22, called the early raw row. There is at most one late raw row from 23 through 28, at most one of rows 12,13 and at most one of rows 14,15. No two of the response rows 0 through 11 in H are consecutive. Bands 0 through 3 use the same early raw row 16+k.

Integrate the products in the following order. At each removal use only directions preserving all the remaining readings needed at that step. Given earlier observations, a linear rank test gives uniformity on the successful affine leaves. Once a product has been removed, its success indicator can be discarded in the upper bound. No earlier comparison conditions the law on passing a later rank test.

1. Freeze the prefix P of 256 big slots, hence all of X₂. In bands 4 through 9 remove row 29, then the response rows, then the late raw rows, row 15 and the early raw rows. Keep the high-band openings 12 through 14, which only use T₀ and the setup in their own bands. The other four bands remain fixed throughout this step.
2. Forget the prefix exposure. In groups 0 and 1 apply [the row-29 comparison](group29.md) to remove its two low products, preserving all other low products. Any high-band openings retained from step 1 are unchanged by every direction used there. They are determined by T₀ and the setup in slots [256,640), which can be held fixed. These additional observations do not enter the pricing of rank failure or the averaged variation of the final two products. At fixed root observations and proposal tables, the selected L1 mask is fixed throughout the actual replacements. The two rank failures can be priced under one fresh L1 proposal with the selection factor from [row29.md](row29.md). For the residual variation, discard the selection indicator when averaging the bound on the marginal setup. In bands 0 through 3 keep the early raw readings of T₁ in F below. To integrate the late raw products, first prove a comparison for their T₁ multipliers even in the presence of the remaining low products. Then remove the late raw T₂ products. Their T₁ readings need not be retained for the other integrations.
3. Remove the low response products, then the low row-15 products, at fixed F and earlier readings. Forget the compression, D₀, B₀ and other extra observations. Remove the low early raw products and all retained openings by the marginal comparison at fixed T₀.

The high openings in step 2 depend on the high setup only through their own band and have fixed multipliers under the allowed changes. The high-band processing in step 1 is essential. Fixing all the T₁ readings needed by the high bands in step 3 could use too many equations.

## Counting at a band

A big setup position holds sixteen degree-128 cells. A dual of one T₂ product with s nonzero small CRT components, s=1,2, induces a map of rank 1024s on one big position. If n such positions are available subject to p degree-2048 ring equations, this rank is at least (n−p)1024s by the two-sign projection argument of [suffix.md](suffix.md#two-linear-algebra-estimates). Further scalar constraints cost at most their number. The same conclusion applies when preserving some other products in the same band, charging at most 128 scalar equations for each. Equations in other bands do not enter changes supported on this band. All root corrections are exterior to the ten bands.

For a fixed nonzero dual, vanishing on the remaining directions imposes that many independent equations on the multipliers there. On n big slots of low digits, the allowable arrays therefore cost at most

    2^((8/s)d) choices,    d = 1024s p + number of further scalar equations.

For s=2 this uses scalar pivots in the logical digits before invertible packing. For s=1 use the paired coordinates xᵢ±ιxᵢ₊₆₄ of the logical low plane. By [the pairing calculation](../rank/fullrank.md#paying-for-preceding-equations) these determine the projected packed cells by an invertible linear map. Each projected scalar has at most 256 values and determines its two short digits. There are at most 2q^(64s) dual choices. For a rank failure involving several response outputs take a band with a nonzero response dual, choosing row 6 if it has a nonzero dual on that band. Otherwise ignore row 6 entirely. Charge all other contributing rows in that band as scalar equations, without a separate union over their duals.

## High-band calculations

For a rank failure in a high band, vary only that band, with 511 scalar conditions for D₀. The compression readings and all other observations used in X₂ are already preserved. At row 29 test the first 192 cells only. Their logical digits are the last half of T₁[108] and all of T₁[109]. The [simultaneous 45-product comparison](complete.md) gives independent grid letters in these positions for pricing the rank failure. No other product in its band and group uses either raw reading. In particular the checker excludes row 28 and the other late product indices are below 108 there. The determination of the remaining row-29 cells is immaterial on these directions. With at most five other products and 511 preceding constraints, four bits per scalar pivot after packing more than pay for q¹²⁸ duals.

For each response row r use W as in response.md, at least seven complete low planes, excluding all positions hit by the first root quotient in any of the response rows. Vary these slots of a **single** X₁ row t∈[66,109). Avoid the raw products needed by the late row. If opening row 14 is present choose t≥96. Row 15 reads only fixed-input raw products in this range of W. Such a t exists in every high-band case. All nonvaried raw digits can be held fixed in the counting estimate, including other planes of the affected words, with the marginal cost below. No other response on this band reads the varying columns, because any overlap could only be with a neighboring row. The use of the independent B₀ and fixed compression data here is as specified above.

If W has n positions, their 2048n digits have largest atom at most 2^(−2·2048n+512n) in this counting argument. Indeed each lower letter has eight choices and a top letter four conditional on the lowers. For any nonvaried top on a touched word, summing over its at most five possible values costs at most 5/4. At most two groups of 256 words are touched per big position. Given the other inputs, the targeted low planes determine the varied entries by reducing the response modulo eight and inverting the odd support mask. This remains true when a varied letter is a top digit because its possible values lie in [−2,2]. Apply the preceding array count with p=0 and d=511+128(|H|−1).

For a high late raw product, take its cells from T₁[65:109] only. There are 448 at row 23 and 1024 in every other such row. No other remaining multiplier in its band involves these readings. Use complete.md again, with four bits per scalar rank. For a high row-15 product use the first 416 cells and the opening comparison below. Finally, for the high early raw row the argument of grouped.md works with the span of D₀ and the remaining opening products. These maps are fixed at fixed T₀. For a nonstructural early row the bound per band and sign is at most q⁶⁴(33²)^(511+2·128)q⁻¹⁰²⁴ on the original prefix marginal. At this point only high-band openings remain in those bands.

## Low late raw products

Let F comprise the whole T₁ products before index 65 needed by the low group, including the fixed-input part of row 15 or row 23 if present. The checker finds |F|=9 or 14. Y is the set of whole T₁ products at indices 65 through 108 needed by the low late raw rows. It contains at most eighteen indices. After observing F, keep all low T₂ products from rows 0 through 22 required by the group. Their number is I. The source multipliers are fixed by F and the earlier observations. Let K be the resulting direction kernel, so prior to the exterior corrections the costs on slots [0,256) are |F| ring equations and at most

    d = 511 + 636 + 128I

scalar equations. Prove that all readings in Y can be freely changed on K.

For the j-th reading t of Y in increasing order, starting with j=0, vary the setup on the positions counted in ycheck(). Exclude positions outside [2,254) and the union of source columns touched by the low responses in the group. For t=65 use only positions at least 130. This leaves n big positions with entirely raw multipliers. The new dual with s active big signs imposes rank at least

    (n−|F|−j)1024s−d

on the fresh digit positions. There are at most 2q^(1024s) such duals. To count on the earlier grid vary just the T₀ digits of the selected slots of t. The end exclusions keep the touched word groups inside its row. All other raw digits are fixed in the counting bound. One scalar pivot pays at least two bits. In fact for a touched word with l≥1 lower pivots and a nonpivot top, its cost is at most (5/4)8^(−l)≤4^(−l). A top pivot costs 1/4 and any lower pivots on the same word cost 1/8 each. This argument counts assignments before conditioning on nonpivot digits.

The earlier Y rows, all fixed T₁ multipliers, and the raw entries of all low response coefficients are unchanged by these variations. For a possible occurrence of response row 6 or opening row 15 also list the entire actual first quotient at cost at most 65536 bits, so its entries are fixed for the counting argument. If row 14 or 15 occurs, list the one affected opening of t at cost at most 16384 bits. These two rows do not occur together among the low products. This fixes every remaining map defining K. In particular the tested output values of linear maps need not stay fixed during the count of bad multipliers. The minimum surplus in ycheck() is 96010 bits before the common factors.

Consequently all Y readings are uniform on good K leaves. Now test the joint rank of the low late products with these Y readings preserved. Their multipliers are fixed from Y and F. In the test of failure at a fixed K use the independent grid of Y, with density less than two. The kernel preserving Y is independent of their values.

* If the failed tuple includes a nonzero dual on a row 24 through 28, choose its band and vary that band alone before the exterior corrections. It contains no other late product from this group. On all 64 big positions after at most |F|+|Y|≤32 ring constraints and d scalar equations, the transpose has rank at least (64−32)1024−d. Every letter of this row is fresh on the Y grid.
* Otherwise the tuple uses only row 23. It occurs only for k=4. The final 448 cells (28 big slots) use indices 65 through 68. Restrict the chosen band to those slots. There are no other late raw rows in this low group. Preserve those four Y readings and the |F| earlier fixed readings. This gives rank at least (28−|F|−4)1024−d.

Four bits per scalar pivot pay the q¹²⁸ dual count with over 20000 bits remaining. This proves the required joint projection after all Y readings, rather than only separate single-band projections.

## Low response products

After removing the late products, drop Y. The remaining direction restrictions on one low band are the |F| ring equations, D₀, the compression equations and at most 128(|H|−1) scalar equations for the other products on that band. Use all u in [0,64) for which 3 divides 64r+u. When row 15 is present omit 26,27 to avoid the opening of X₁ row 109. These are complete low planes of n response cells with source indices c=(64r+u)/3. A final response cell may have its other planes in the next row, which is never present in this group and band. A changed contribution to the first quotient can affect response coefficients only in row 6. When its dual is nonzero choose it as the target and list the whole quotient at cost 65536 bits. Otherwise no such list is needed. The same restriction on indices prevents changes to the row-15 coefficients tested on these positions.

Vary the selected big slots c of X₁ in rows 96 through 102. If row 15 is present use 66 through 72 instead, which is allowed since row 14 is then absent on this band. All these rows consist entirely of T₀ digits. The early raw products use only fixed inputs. The projection test uses the **multipliers** of F, not the values of F in any independent grid assumption.

For precision, the [7200-bit argument](../rank/fullrank.md#entropy-for-the-low-response-planes) extends here to c=0 or c=255. It applies to each of the seven selected rows with no requirement that the eight planes stay in a single eleven-plane group. Hold the other digits fixed in the count. On a word with varied top, allow all five top digits independently at density 5/4. When only lower digits vary, the cost of a fixed top is common to the varying letters unless all higher fixed lows above the last varying one are zero. A group with no varied top and just a trailing part of one crossing slot ends at plane at most six. The averaged cost is then at most 1+1/2048 by independence of the three or more higher lows. If several varied slots meet a group, charge it only at the last varied slot. Thus per chosen big slot and 256-word offset the density is at most (5/4)(1+1/2048), including boundary slots. Only the chosen slots supply the varying letters and the count fixes all neighboring letters, including ones over a row boundary. On this comparison use the seven odd-weight invertible masks modulo 16, Fourier inversion and Hölder as in fullrank.md. The checker calls entropy() there. The probability of any list of M allowed low planes determined by the remaining digits is at most M·2^(−7200n), before the common field-grid density. This estimate counts the passed proposals by their necessary residues without conditioning on passage.

For sign count s the preceding array bound uses

    d = 1024s |F| + 511 + 636 + 128(|H|−1).

After the dual count and the possible quotient cost the smallest surplus in zcheck() is 4840 bits. The use of 636 linear compression equations here leaves enough directions in band zero. Holding the entire compression prefix fixed in this step would require a different argument.

## Row 15, early products and costs

Use the [row-15 opening comparison](row15.md) at the independent L1 point. On a band where row 15 occurs the first 416 cells, or 26 big slots, use the thirteen openings of rows 96 through 108. No row-14 multiplier is present in the same band. The other remaining multipliers are fixed by the point, prefix and fixed-input products. For low bands F gives at most 14 ring equations and the rank is at least

    (26−14)1024−511−636−3·128.

On high bands there are no F equations on these directions. The pricing comparisons hold before discarding irrelevant tests on the openings. As in row15.md, apply the interior opening comparison at fixed data independent of T₀ in the B₀ replacement. Use four bits per pivot and the separate opening-comparison exception. The rank test can be performed on the chosen band alone even when there is another row-15 product in the group.

Finally retain only T₀ before pricing the remaining raw and opening products. Under the weak lift the first 640 slots are uniform independently of T₀. The projection for opening row 14 was proved in [response.md](response.md#the-opening-projection-on-row-14). The opening readings on the chosen nonzero rows thus have the required joint law. Use grouped.md for the low early raw products, this time with up to two openings in one band. For its rank d≥1024 the per-band and sign price is bounded by

    q⁶⁴ (33²)^(d+256) q^(−d).

These conclusions also allow the earlier fixed products to be redundant or zero. No independence is asserted between high-band openings and the low bands after additionally conditioning on D₀.

The total estimate in base() includes 2⁻¹⁰⁹⁷⁰ for the root comparison, 2⁻⁷⁷⁰⁰ for opening 14, 2⁻¹⁵⁵⁰⁰ for the early raw tests, 2⁻¹⁸² for the common late T₁ comparison, and 20·2⁻¹⁷⁸ for the row-15 opening tests. There are ten row-15 products, and the factor two covers the T₀ grid. The latter tests use only the independent point and earlier data and are not unioned over proposals. All other geometric counts with surplus at least 1000 bits are covered by 2³³·2⁻¹⁰⁰⁰. Indeed there are at most 300 targets, at most 7·18 auxiliary Y readings, at most three choices of active signs, 4096 prospective masks and density at most four per test. Add the two row-29 errors, together at most 2⁻¹⁷⁵ before the L1 selection factor. The total including that factor is less than 2⁻¹⁷³.

## One common submeasure

First remove all the actual geometric failures used above except those already paid by the bounded-test estimates for the low row-29 comparisons. Call the resulting submeasure μ. For group k, let mₖ be its marginal under μ and let νₖ be the reference product measure, including deterministic zeros. Applying the integrations in the stated order to any test with values in [0,1] gives

    ∫ f dmₖ ≤ ∫ f dνₖ + εₖ.

Here εₖ is zero outside groups 0 and 1. The sum of the other two errors is bounded above. In particular the total positive excess Σᵧ(mₖ(y)−νₖ(y))₊ is at most εₖ. On each history with group outputs yₖ retain the fraction

    min(1, minₖ νₖ(yₖ)/mₖ(yₖ)),

ignoring zero denominators. This costs at most Σₖ εₖ by summing the seven excesses. Every retained marginal is dominated pointwise by its reference measure, which permits unbounded nonnegative prices. No additional random draw is made in Akita.
