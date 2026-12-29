# Two simultaneous comparisons for 74 deleted T₂ products

**Which hypothesis does this remove?** In [the original spectral base](spectralbase.md) one may omit 74 fixed T₂ values and use the same .370 limit, the same low and middle conditions, and the same overall exceptional allowance. The score uses only the root response, X₂ and the 226 retained T₂ products, all before the L2 masks and point. A deterministic choice between two and seven groups is included in the price. The statement holds for every fixed input and ordinary query, without any condition that a matrix test pass.

Use the original [fresh measure](outputlaw.md) with the shared setup, and all the notation and prices of [the 46-product calculation](coverprice.md). Outside one common mass below .011183·2⁻¹³⁶ on the three successes S,

    1−p₃ ≤ min(B₂₆,B₄₆,B₇₄) + P((D′+M′−19264)₊).

In particular B₇₄ works by itself, including on inputs where the matrix tests fail. The added bound concerns the actual joint law of triples of raw X₂ rows through the setup prefix, plus the high bands and the previously defined actual energy and spectral penalties. It leaves open the fresh tail of the score on the 226 remaining products and earlier data. The probability implication under the remaining mass hypotheses is still [Stock.draw_bound](../DrawLaw.lean). The estimates below are written mathematics with arithmetic checks.

## Positions, readings and tests

Use the original [level definitions](../StockSource.lean) and [fold layout](../StockFold.lean). Delete the following fixed indices, inclusive,

    120–139, 172–225.

At tile z=(30+i) mod 64 there are no deletions for z<10, two for 22≤z<42 and one everywhere else. In the two-group version use all deleted images of tiles 10 through 31 in A, and of tiles 32 through 63 in B. Their sizes are 32 and 42. On bands b=i mod 10 less than four, A has opening row 12 and raw rows 17,18,19. B has opening row 13 and raw rows 20,21,22. For the two-group price use these two tests.

1. Before setup, recover the first 60 rows of X₁ from the root response by the six balanced radix-eight digits at each big slot, in [Stock.decompose](../StockSource.lean) order. On each big sign X¹⁰²⁴=±ι, require full row rank of the two matrices of X₁ rows 12 through 36 and 36 through 59, respectively, where a matrix has 256 columns of big slots. It suffices to use the first 25 and 24 columns respectively. Here ι²=−1 in the prime field.
2. On X₂, require rows 12,13,17,…,22 together to be independent on each small sign X⁶⁴=±ι. It suffices to use their first eight cells.

If either test fails, use the [seven groups](grouped.md) restricted to the same 74 products. This adds exactly 5·150/(16·512) to the two-group formula. The score still omits the same products. One may always use the seven-group price, including when only X₂ and retained T₂ are available.

## A prior bound for three raw rows on four bands

Fix a successful root proposal and the L1 point. The setup is uniform before imposing later success. Write P₀ for its prefix of 256 big slots. It feeds the T₁ products and is exactly the first four T₂ bands. The two opening rows of X₂ under consideration here are fixed because they come from the first 64 fixed rows of X₁. This includes their dependence on the now fixed L1 point. Use any one triple, A or B, on the first test. The statements in this section precede the second test.

Write zᵣ for the 16384 field readings before digit expansion and packing of each raw row, as in [grouped](grouped.md). They are linear in P₀. A uses contiguous halves and whole products from t=12 through 36. B uses t=36 through 60, including only the first half of product 60. Success of the first test makes the full indicated T₁ products through 59 jointly uniform within each triple by the two big field factors. Distinct portions of any one product are disjoint, including the halves on adjacent rows. Thus the joint linear rank d of the three zᵣ is at most 49152 and at least 48128. The latter only discards 1024 coordinates of product 60 in B. No hypothesis on its multiplier is needed. Each zᵣ conditional on the other two is uniform on a translate of dimension at least

    48128−2·16384 = 15360.

On the prefix bands condition on the three readings and the fixed opening row's products. The latter are jointly uniform on separate bands when the row is nonzero, and identically zero otherwise. Test the raw T₂ products on the remaining affine directions. A rank failure gives a nonzero functional on the raw products pulling back to the span of the readings and opening products. Restrict to a single band and sign with nonzero functional component. By the nondegenerate trace pairing there, a combination of the three projected packed rows with coefficients in the degree-64 field belongs to a fixed prime-field subspace of dimension at most d+128. Indeed only one of the opening products uses this band. There are at most 8q^(3·64) choices of band, sign and coefficients.

For a fixed such choice select one row with nonzero coefficient. Fix the other two readings, so its projected packed row must lie in a fixed affine space of dimension at most 49280, by dividing by that coefficient. This count uses the **original** marginal of the three readings, with no fixed opening output. There are at most 49280 scalar pivot positions determining the projection in that space. A sign projection determines the short packed row by the short-letter argument of grouped, and hence determines the original reading.

The following packing count is important when the last half product is unavailable. In each cell and at each offset t=0,…,15, projection pairs the physical entries at t+16j and t+16j+64 for j from 0 through 3.

* At j=0 the pair uses two digits. At j=2 the sum and difference also use only two digits. Each of these scalar pivots has at most 16² possibilities.
* The two pairs j=1 and 3 together use only four digits. When both pivots are present, charge 16⁴ possibilities for the two. When only one is present, charge 33², by the two short physical entries.

Thus at most 16·1024 pivots incur the larger charge. The probability of any prefix rank failure over both triples is bounded by

    16 q¹⁹² (33²)^16384 (16²)^(49280−16384) q^(−15360) < 2⁻⁵⁰⁰⁰⁰.

On the other leaves integrate the uniform raw products, drop the good-leaf indicator and use the uniform opening law as in grouped. In particular the triple comparison does not assert any independence of the two triples.

## Including the high bands

All eight rows used by the second test are determined by the fixed data and P₀. First fix P₀ and drop later passage indicators on nonnegative tests. Where this second test passes, the high products in a group are jointly uniform because the multipliers have full row rank on both signs and the bands b≥4 are independent of P₀. Integrate these high products first. Drop the second test indicator, and then use the preceding prefix comparison on the remaining nonnegative function of the group's prefix products.

This order proves the separate whole-group grid comparisons with density at most η^(42·128)<1.001. In particular it includes columns where the two erased products use one prefix and one high band, even when these use different row types. For the seven-group choice merely drop the matrix failure indicator before applying grouped. Each tile stays in one group in that choice as well. The first test is fixed before setup. No selection indicator is carried into a replacement law.

## Actual prices, fees and charge

Use the [coverprice](coverprice.md) construction with the following changes.

* Retained witnesses are needed only at z<10, namely i=162,…,171. They are contained in the first two previous retained lists. Charge at most three bad planes for each and pay 6·1.10 in ordinary units before division by 512.
* In every deleted tile use the weights 60 or 25 as before, with the single rate t=16 and exactly the good and bad penalties of coverprice.penalty(n,16). Use all n up to the number of deletions in the tile, with a separate unconditional alternative for n=0. Charge 150/16 per group, for two or seven groups according to the tests. No group or spectral membership is inferred from a deleted value.
* In tiles z≥30 use the single-low-cell condition of coverprice on all sixteen low cells of that tile. As before, use 11347 only when they all qualify, and 14336 otherwise. In tiles z<30 always use 14336. Opening certificates and subset high ceilings are unchanged.

The same exponential inequality as in coverprice holds on the actual good submeasure of each group. The cutoffs and the two-plane table V need only the original seven marginal comparisons, whether or not the matrix tests pass. They concern 54·8 columns and at most seven groups. There are nine possible group penalty exclusions. The earlier 160 low cells are among the 544 used here. Thus beyond the .008927·2⁻¹³⁶ allowance for the previous scores a sufficient additional charge is

    2⁻⁵⁰⁰⁰⁰ + 2⁻¹⁸⁰⁰⁰
      + 1.001(432·2⁻¹⁶⁰ + 9·2⁻¹⁵⁰ + 7·2⁻¹⁵¹ + 384·2⁻¹⁵⁴).

This is below .002256·2⁻¹³⁶. The pointwise quadratic response bound of coverprice now gives the claim.

## Reproduction

Use the same U, v1 JSONL and opening flags as [coverprice](coverprice.md). The no-argument arithmetic check uses only the standard Python library and the earlier scripts. For the optional rank replay use a little-endian host with 64-bit GMP limbs and the saved L0_n0_z.i32 files beside the L2 inputs.

    PYTHONPATH="$U" python3 -B tripleprice.py
    c++ -std=c++20 -O3 -Wall -Wextra -Werror -ftrapv rowspace.cpp -o rowspace
    c++ -std=c++20 -O3 -Wall -Wextra -Werror -ftrapv rootspace.cpp $(pkg-config --cflags --libs gmp) -o rootspace
    PYTHONPATH="$U" python3 -B tripleprice.py sets.jsonl flags.txt ./rowspace ./rootspace

Both rank checks use exact elimination by scaling by nonzero pivots. For rootspace the two sign projections have length 1024. Coefficients multiply in integer slots of width 80 bits, since 1024(q−1)²<2⁷⁴. Fold the product by X¹⁰²⁴=±983270775 before reducing. The raw six-digit input is reconstructed from the admitted integer range in [Stock.admits](../StockSampler.lean). The cache compares the actual digit arrays used in the two minors. It never uses file labels to assert equality.

Both matrix tests passed on 128 of the 142 saved records. The other 14 used the seven-group fallback. The maximum B₇₄ was 5889961517/16000000000 = .3681225948125. Replacing all 74 omitted products and all response and opening values in the first replayed energy array checks independence of these inputs to the calculation. The records helped choose the parameters. They supply no probability estimate for the remaining score tail or for passing either matrix test.
