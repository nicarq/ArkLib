# A physical column price with 174 images and all openings removed

Fix any input and ordinary query in [the unmodified experiment](../Challenge.lean). The following **single sufficient hypothesis** for the third field is still open.

    Pr_fresh[three successes and T₁₇₄ > 39/40] ≤ 0.967·2⁻¹³⁶.

Use [the fresh law](outputlaw.md). At each prefix before the L2 point, take the actual positions selected in [ordinary174](ordinary174.md). Use the 150 primary and 24 secondary images of that note with the same disjointness and deterministic tie rules. T₁₇₄ is defined below. It uses Z₂ and the 126 T₂ images outside those positions. There is no hypothesis about the other 174 image values, the opening, native rank or any lift. Position selection can still depend on earlier observations. Relative to [open8](open8.md) alone this permits 29 further images to be excluded in a single test. Relative to ordinary174 this replaces its common tilt and opening price. No claim of pointwise dominance is needed.

## Group rates fixed by the layout

Use all 21 separate comparisons of [spectralbill](spectralbill.md) and their actual group assignments. The first seven are the tile groups of [grouped](grouped.md). The next six are the high bands on rows 23–28. The final eight are the selected triples on rows 0–5, 10 and 11. The physical tile of product i is z=(30+i) mod 64. Its eight planes go to the eight successive columns of this tile.

Use the first applicable line of this table for **every primary plane**, before observing either its value or the pattern of other images in its tile. The last column is h in units of 10⁻⁸.

| Tile z | t | p | u | a | d | 10⁸ h |
|---|---:|---:|---:|---:|---:|---:|
|4–7|16|27|1600|85|5|77298952|
|0–9|20|19|1136|102|7|48718064|
|10–29|24|8|981|108|9|42816815|
|30–63|48|4|334|112|10|26007703|

For group g take t_g to be the **minimum** of t over its possible positions. Include all ten bands on each of the eight triple rows for this minimum. The resulting sequence is

    20 16 16 24 24 48 48   20 24 24 48 48 48   48 48 48 16 16 24 16 24.

All these rates are deterministic. The fee for the whole sum of column prices is 154 S, where S=Σ_g 1/t_g. After division by 512 it is 0.24939778645834 rounded up. Each special tile 4–7 contains one low band of row 23, an opening and potentially selected images from two response rows. No tile numbered 30 or higher contains an opening.

## Local penalties

Run [tier174.py](tier174.py) after the prerequisite checks of spectralbill, ordinary174, open8 and [drawrange](drawrange.py). Write U and C for the unconditional and packed-pair prices of spectralbill. Use the same 10941 cutoff and the same actual planes. Let L(k) be the integer proposal called pen before normalization in setup, in units 10⁻⁹ for energy bin k. Its design uses x=(50k−4816)/10000 and (p x+u·max(x,0)²)/100 with a logarithmic increase after the mode. The floating point proposal has no role in the validity check beyond specifying integers.

On nonzero planes start with L, raising it on the spectral events E₁ and E₂ of [spectrum1](../l3/spectrum1.md) to at least the respective floors of (34−d)/t and (45−d)/t in the same units. Subtract h/t rounded **up** to the next unit. Call this normalized penalty P. On a zero plane use P=0. Then for a uniform plane on the digit grid,

    E[1_{cutoff} 2^(tP)] ≤ 1.

Indeed before normalization, the sum of grid masses times 2^(tL), truncated at the cutoff, plus 2·2⁻ᵈ and 2·2⁻⁵¹² is at most 2ʰ by the exact counts and directed powers in the checker. The two increments dominate the increases on E₁ and E₂. To see the treatment of zero precisely, the normalized nonzero terms are bounded by 2⁻ʰ times the first three terms, while the zero term is 2⁻⁵¹². The last allowance suffices because h<1. Structural zeros have expectation one.

Since t_g≤t, concavity gives the same moment bound with exponent t_g, including negative P and the cutoff. On each group separately, integrate the product over its independent grid, charging that group's usual density and list-choice factor at most 3.003. Apply Hölder to the original common retained measure with weights 1/(S t_g), retaining just each group's own cutoffs in its integral. This bounds the truncated expectation of 2^(ΣP/S) by 3.003. The mass where ΣP>154 S on these cutoffs is therefore at most 3.003·2⁻¹⁵⁴. Neither the weights nor the penalties were chosen using any realized tile congestion.

## The test

In each column use the recursion D of spectralbill with the normalized L and the two corresponding normalized floors for its tile. For m nonzero primary planes, the good convolution uses m copies of normalized L. The bad convolution uses one copy raised to the first normalized floor and m−1 raised to the second. Indeed when the spectral improvement is unavailable, every nonzero plane satisfies E₁ and all but at most one satisfy E₂. The recursion includes D(m−1,y) to allow any number of zero planes. It begins at U(y). This gives the same pointwise upper bound by D plus the actual penalties as in spectralbill.

For tile z let n be its number of assigned primary images. Start each of its eight residuals with the actual six physical response energies, the 224 binary cap in columns 80–271, and all actual image energies outside the primary and secondary lists. Append one HALF table from [sorttile](sorttile.md) per secondary image in the tile. For an opening use the first applicable rule.

1. A zero source row contributes zero.
2. A row passing the certificate of open8 uses its eight-entry table.
3. Rows 16–28 use the table of [critical](critical.md).
4. Otherwise charge 14336 per opening plane.

The response support test of bank24 is unnecessary here. Apply the eight-column majorization and convex-minorant correction of sorttile.tile with this D and n. The recursion yields a nondecreasing table even though the penalties can be negative. Sum all 64 tile bounds, add 154 S and divide by 512 to obtain T₁₇₄. All list choices are the valid ones of ordinary174. A sufficient alternative is the maximum over the assignments enumerated by drawrange. This diagnostic can read values at the union of all potential residual positions. The assertion about using only 126 values refers to the test at the actual selection, not this maximum.

## Probability accounting

Apply [Stock.third_of_draw](../DrawLaw.lean) as in ordinary174. For P use the selected test with actual secondary and opening values before replacing them by tables. Its mass below the admission floor is less than 2⁻¹⁴³. This even permits the other exact tests in spectralbill, with their common exclusions, since

    59·2⁻¹⁴⁹ + 2·2⁻³¹⁹ + 3.003(1200·2⁻¹⁶⁰ + 2⁻¹⁵¹ + 2⁻¹⁵⁴) + 2⁻¹⁴⁸ < 2⁻¹⁴³.

The existing 2⁻¹⁴⁸ term includes the retry charge. The new test shares the same 150 primary positions and cutoffs. The only new term here is its normalized penalty tail. On the original coins the fresh successes are reached paths with identical masks.

Keep the 2⁻¹³⁶/80 opening exception O of critical. For E use the 19-image, five extra half-image and certified-opening exclusions. The total, in units of 2⁻¹³⁶, is below .003581 by the checker using the exact open8 price. Outside O and E the tile bounds give the required implication from passing T₁₇₄ to passing P. The displayed ordinary hypothesis then suffices.

## Reproduction

The checker compares an actual selection with both extrema and verifies that changing the 174 assigned images and openings leaves the selected score unchanged. The optional diagnostic uses the executable and four saved runs directories of open8.

    c++ -std=c++20 -O3 -ftrapv open8.cpp -o /tmp/open8
    python3 -B tier174.py /tmp/open8 /path/to/runs ...

On those 142 records the maximum of the best placements is .739566 and the maximum of the worst placements is .943641, both rounded up. All records pass even at the worst placement, compared with 14 under ordinary174 with the same certified opening tables. The parameters were chosen with the help of saved runs. This replay supplies no honest-law tail estimate.
