# Fifth-stage exhaustion using 126 of the 300 images

**Which hypothesis does this eliminate?** Full F₂ is no longer needed for [the fifth-stage bound](lastcells.md). It suffices to have the 126-product comparison already used for L4. In particular on the hypothesis that the native map T is onto from [640,2560), [plainhigh](../universal/plainhigh.md) supplies this comparison at cost below 2⁻¹⁷⁵. No test of F₂, B₂, V₂, the L3 admission probability or the remaining 174 products is then required for the fifth field. It still needs F₃, B₃, V₃ and d₄=0. The native hypothesis can fail and is not a consequence of being a valid request.

Use the [same experiment](../Challenge.lean), with input and query fixed before setup. The precise intermediate condition R is that on an affine leaf fixing the data through X₂ and its selected response and opening, the following T₂ products are jointly onto on directions preserving the other T₂ readings.

    Y(r,b),   b∈[4,10),   r∈{0,…,11,14,15,23,…,29}.

This test is made at the linear map before the indicated products are read. In particular one may have deterministic or repeated products among the others. For G the intersection of R and the four later tests when reached,

    E[1{G, p₄≥1/200, reach X₅} (1−p₅)⁴⁰⁹⁶] < .68 · 2⁻¹³³.

One can use the same calculation on any retained submeasure with the [outerbands](../universal/outerbands.md) domination in place of R. To use plainhigh, add its single common exceptional mass outside this estimate. In particular .68·2⁻¹³³ + 2⁻¹⁷⁵ < 2⁻¹³³. The estimates below apply to every request under the indicated tests. There is no averaging over requests.

## Grid positions

Apply the later fiber bounds of [penultimate](../terminal/penultimate.md) and [lastcells](lastcells.md) first with their original observation order. Only the earlier positive exception estimates use the new grid. Leave all bits of the X₃ suffix unrestricted in those estimates. Keep the actual selected subprobability in the signed moment calculations, with the indicator R in place of F₂.

On the comparison grid, cell i in [3312,5712) has an independent digit array if y=⌊(i−3312)/8⌋ satisfies the row and band test above at (⌊y/10⌋, y mod 10). Keep mask row 11 fixed so its entire bit contribution is common to all draws. Use only mask rows 6 through 10 as donors. A donor at (r,j) is an available cell in position 512s+128r+j for one of those five s. The partial grid costs ≤4096η^(126·128)<4100 on the positive exceptions including selection. For every r among 0…3, at least 112 vertices j have at least one donor, including every j in [16,80). At least 64 have two or more. On fixing any one of the seven bits, at least 48 of the 64 surviving vertices have a donor. [narrowgrid.py](narrowgrid.py) checks these counts.

All arguments with several draws vary only the five indicated masks, before passage. A forbidden probability δ per new draw gives the same lower bound (E a−δ)₊ᵈ as in lastcells. In particular we can enforce any of the following.

* With two draws, all five mask differences are invertible, costing δ≤5/L for L=2¹²⁹. If only one nonzero difference on every pair is needed, use δ≤10/L². Each factor projection of the alphabet is injective.
* With three draws, the two differences from draw one on **every** pair of masks have full two by two rank on both ring factors. Use δ≤20/L, by projection onto a pivot coordinate on each factor.
* With four draws, fix a nonzero K form on one response row. On every pair of donors require the three differences of the projected responses from draw one to have joint prime rank twelve as maps from those two raw cells. The direct sum argument of [masklist](../terminal/masklist.md#direct-sums-from-random-masks) gives δ≤10((Q−1)/(p−1))9⁸/L². At the last step the previously required difference rows have dimension eight. The translate by the first mask tuple does not change the count for any fixed prime functional on K.

The upper bounds use only recombinations at u₀=32/33, where the linear response is necessary. For fixed masks, condition on cells other than the required donors. Although the original suffix can now vary with them, its contribution cancels in each difference. Columns of differences use disjoint independent cells. Any term from other fixed cells is a translation.

## Energy and individual characters

For [masklist](../terminal/masklist.md) at h=4, choose a row r on which the fixed character has nonzero K form. Constancy in two draws implies constancy of the projected differences at the 64 vertices having at least two donors in that row. Use the weaker two-draw exclusion. Each sample after the first hits its required value with probability at most 16⁻⁴. With the square root and all costs this gives less than 2⁻²³⁸.

For a [split](../terminal/projective.md) across any one of the 63 bipartitions of the seven high bits, put the smaller side on the rows of a table. Choose a rectangle entirely on vertices with at least two donors for the indicated response row, allowing the transpose. The checker groups identical row supports and searches intersections. For a rectangle of a rows and b columns, a split makes its columns lie in an affine space of dimension at most one. If four draws all have this split, the three stacked differences have affine rank at most four in K^(3a), as a linear image of the four separate lines. The fourth-draw rule gives full prime rank on each sampled column. After the first sample at least b−5 of the remaining samples must fail to increase rank while the current rank is at most four. Their total price is bounded by

    binom(b−1,4) 16^(−4(3a−4)(b−5)).

Take fourth roots for each split before summing, including the forbidden probability and the external price. The result is below 2⁻⁶⁸ for each character. One fixed nonzero row suffices. No sum over choices of characters or rows is used.

The 64 samples j in [16,80) in the three clean rows 0,2,3 still use no binary input. Each row at each such sample has a donor. Thus the clean eleven-doublet tests and the clean outside-form tests of penultimate hold by the same pivots. For any fixed outside form involving row 1, take two draws. If in each the outside form is in the affine span of the selected k≤11 clean pairs, then the difference belongs to the span of both sets of functions and the constant. On the 64 samples those design functions are fixed after holding the clean rows. The difference has a fresh row-1 donor with invertible mask difference at every sample. There are at least 64−(4k+1)≥19 independent predictions. Thus the price after the square root is below 2⁻¹¹⁰.

Combining these with the nonsplit estimate of projective gives the very same 2⁻¹⁹⁰ error besides the constant low slice. The exceptional u argument of penultimate uses the same clean samples, including the single-donor two-site argument on the last 50. Its arithmetic therefore goes through without any change. This proves the exp(−96) energy contribution on R.

## Single-cell comparison

For the twelve-cell range calculation use the same constancy and split bounds. In row 1 use three draws and the 64 samples with two or more donors. For m pairs, require rank at least ⌈5m/4⌉ at u₀. If all three draws fail, the affine rank of their two stacked differences is at most 3(⌈5m/4⌉−1). In dimension 4m put

    h=4m−3(⌈5m/4⌉−1),     t=63−4m+h.

At least t stalls are needed at codimension at least h. The grid probability is at most binom(63,t)16^(−4ht). The cube root, forbidden price, union over all subsets and the external price total less than 2⁻⁹⁰. Use this failure bound only at cost 1/Q. This proves the same error 2⁻¹⁹⁰ for the regular part. Change the hit factors in lastcells from aₗ^(3/2) to aₗ^(5/4) by the new prefix ranks. At removed u the size-20 minor loses rank down to eleven or less at most twice by multiplicity, so pay five whole ceilings in place of four. On each of the fourteen single high Boolean faces, use two draws with at least 48 samples. The extra failure bound becomes 2⁻¹⁰⁸ including minor roots.

To obtain the required range cost at this weaker rank add the following single low-digit envelope to [cells](../terminal/cells.md). Write g(y)=(D₀(y)−144)₊ for the periodic square D₀, t=2/5. For centered y use

    f(y)=g(y)+max(0,(|y|/p−(1/2−t))/t) g(y−sign(y)p).

Thus D₀(y)≤144+f(y). This is again periodization with window one up to 1/2, falling to zero over width t. Its multiplier is (1+t)sinc((1+t)x)sinc(tx). [raised.py](raised.py) bounds the absolute Fourier sum after centering at 327 by 1024. It uses the interval cosines of [l5.py](../terminal/l5.py) for the period coefficients and the alias tail of [angles4.py](../terminal/angles4.py) after 180 shifts on either side. Discard the zero mode with zero shift and bound the actual centered mean separately. The exact integer histogram of ⌊16f⌋ is computed on each progression y=j+64l, y≥0. The second term is monotone there. For every positive bin increment the first index attaining it is a rational ceiling clamped to the length. Double the counts for the two signs and subtract the extra copy of zero. This gives a second moment about 327 below 58,300. Use polynomial squares through degree 48 with these same bin bounds. All threshold changes, including the subtraction of 224·144, occur before the positivity test.

Reproduce with the earlier checks of lastcells and penultimate, and the `mask_differences` section of [replay.py](../replay.py). The second fifth-stage sum uses these reduced ranks and this extra envelope. It includes all eight contributions of lastcells and is below .465 in units of 2⁻¹³³.
