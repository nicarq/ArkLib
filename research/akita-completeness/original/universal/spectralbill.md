# An L3 test with 150 images at every input

Fix any request, ordinary query and returned root proposal in the [original experiment](../Challenge.lean). The joint mass of reaching L3, passing the test below and having p₃<1/40 is below **2⁻¹⁴³**, including the retry cost on histories with p₃≥1/40. The complement remains unpriced. All quantities in this note are for the proof. They make no changes to the prover or verifier.

## Columns and residuals

Use 21 lists. The seven lists of [grouped](grouped.md) cover 90 images, the six separate rows of [innovate](innovate.md) supply 36 images, and the eight separate triples of [endtriple](endtriple.md) supply 24 images. The six late rows use bands 4 through 9. The response rows use the selected bands of endtriple. Keep the common good measure, including the earlier full charge 59·2⁻¹⁴⁹ even though the six old lists are replaced, and add 2⁻³¹⁹ for their replacements.

At each column b of [the actual layout](../columns.md), n_b is the number of covered products, counting structural zeros. Read r_b as the sum of all physical squared norms except those n_b planes. Include all six physical response cells, the opening and the uncovered images. Binary cells can use their deterministic bound of 224. Image (r,j) maps to tile (30+10r+j) mod 64, so even allowing every band of every selected response row gives 1≤n_b≤4. Here are sufficient ceilings on r_b.

| Covered planes | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Residual ceiling | 48,800 | 43,950 | 39,150 | 34,300 |

The stronger test permitting excesses uses D defined below. For G=21, N=150, t=26, h=1.07387904 and u=150 require

    ((Gu+8Nh)/t + Σ_b D(n_b,ceil(r_b/50)))/512 ≤ 39/40.

Run [spectrum1.py](../l3/spectrum1.py), [pairprice.py](../l3/pairprice.py) and [spectralbill.py](spectralbill.py) with assertions enabled, in addition to the comparison checks linked above. The table and test refer to the same parameters.

## A price that depends on each plane separately

Retain the cutoff 10,941 in each covered plane as in [fullbill](fullbill.md). Let k be its actual energy rounded up in units of 50. Use the vector L(k) named pen in spectralbill.setup, divided by 10⁹, with arguments (26,11,5,12,4,4). The logarithms in the choice of this vector only propose integer entries. Let d=4 be the fifth argument. Start with P=L(k). On E₁ of [spectrum1](../l3/spectrum1.md) raise P to at least floor(10⁹(34−d)/t)/10⁹. On E₂ raise it to at least floor(10⁹·39/t)/10⁹. Use the maximum of applicable terms. Set P=0 on zero planes.

On the uniform grid the truncated expectation of 2^(tP) is bounded by

    Σ_k Pr[k and cutoff] 2^(tL(k)) + 2⁻ᵈ + 2⁻⁶ + 2⁻⁵¹² ≤ 2ʰ.

Indeed one may bound the maximum by the sum on this exponential scale. A packed plane is zero precisely when all 128 grid letters are zero. Structural zeros have deterministic factor one. The checker uses exact counts from propagate and an upward logarithm check.

Apply Hölder over the G lists with equal weights, retaining only that list's cutoffs. Each list can separately use the independent digit grid. The 150 products supply 1200 planes, with eight planes of each product independent on its grid. The individual comparisons of [bothends](bothends.md) allow two factors of two and six of three, whose geometric mean including the other lists is below 1.5. The grid and L1 density is below 1.001. By Markov, the price for ΣP>(Gu+8Nh)/t is at most 1.5015·2⁻ᵘ. The cutoffs cost at most 3.003·1200·2⁻¹⁶⁰. No spectral events have been discarded outside these averages.

## From the sum to admission

Let C be [the packed-pair table](../l3/pairprice.md) and U the unconditional table of [review](../l3/review.md), with arguments in units of 50 and values capped at 512. For m≥1 let S_m(i) be the minimum sum of m entries L at total index i. Let B_m(i) be the same minimum using L raised to the first threshold on one entry and the second threshold on the other m−1. The minima use all ordered assignments. Define

    D(0,y) = U(y),
    D(m,y) = max(D(m−1,y), max_i (C(y+i)−S_m(i)), max_i (U(y+i)−B_m(i))).

Take m to be the number of nonzero covered planes in the column. If the first or second sufficient test of spectrum1 passes on these m planes use C. Otherwise every nonzero plane meets E₁ and all but at most one meet E₂, so their penalties sum to at least B_m(i) at their actual total bin count. Use U on that column. The recursion also covers m=0. Thus D(n_b,y) plus the column's penalties suffices in every case, even with dependence between the planes, their classifications and y. Summing proves the admission assertion. The proof pays at most (39/40)⁴⁰⁹⁶ for the remaining exhaustion, so the checked total is below 2⁻¹⁴³.

## Periods one, two and four

Use [the 296-image comparison](fullbill.md) and its unchanged n_b and r_b for a repeated nonzero block or a period two or four of full row rank on each big sign. This comparison uses G=26, N=296, and no list-choice factors. Use the same formula with arguments (15,4,7,11,7,5), u=144 and h=.30043464. The common exclusions, cutoff price, Markov price and retry cost sum to less than 2⁻¹⁴³. In particular for o_b≤5800 everywhere a sufficient uniform ceiling on z_b, the actual six response energies summed in a physical column, increases from 20,214 to **21,426**. The test with this new ceiling does not use the values of any images. Its complement still needs an estimate.

## Two fixed tests that need no band selection

There is also a test using just the original 90 images and another adding the six high bands of each row 23 through 28 to those 90. Both are valid for **all** requests, and the chosen positions do not depend on any values. Use u=153 in both cases.

| Images N | Lists G | Arguments to setup | h | Sufficient residual ceilings for n=1,2,3 |
|---:|---:|---|---:|---|
| 90 | 7 | (28,14,5,10,5,2) | 1.75585134 | 49,950 · 45,250 · absent |
| 126 | 13 | (27,13,5,10,6,3) | 1.45461353 | 49,450 · 44,650 · 39,800 |

These **126** positions differ from the simultaneous ones in [outerbands](outerbands.md). Here they are separate lists with no retained-response hypothesis. The two tests together cost below 2⁻¹⁴⁸, including the entire L3 retry charge. Use 2·2⁻³¹⁹ for the previous exclusions and 1.001(1728·2⁻¹⁶⁰+2·2⁻¹⁵³) for all cutoffs and penalty tails since there are no alternative lists. Thus one can also take the union with the 150-image test and stay below 2⁻¹⁴³. This pays the other retry term only once.

[replayspectral.py](replayspectral.py) evaluates both scores from the packed physical inputs saved for the [layout diagnostic](scorewide.md). Give each runs directory as an argument. Both tests passed on all 70 records in each directory. The largest scores were below .374 and .483 respectively, against .975. The runs can repeat inputs and do not provide a tail bound.
