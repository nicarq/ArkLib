# L3 admission from fixed row tests and a pre-mask norm bound

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Fix **any** request before setup. Use the [original experiment](../Challenge.lean). On the joint event below, the probability of reaching L3 with one-trial admission p₃ below 1/40, plus the exhaustion charge on the rest of this event, is **less than 2⁻¹⁴¹**.

* Apply [the two root tests and two fixed row tests](retain.md#fixed-tests) to the returned root mask and original points. In particular, on the fixed 65-slot set B the nonzero early multipliers have full row rank at each sign. Rows 0 through 59 of these multipliers are nonzero. No separate test of the actual T₂ setup projection is needed.
* Use X₂ **before** the L2 masks. Replace each logical digit of rows 16,…,21 and 24,…,28 by its radix-16 mean −1/2 before packing. At each pair j,j+512 form the real Gram matrix G=AAᵀ of [shape.md](../l3/shape.md), with these mean rows and the other rows unchanged. Here A maps the full vector of masks to the two response cells with the usual coordinate weights √w. Require tr G≤T, ‖G‖≤L and tr(G²)≤RL for any entry in the following table, in millions. One may choose separately at each pair.

| T | L if R=T | L if R=T/4 |
|---:|---:|---:|
| 30 | 6.25 | 6.63 |
| 40 | 6.05 | 6.53 |
| 50 | 5.86 | 6.44 |
| 60 | 5.68 | 6.34 |
| 70 | 5.51 | 6.24 |
| 80 | 5.35 | 6.14 |
| 90 | 5.20 | 6.04 |
| 100 | 5.05 | 5.94 |
| 110 | 4.91 | 5.84 |
| 123 | 4.73 | 5.72 |

The last row with R=T needs just ‖G‖≤4,730,000. Indeed tr G≤224(38·14336+22·56)<123 million and tr(G²)≤‖G‖ tr G. There is no special query, requirement on the realized openings at L2, or mask or norm test on the L2 draws. The earlier tests remain substantive. This calculation does not price their failure. In particular a request with zero early rows does not automatically qualify by virtue of its smaller energy.

Use [dense.py](dense.py) alongside the earlier certificates. This is a written result. All substitutions in the argument concern upper bounds on the actual measure with arrival indicators retained until their consequences have been used.

## Keeping the response when integrating the images

The rank failure in [retain.md](retain.md) costs below 2⁻¹⁵⁷. Keep the reached X₂, L2 mask, response and point. Apply [the spectral estimate](../l3/spectrum.md) to every column with at least four nonzero sources. A structural zero in rows 12 or 13 is known before the projections. Each column has at most one such missing cell. Outside j=176,…,239 at least four remain. For a column with three cells use [the unconditional price](../l3/review.md) denoted D. The remaining columns can use the spectral price C, after paying its exception. The binary contribution costs at most 224 on [80,272).

For the four-cell columns with one missing cell, first discard the actual three-cell energy above its 2⁻¹⁶⁰ grid cutoff 25095. All six response cells, one opening and any binary suffix then give a total bound of 125671. At any such energy E, the two increasing tables, with argument rounded **up** to the next multiple of 50, give

    D(E) ≤ C(E+4400) + .00005.

The maximum tabulated difference in billionths is 49530. Thus in these columns one may extend the image grid with a fictitious independent packed plane conditioned on energy at least 4400. Its probability before conditioning exceeds .85. Use unconditional independent padding on the five-cell columns with four actual cells, which already have the spectral bound. This padding never enters the upper-frequency calculation. The loss in average price over all 512 columns is at most 64·.00005/512. It suffices to use .97499 for the price threshold.

Use the seven groups in [the joint comparison](together.md), now on the actual affine leaf. Each contains complete tiles, and the exact columns in one group are independent on its extended grid. For cutoff events a column costs at most 1/.85 for padding. For the main term apply Hölder with seven factors, each containing the good indicator, before changing any of the conditional image laws. Thus a total density from the artificial conditioning less than .85⁻⁶⁴<2¹⁶ enters under a seventh root. The additional genuine field density is at most 1.001. Group sizes need not be equal. The result is [the opening calculation](../terminal/early.md) with b=7 and initial factor bounded by

    1.001 · 2^((16−.97499·512a)/7).

Here a is the image tilt. As there, also use the five-cell cutoff on the four images plus one opening in the 88 columns of donor openings. The cutoff applies to the padded grid. Its exceptional probability uses the single-column density just described.

## Integrating the donor rows and openings

Use [the earlier grid substitution](free.md) with all nonzero fixed rows. The root test permits the D₀ correction on the exterior. The actual root quotient on the earlier comparison is uniform independently of T₀, which is important for the first ten rows of openings below. The eleven donor rows in this statement use T₁ indices in [4,53) and [68,109). All are available simultaneously. Each of the 11·1024 cells is a separate set of 128 independent logical digits on the completed grid. The other cells of X₂ can be fixed there. No independence at fixed passing history is used.

Use [the L2 mask argument](../l3/earlier.md) at 11 donors, mean 9900 and variance 990000, together with [the spectral mask bound](../l3/shift.md) K≤5000. Pay the L2 first-pass factor at fixed X₂ before integrating the donors. The pre-mask matrix test uses only non-donors. At a fixed prospective mask the norm of the mean-donor contribution in each pair is also fixed. Choose a bin for the maximum of these 512 norms, before using any of the image or donor estimates. Each upper endpoint N, twice the tilt a, and an integer exponent m are given in params in the checker. The first bin is [0,12000]. The last finite upper endpoint is 20000.

For fixed N bound the high plane by the noncentral quadratic calculation of [m5.md](m5.md#the-response-price), with R=(85/4)·2·11·224·2·31 and L=85·5000. Use that calculation's 162-atom law and last-tail exception. Combine the low and high comparisons using [the positive-part estimate](../l3/shift.md#adding-the-costs-without-separating-their-randomness). Apply [the face and point calculation](../terminal/early.md) for all eleven donor openings. The power 4/7 is at most one, as required there. On protected pairs use power 2/7 followed by a square root. In reduced() the powers 1/7 and 2/7 are rounded upward by a verified seventh root in the fixed-point units. The quadratic splines, hinge integration and shifts for opening energy are the same as [m5.py](m5.py), now at b=7. In particular the additional 300 on four-image columns covers the 224 binary cap. On the unrestricted remaining openings use [the pair comparison](../terminal/first.md) for the first ten rows and [the four-word calculation](../terminal/basis.md) with t=.57. The other nine opening rows include 10,…,13, which are unchanged in the variation of those ten. All pair and protected-face exceptional events are common across bins.

After the donor integration the opening prices at fixed bin depend on the bin and earlier data, without the L2 mask. As in [the weighted calculation](../terminal/weighted.md#why-the-full-price-multiplies), the price 2⁻ᵐ in the code includes the displayed initial exponent, the opening costs and the protected-face fee. In this application the bin probabilities have a uniform upper bound at each X₂ passing the pre-mask test. This lets us remove the matrix test immediately after the bin bound and use the original opening estimates on the earlier marginal. The first bin has m=153.

## The remaining norm probabilities

For a lower boundary n>0 write D=n²/.2625. The subgaussian Gram estimate of [weighted.md](../terminal/weighted.md) gives a probability bound 2⁻ˢ for exceeding n in one pair under the fresh mask distribution, where

    S = (D−T−R log(1+(D−T)/R))/(2L log 2).

Here use the table values with the million multiplier restored. The rounded lower bound saved() satisfies S+m≥155 in all 17 positive-boundary cases, using m from the following bin, and m=0 for overflow. The unnormalized mask restrictions can be dropped before applying this probability bound. There is no use of independence between a large norm and the earlier mask tests.

Add 512·17·2⁻¹⁵⁵ for these cases and 2⁻¹⁵³ for the first bin. Charge the rank tests, masks, opening point, high frequencies, paired openings, high-plane tail and cutoffs as in budget(). The 1200 cutoff allowance covers 512 original, 64 three-cell and 2·88 augmented tests, with the single-column padding density, and room for the second 2⁻¹⁶⁰ point or spectral cost. The initial, selection, field-grid and endpoint comparisons fit within 1.05·1.01⁹. Adding (.975)⁴⁰⁹⁶ brings the total below 2⁻¹⁴¹. The conclusion is an upper bound on joint mass at a fixed request. It involves no assumption on a distribution over requests.
