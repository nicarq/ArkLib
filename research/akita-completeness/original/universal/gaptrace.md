# Using the local ranks on both L3 and L4

Use the [original law](../Challenge.lean) with e distinct nonzero early T₁ multiplier rows per cohort, e even. For the L4 trace choose them from [5,65). They can depend on the fixed request and returned root proposal, before the setup. Choose a five-term progression as in [the local rank comparison](gapgrid.md) in each cohort.

* **Four late rows.** Use the comparison on the sets 02 and 13, each retaining any one of the e early products. Local rank five on both signs per chosen late row suffices.
* **Five late rows.** Use 024 and 13 with the same retentions. Local rank seven on both signs suffices. Either version can also use the general test in gapgrid. No joint comparison between the two sets is needed.

For instance the native examples of gapgrid meet the tests in all eight cohorts. They have n=44 in [rankslope](rankslope.md) and at least 768 active multipliers at every native position. Hence the six-early test there applies after its root exclusion. One can use these conclusions without the test on the far setup, including when the native map is globally deficient and fixes the entire setup prefix.

## The realized first digit before L3

Here is the improvement to [the dyadic table](dyadic.md) with e=6. The same reading order, meanings and per-test costs apply. [dyadic.py](dyadic.py) prints the deviations from 4816 for the means, as well as the checks for 2,4,8 early products.

| Late | Mean 128 | RMS 128 | Fourth 128 | Mean 64 | RMS 64 | Fourth 64 |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 5496 | 1233 | 2013 | 5709 | 1344 | 2335 |
| 5 | 5496 | 1230 | 2012 | 5708 | 1338 | 2330 |

## L4 log moments

Use exactly the two trace quantities L₀ and L₁ of [rankslope](rankslope.md), the same n lower bound on active slots at every column and its earlier exclusions. Only the columns marked 7 and 23 require the stated T₂ comparisons, and they bound (L₀+L₁)/2. The L₀ columns are free of T₂ hypotheses. These numbers are upper bounds on log moments. They are not failure probabilities.

| n | e | Four, L₀ | Four, 7 | Four, 23 | Five, L₀ | Five, 7 | Five, 23 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 44 | 6 | 9.05 | 9.95 | 11.22 | 8.36 | 9.23 | 10.49 |
| 44 | 4 | 10.58 | 11.51 | 13.14 | 9.57 | 10.47 | 12.08 |
| 44 | 2 | 14.19 | 17.94 | 21.30 | 12.59 | 16.32 | 19.68 |
| 16 | 6 | 9.41 | 10.46 | 12.15 | 8.70 | 9.73 | 11.40 |
| 16 | 4 | 10.95 | 12.06 | 14.32 | 9.93 | 11.00 | 13.24 |
| 4 | 6 | 10.19 | 11.85 | 14.20 | 9.47 | 11.09 | 13.43 |
| 4 | 4 | 11.76 | 13.67 | 16.43 | 10.71 | 12.58 | 15.34 |
| 0 | 6 | 12.71 | 15.25 | 17.94 | 11.95 | 14.46 | 17.15 |
| 0 | 4 | 14.35 | 17.28 | 20.02 | 13.23 | 16.16 | 18.90 |
| 0 | 2 | 22.63 | 26.25 | 28.97 | 21.02 | 24.64 | 27.36 |

## Proof

Keep the common submeasure after the comparisons. In each Fourier monomial of [bipartite](bipartite.md) or [rankslope](rankslope.md) write Bᵢ for the absolute conditional mask characteristic of early row i, and Cₜ for a late one. As before use the arithmetic mean of Bᵢᵉ in place of their product. For each i, with A,B the two sets of late rows, Cauchy bounds the integral of

    Bᵢᵉ ∏_{t in A∪B} Cₜ

by the geometric mean of the integrals of Bᵢᵉ∏_{t in A} Cₜ² and Bᵢᵉ∏_{t in B} Cₜ². Each integral now uses just one comparison with one early product. The nonzero early row gives an individually uniform product by [marginal](marginal.md). Grid replacement costs at most (2³²/q)^(4·2048). In the auxiliary estimates the lists of mask counts are (e,2,2) twice, or (e,2,2) and (e,2,2,2). No phases of the other response terms were retained.

Use Cauchy on the positive Fourier sum. For the first-digit prices use the two resulting moments in the final integer inequality of dyadic. For the trace prices this gives the arithmetic mean of the two upper **log** moments of the low response. Hölder over the parts and the high-energy price use identical parameters for the two lists. After the sum over bins, Cauchy again permits the arithmetic mean of the final upper log bounds. In [gaptrace.py](gaptrace.py) use the plans from rankslope for early count e and late count min(e,4). The valuation, Laplace and two-site calculations in [groupprice.py](groupprice.py) multiply as many independent factors as there are entries in the list. All entries are still 2,4 or 6.

Up to 144 comparisons suffice for both late choices with six early rows. At most 3·8·8 comparisons suffice with eight early rows for the first-digit estimates. At cost below 2⁻¹⁶⁰ per comparison these fit, respectively, the earlier exclusions of 2⁻¹³⁹ in rankslope and 2⁻¹⁴³ for all 27 first-digit tests, when using the stated root guarantees. Image assumptions for the mixed trace estimates remain separate. None of these calculations bounds the missing matrix terms in L4 admission.
