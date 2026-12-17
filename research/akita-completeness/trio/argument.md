# Three rows under one shared setup

Private research note, 16 December 2026. We keep the [pinned direct fp32 dense profile](../refs.md) at 73,231 proof bytes. The calculations use the existing coordinates and nonces. No new message or source of randomness enters the protocol. The arbitrary-root completeness question remains open.

## Main result

Fix any input in the [earlier honest family](../placement/argument.md) before drawing the setup. This includes both rank-one and higher-rank examples. It requires the zero ordinary point, a particular sparse placement with 56 signed entries, and the 306 allowed block choices. No additional limits on how many later rows touch a setup window are required here. Use the [ideal one-draw experiment](../carry/argument.md) with a flat shared setup, the original early selection, fresh ideal oracle coins, the earlier tenth-moment transfer for independent setup words and the direct one-group, one-chunk tensor route. No assertion is made for a fixed deployed hash seed.

Numbering from zero, let $T_*$ be the weighted digit energy of the 24 inner images of S3 rows 8, 9 and 10. Let $P_*$ be the three corresponding partial-opening energies. Let $U$ be the weighted low plane of the **whole** selected L3 response. All energies are in the L4 input. In each line $b$ means an upper bound of $2^{-b}$ on the joint mass of reaching the specified step and exceeding the indicated threshold. The last line includes selection from 4,096 L3 attempts.

| Quantity | Threshold | Ideal bits |
|---|---:|---:|
| $T_*$ | 3,250,000 | 179 |
| $T_*+P_*$ | 3,740,000 | 174 |
| $U+T_*+P_*$ | 14,200,000 | 175 |

The first two lines use [projected image moments and endpoint mixing](images.md). The [last certificate](response.json) uses a different allocation of positions across several comparisons. It saves 540,000 against adding the earlier 11,000,000 low-plane threshold to the new separate 3,740,000 threshold. It does not imply that the remainder fits with overwhelming probability. The [remaining nine rows](residual.md) require a joint calculation.

## The order of integration

We use probability bounds on submeasures. Paying for a failed test means upper bounding its mass before normalization. A pointwise upper bound on measure applies to **every nonnegative integrand**, including an exponential of centered energy. It does not require monotonicity.

1. Use the [smaller observation tree](../images/rank.md) and [B2 translation](../placement/argument.md) first. On passing fibers replace the raw B2 pair by independent $Y'$ in the joint law of S3 and its A3 products, with the earlier data and T2 retained. Drop the good indicator in the resulting nonnegative integral. The old exceptions cost less than $2^{-7677}$ in uniform measure. This step removes the dependence of the other S3 rows on the fresh row-9 digits through compression.
2. Use the [four unconditional-in-the-family rank increments](../images/rank.md) for A3 output indices 0 through 3 of S3 row 9. Conditional on all T2, the earlier leaf, $Y'$ and the other 92 A3 products, replace those four by independent uniform ring elements on passing fibers. Their rank exception costs less than $2^{-294}$. This is an equality for the observables and the other retained products. We can drop the test by domination and evaluate the remaining functions of the original tape. The replacement does **not** keep the A3 coefficients as an observable. It is essential to perform this replacement on the probability event before imposing the new seed tests. The independent four contribute $M_4(t)$ in the notation of [the image note](images.md).
3. Return to the original tape for the remaining observables, retaining independent $Y'$ and these four auxiliary uniform outputs. Extra observations and bad-seed sets below are only for this new comparison. We may refine to the [earlier tree](../placement/argument.md) revealing 32 big slots to apply its T2 rank certificate. There is no step needing the four T9 products to be uniform given this finer tree.
4. Test the endpoint, image caps, seed and rank exceptions **once**, before using Hölder. These tests precede the L3 candidate. A failed test is never multiplied by an exponential weight. For an individual expectation, drop the other test indicators and retain only the ones needed for that bound. Keep the distribution of each earlier answer with its original mass.
5. With the ideal endpoint and one L3 candidate fixed, apply the weighted comparisons below. The ordinary L3 challenges do not depend on the setup after reserving fresh ideal coins at each address. At a fixed candidate, the response at a position uses only that position of S3. Response offsets determined by the other rows are fixed when row 9 varies. The [single-row low-plane lemma](../single/argument.md) is uniform in those offsets.

These steps concern only the observable tuple in the theorem. Future aborts and extra commitments can be dropped in an upper bound. A full transcript or setup-dependent input chosen after sampling the tape would invalidate this argument.

## Allocating the positions

The 64 T2 outputs at indices $162,\ldots,225$ give the 512 row-9 columns, eight whole columns per output. The inner A3 and A2 matrices read the same flat prefix in units of $R_{128}$. A pair of A3 rows $2g,2g+1$ reads exactly A2 row $g$. Exposing such a pair excludes from that comparison every T2 index $i$ with $i\bmod10=g$. For the two last pairs we reserve three additional T2 polynomials to average the two remaining row-9 products for the pair.

| A3 pair | Blocked indices | Additional reserve | Unavailable columns |
|---|---|---|---:|
| 0, 1 | 170, 180, 190, 200, 210, 220 | None | 48 |
| 2, 3 | 171, 181, 191, 201, 211, 221 | None | 48 |
| 4, 5 | 162, 172, 182, 192, 202, 212, 222 | 164, 165, 166 | 80 |
| 6, 7 | 163, 173, 183, 193, 203, 213, 223 | 167, 168, 169 | 80 |

The four sets are disjoint with 32 T2 polynomials or 256 positions in total. [Address checks](response.py) and [independent counts](test_trio.py). The other 256 positions are always available to the four comparisons.

Use weights $0.16$ for each of the four pairs, $0.28$ for a comparison carrying partials 8 and 10 and a total of $0.08$ for partial 9. For the usual endpoints divide the latter into **four** comparisons, each with weight $0.02$. Reserve one of the four 128-column faces in each such comparison. Each covers three faces for the response and uses the remaining face to mix the whole partial 9. Give each one quarter of that same partial energy. The partial tilt is therefore $t/0.08$, not $t/0.02$. These comparisons do not require independence between copies of the partial.

Let $a_j$ be the sum of comparison weights in which position $j$ is available. It is 0.82 on 256 positions and 0.98 on the others. In comparison $g$ include each available centered term $(U_j-19152)/a_j$. Split each other centered energy contribution between its designated comparisons in the specified fractions and divide by their weights. Then the weighted sum reconstructs the centered target exactly. Exponentiate and apply Hölder on the same submeasure with those weights. [Lean arithmetic](Trio.lean).

### What each comparison retains

* **An A3 pair.** Fix just that pair on the earlier tree, as well as the other T2 outputs except the eligible row-9 digits. The prior dual argument permits every joint choice of those eligible raw outputs. Compare to independent logical digits. For the last two pairs integrate the reserved three T2 polynomials first. They contain 12,288 bits and determine a random contribution to 8,192 output bits. The [collision argument](images.md) bounds mean twice the variation by $2^{-2048}$. On all but $2^{-548}$ of seeds the error is at most $2^{-1500}$ uniformly over translations. The reserved positions have no $U_j$ factor. This removes the dependence on the other columns in those products. Integrate the available response columns next. Only the row-8 and row-10 products for this pair remain. With their actual marginal, use the same comparison on three row-10 T2 polynomials out of 226 through 229, keeping row 8 fixed. For row 8 use the [two-output capped moment](images.md) with one T2 output, using 161 in pair 0 and 160 in each of the other pairs. In each use, hold the remaining digits of the translated input fixed. No seed needs to be random conditional on earlier observations. The failure bound uses the seed marginal on the original uniform tape.
* **Partials 8 and 10.** All response columns are available. Integrate row 9 first at fixed other T2 values and $Y'$. Then use the two independent faces of 16 and 32 positions under the T2 digit comparison. On good lane tests the [second-moment comparison](images.md) for each partial has factor $(9/8)^{16}M_1(2s)^{1/2}$ at $s=t/0.28$. An uncontrolled partial instead costs its deterministic 344,960.
* **Partial 9.** Use the full row-9 comparison with the other T2 and $Y'$ fixed. The 128 reserved positions are one seven-dimensional coordinate face. Given all other digits, the good endpoint test for that face dominates the partial by a uniform ring at cost $(513/512)^{32}$. The translation contributed by other positions is unrestricted. Only then integrate the other 384 response columns. The face test depends on the endpoint and the reference input law, independently of the realized digits.

If all free axes are regular and all four face tests and the row-10 lane test pass, distinguish the two cases according to whether the row-8 lane test passes. The failing case has endpoint mass below $2^{-60}$. In all remaining cases charge the two side partials at their deterministic maximum. Replace the four partial-9 comparisons by a single weight $0.08$ comparison reserving all of row 9, with the full-row test. The response weights are now 0.76 and 0.92. This last class has endpoint mass below $2^{-122}$ by the union of $18/Q$, four seven-axis tests and the five-axis lane failure. A full-row failure is separately charged. The endpoints are classified in advance of the candidate.

## A common challenge band

Use [the earlier band proof](../rank/bands.md) through band 52 and the [signed gaps thereafter](../single/argument.md). The same mask multiplies row 9 at every column. For the first bands the upper moment score depends only on that mask, since absolute character values remove the offsets. To use two tilts at once let $g_a,g_d$ be the actual scores and $G_a,G_d$ their certified conditional-mean bounds for the chosen band. Here $a,d$ are the two available weights. Test
$$
 a\,g_a/G_a+d\,g_d/G_d\le a+d .
$$
On any candidate event of mass at least $2^{-b}$ the conditional mean of the left side is at most $a+d$ by the earlier character bounds at each tilt. Therefore the rejection mass is at most $2^{-b}$. On passing candidates weighted AM–GM bounds $g_a^{256a}g_d^{256d}$ by $G_a^{256a}G_d^{256d}$. For the gap classes both estimates are pointwise. The first tilt is $t/a=i/10^6$. The second is rounded up to the next millionth. Convexity interpolates an exponential moment between its value 1 at zero and its upper bound at the rounded tilt. Equivalently use the larger of one and the actual score at the rounded tilt before the test, which is harmless here because the positive-coefficient moment majorants are at least one.

For the image factors put $s=t/0.16$, $J=M_2(s)+2^{-1500}e^{458304s}$ and use the capped pair factor $K_2(s)$ from [the image proof](images.md). They contribute
$$
 M_4(t) \big[J^6 K_2(s)^4\big]^{0.16}.
$$
There are four row-10 pairs and two remaining row-9 pairs in the six. The separate raw digit comparisons cost at most $1.001^4$ outside the partial factors. This follows by counting at most three successive comparisons in each pair, at most two in either partial comparison, and using the weights summing to one. Each comparison consumes at most 70 raw images. The per-band tilt, excess threshold and outward rounding are in [response.py](response.py).

The band and endpoint class mass bounds hold for every earlier tape. Restricting the likelihood moment to their intersection therefore leaves both masses outside the tenth-moment transfer. Apply the early multiplier 1.009 and 4,096 attempts for the response. Charge $2^{-220}+4(1.001)\Pr_{\rm cap,2}$ once before selection, including the rank, seed, compression and full-row endpoint failures. The four two-output caps have the same pre-candidate bound. The [rational certificate](response.json) gives a joint upper bound below $2^{-175}$, or less than $0.022\cdot2^{-170}$. [Checks and scope](review.md).
