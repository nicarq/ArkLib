# A smaller common budget on the actual earlier grids

Write K for the [surviving ordered count](sign_score.md#combining-charges). This bound applies to that K without changing any scoring order or recomputing the optimizing graph. Fix the same setup, earlier proposals and true L₂ support. The 930 signs are still fair before the gates. Let μⱼ be the sign mean of the full column energy with the original extension off passage.

For every input, outside mass below 2⁻¹⁷³ on the **original** prior, simultaneously

    μⱼ ≤ 22186 + eⱼ,    0 ≤ eⱼ ≤ 18816,
    ∑ eⱼ ≤ Λ′ = 7271 W + 6991 P + 9408 M.

Use the [original assignments](sign_center.md). W and P count distinct whole and partial grids used and M counts uncovered positions. These quantities and e depend on the earlier data and supports. Only sign alternatives on the **same** support share them. No native or residual rank bound is assumed. With no donors M may be 1024. This is an additional test on K. Even if none of its exceptional mass was previously paid, its cost in E K is below (1/32)·2⁻¹⁵⁰.

## Keeping the fourth harmonic

Use the actual earlier marginal comparison of [the starting means](sign_center.md#low-means-using-one-earlier-product-at-a-time) for each eligible raw product separately. Freeze supports before applying it. Allow arbitrary values of the other rows by taking absolute values of their characteristic functions. Remove gates only for nonnegative upper bounds on this marginal. The grid has 128 cells for a whole product and eight for a partial comparison. Its density factor is below 1.001, with a common earlier exception below 2⁻³²⁰.

At site i of a cell t use Bₜᵢ and H from the starting means. Let u count odd packed entries among the 31 taps of the chosen donor. Retain the fourth harmonic paired with the twelfth. Its absolute product is exactly the indicator of u = 0. The unpaired eighth costs at most 1/2. Thus for the expected low energy Dₜ,

    (Dₜ − 4928)₊ ≤ ∑ᵢ wᵢ (Bₜᵢ + 2·1{u=0}),    4928 = 224·22.

Use the right side as a nonnegative envelope on the chosen grid. The key is to average in two steps, with different numbers of appearances for the upper parts and parities.

## Two applications of Hölder

Given all packed parities, upper parts of packed entries modulo 16 are independent uniform. For positive s let m(u) be the exact rational upper bound from [the conditional moment calculation](sign_center.py) for E 2^(sB) at this site given u. It applies to each odd harmonic after the corresponding odd permutation of the parity class. Put L(u) = m(u)·2^(2s·1{u=0}). For G the sum of all right sides over the n cells, first use Hölder with reciprocal exponents wᵢ/62. A packed upper part occurs in exactly 31 translated tap sets with weights at most two. Thus

    E[2^(sG/62) | parities] ≤ ∏ₜᵢ L(uₜᵢ)^(wᵢ/62).

Now integrate the independent parity bits, one per singleton or signed pack pair. Each bit can occur in up to 62 tap sets. Use reciprocal exponents wᵢ/124 on the factors written as (L²)^(wᵢ/124). In a single tap set suppose k complete pairs occur. Then u is twice a binomial (k,1/2) plus an independent binomial (31−2k,1/2). Hence

    E 2^(sG/62) ≤ A^(224n/124),    A = max over 0 ≤ k ≤ 15 of E L(u)².

Both steps follow by integrating one independent variable at a time, filling unused Hölder weight with a constant one. The second step keeps both sites of each packed pair on one parity bit. It requires no joint independence between earlier products.

At s = 201/128 for whole grids or 208/128 for partial grids the [integer check](survivor_mean.py) gives the respective cutoffs 7271 and 6991 with probability below 2⁻¹⁸¹ on each good marginal. It rounds m(u)² up at scale 10⁹ and replaces 2^(4s) at u = 0 by the least integer whose 32nd power reaches 2^(128s). It verifies the power comparison after raising to 124. The 101 whole and 128 partial comparisons together with the common exception cost below 2⁻¹⁷³. Positive parts allow any subset to be assigned later. For each uncovered position use 224·(64−22). Define eⱼ as the sum of the two positive low excesses in column j.

## Symmetric high squares

The [middle argument](sign_center.md#the-other-two-planes-for-fixed-supports) still gives 5444. For an unrounded integer Y, use h(Y) = floor((Y+136)/256), including off passage. The following integer inequality holds for all |Y| ≤ 14880 by exhaustive checking.

    45227 (h(Y)² + h(−Y)²) ≤ 2Y² + 52918.

Reversing all signs preserves the fresh distribution before passing, even in singular cases. The expected raw squared norm with weights is at most 2·930·14336 as before. Thus the weighted high mean is at most 721. The placement gives two cells per plane, yielding 2·(4928+5444+721) = 22186.

## Consequence for edge demands

On every retained edge the [existing allowance](sign_score.md#a-common-constraint-on-charged-edges-across-sign-completions) A(h) computed at either fixed h still applies. No new score is requested. Consequently eᵢ+eⱼ > 13930−A(h) since 58302−2·22186 = 13930. A pair whose starting means already sum to at least 58302 needs eᵢ+eⱼ ≥ 13930. Take maxima over sign continuations at each support. With nine whole grids and no missing cells the budget is 65439. Five disjoint demands of 13930 are impossible, and the [sharp count](survivors/01.md) gives at most 2038 such unordered pairs, compared with 3051 from the old centers.

The expectation on the remaining histories still needs a bound. The argument excludes incompatible demands, including across different sign continuations, but many continuations of one edge may make the same small demand. The grid loss above can be reserved by targeting (4056−1/32)/2¹⁵⁰ on the remainder. All charges stay before first-passing selection. Coverage, q₀, the separate (33) estimate, later stages and proof size are unchanged.

Run `python3 -B diagnostics/survivor_mean.py` from original. It checks all pairs of radix digits, 4096 reduced tap triples, five candidate rates and all scalar high values using symmetry. The grid argument is a written deduction.

## Pairing the two low positions of one column

The two low positions are t = 171j mod 512 and t+512. **One donor at each can suffice.** Choose before setup, given points and a passing root proposal. Use any of the following comparisons for two donor products.

* For two indices in [65,109) containing complete active packets use [dualpair](../universal/dualpair.md). Opposite positions have indices differing by 4 modulo 8. In the range 1 through 43 such gaps are never divisible by 11. Within a group the positive gap is a multiple of eight at most 40, again admissible.
* For one such late row and one nonzero fixed row below 65 use the [early and late proof](../universal/orbits.md). Its span count uses a fixed earlier row and a complete packet. The same-residue condition there is for placement at one site. Neither the rank count nor integration uses equality of residues, so the argument applies across positions as well.
* For two fixed rows below 65 use linear independence on each of the two field components. On each component the two linear functionals on the single uniform setup are surjective together. These are sufficient comparisons only. No rank is imposed on other rows or the remaining image.

Define eⱼ using the **actual** two low excesses. For one predetermined pair across positions the two packed cells are dominated jointly by independent digit grids with factor below 1.001, after the common exceptions. Fix both supports before integration. Even a repeated mask row causes no problem. Each site bound averages just its own donor signs, and each input variable is in one donor cell. Thus the same two Hölder steps with n = 2 and 31 taps at rate 211/128 give

    eⱼ ≤ 6762                                            except for mass < 2⁻¹⁷⁸.

An alternative uses one predetermined pair **within** each available group of positions. Keep both cosine products in the conditional mean. The two rows here are distinct, so the factors multiply. There are 62 taps at a site and at most 30 complete packed pairs among them. Each input coefficient is still tapped exactly 31 times. Thus the Hölder loads 62 and 124 stay the same. Use n ≤ 128, replace 31 by 62 in the site moments and in the parity count, and take rate 413/128. This gives

    ∑ over the group (Dₜ − 4928)₊ ≤ 3358                  except for mass < 2⁻¹⁷⁴.

These are marginal uses of the joint law. No probabilities of different groups are multiplied. Include one comparison per column and one per group, wherever available. Include also all single-grid costs above. Their combined exceptional mass is below

    2⁻¹⁶⁸ + 65·44·2⁻⁴⁰⁹⁵⁸ + 2⁻³²⁰ + 229·2⁻¹⁸¹ + 512·2⁻¹⁷⁸ + 9·2⁻¹⁷⁴ < 2⁻¹⁶⁷.

The first term is common to all late pairs. Selection is before setup, so no union over root proposals or query points is needed. Intersecting the good events keeps the nonnegative bounds valid. This charges less than 2 units of 2⁻¹⁵⁰ in E K, including the previous 1/32 allowance.

Call a column covered if it has a comparison across its two positions or within both their groups. Then eⱼ ≤ 6762. Every edge with two covered endpoints starts at least **406** below 58302. Its sign path must have A(h) > 406 at each prescribed tilt. This discharges the high-start alternative on these endpoints. For all other columns retain the assigned grid bounds, including 9408 for each unassigned cell. In particular neither a missing donor nor a zero row is discarded from the average.

Counting native blocks i with [16768+11i,16768+11(i+1)) inside a late row gives 112, 123, 134, 134, 134, 112, 112, 112 blocks by residue modulo eight. At least 913 active blocks leave fewer than 112 inactive. Hence each residue has an eligible late donor and every column has the comparison across positions. This sufficient count allows rank one. The test itself also applies below that count.

The remaining target is E[K on the intersection of good events] ≤ 4054/2¹⁵⁰, with every uncovered edge included. Even covered edges can gain 406 on a sign path. Bounding their frequency together with the actual offsets and gates remains open. The [private Lean checks](SurvivorMean.lean) prove the high square inequality for every integer, the weighted average given a reversing permutation and the raw second moment, the demand arithmetic and the [stronger gap](survivor_load.md) given the corresponding mean bounds, and the final addition given both mass estimates. They do not formalize the grid comparisons, the two Hölder steps or the remaining expectation. The checker above also tests the placement, rates and joint cost exactly.
