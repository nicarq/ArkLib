# Block 9 with a short nonlinear suffix

This is a conditional extension of rows.md. It applies before imposing any L1 stops, to the same shared ideal tape and arbitrary fixed admitted query. Fix a passing L0 proposal and the setup-independent coins as there. We give separate marginal comparisons, chosen before those draws, for as many as six of the ten unsplit images of block 9. Each selected image has

    |E[I χ(T2)]| ≤ 2^(−98)

for every fixed nonconstant character of that one output, with I the indicator of passage of this window and a nonzero packed source. Accidental zero output remains possible on I. As in pricing.md, the source-zero branch contributes its structural reference separately. The earlier first-success factor is restored only after obtaining a nonnegative comparison.

## What remains in the suffix

The layout used here is moving/history.hpp lines 74–175, with the ordinary A0 relation and corrected radix in reference/profiles.cpp lines 57–83 and the digit order of law/prefix.hpp lines 10–59. The observation order and linearity are as in fifteen/argument.md. This window uses planes 576–639, all of positions 192–212 and the low plane of position 213. There are 44 T0 rows in S1, numbered 65–108, and each supplies the whole window. Every touched T0 product appears in just one such row. The 128 touched products and the complete native groups observed from each are checked in both directions by suffix.py.

The nonlinear part of S1 starts at position 128 in row 109. Its initial (256+2048+9·256)·11 = 50688 scalar entries include consistency and the quotients for A0, B0 and D0. The B0 and D0 bit strings use 8·256·32 and 256·32 entries, then the two width-128 quotients use 2·128·11 entries. At offset 127232 there follow 4096 bits y from the width-128 B0 branch, 4096 bits from the D0 branch and two width-64 quotients in the same order. Position 192 begins at offset 131072. Only 5760 entries of the suffix remain, followed by zero padding.

Observe the 256 reduced D0 coefficients and the first four big setup entries U[0,4). These are linear observations at this stage. They fix the D0 branch here, since its two ordinary products use just 8192 and 4096 scalar setup entries. For the B0 branch it suffices to guess the last 256 bits of y and the 64 high coefficients of the final ordinary product. Its degree is at most 126, hence the last high coefficient is zero. The number of possible lists of guesses is at most

    2^256 q^63 < 2^2272.

These are guesses about U, independent of the L1 masks. No uniformity of the guesses is presumed.

## Averaging over twenty masks

In addition observe the full native groups used locally from the T0 products, with linear span L as in rows.md. Write z for all three observations. Choose twenty S1 rows A among 65–108 by the rank rule below. Freeze the L1 masks outside A. For each list b of guesses, each tape U and each tuple m of the twenty remaining masks let G_b(U,m) be the indicator I times χ on the resulting T2 calculation using the guessed suffix. The packed source and the indicator at fixed b and m are determined by z. Set G to zero on inadmissible local digit patterns. Let b(U) be the actual list.

By Cauchy on U and the nonnegativity of the squared magnitudes,

    |E G_{b(U)}(U,m)|² ≤ Σ_b E_U |E_m G_b(U,m)|².

Expand the right hand side over two independent copies m and n of the mask tuple. The diagonal costs 2^(−20·129) per list. For fixed b,m,n the real part of the product with the second phase conjugated is the cosine for the difference of their two packed sources, times both indicators. On an affine setup fiber given z, its average vanishes unless the character pullback of this difference belongs to the observation span. We retain only the probability of that inclusion. In particular, this average has **no condition that b(U)=b**. This is the application of the checked PooledCost.PrefixPhase.collision using PooledCost.SuffixChoice.adaptive. The two copies occur only in the analysis.

## Size of the difference space

Take S to be negacyclic shift by 64 on each big dual slot. Project L+SL off the first four setup entries. In this projected space let p_a be the dimension supported on the remaining coordinates of output row a, where a runs from 0 to 9. These supports are disjoint. Thus Σ p_a ≤ 195072 by the partial-product count in rows.md. Adding the reduced D0 observations and their shifts increases each p_a by at most 512.

For a character with both small components active let k=1, otherwise k=2. After deleting the four setup entries, each pullback satisfying inclusion has its logical source difference in a space of dimension at most (p_a+512)/k, using projection π on logical pairs when k=2 as in rows.md. Indeed deletion commutes with S and removes whole big slots, so the disjointness of a one-component subspace with its 64-shift is unchanged. Apply the inverse character multiplier and undo packing on the retained entries.

Recompose complete triplets with coefficients 1,16,256. For a=0 the four missing planes affect just two positions, 192 and 193. Allow these two recomposed positions freely, costing at most 4096/k dimensions. The resulting difference lies in a fixed space V of dimension at most w_a/k with

    w_a = p_a + 512 + 4096·1_{a=0}.

All spaces are fixed before the setup values. The 21 complete positions have N=43008 scalar entries. On them the integer response has no field wrap since 110·31·4 < q/2, and at a passage the triplets recompose exactly.

Fix m and n different. Take one row r∈A where they differ and let x_r be its N logical S1 scalars on the complete positions. The full difference test implies

    π( (m_r−n_r)(X^16) x_r + Σ_{s∈A, s≠r} (m_s−n_s)(X^16) x_s ) ∈ V.

All additive contributions from outside A cancel. Multiplication by the mask difference is invertible by shortness and π is onto a space of dimension N/k. Given the native T0 groups of the other nineteen rows in A this is an affine restriction on x_r of codimension at least (N−w_a)/k, or an empty event. At this point we drop all conditions on the other observations, the guessed suffix and local passage. The restriction depends only on the fixed maps, masks and those nineteen rows.

## A two-bit pivot bound and the rank rule

Let d_r be the number of scalar T0 words in the observed native groups of row r minus the additional F-rank these observations supply given the other nineteen. A zero product is counted in the word total and contributes no rank. Since all these observations are linear, the conditional law of the words is bounded by q^d_r times uniform probability on all the row words. There are at most 3·2048 words. Passing from the uniform centered field words to full centered 32-bit words costs an additional factor below two by Bernoulli's inequality.

On the full centered interval [−2^31,2^31) the first ten balanced radix-eight digits of a word are uniform and independent. Indeed they specify the residue modulo 8^10. Each residue has four completions in the interval, giving four distinct choices for the final digit. Order digits within a word from low to high. Given earlier retained digits any retained digit has atom at most 1/4, by averaging over omitted lower digits. Words on this comparison grid are independent. Arrange an affine system of codimension c in echelon form using rightmost pivots. Each pivot is determined by preceding digits, so the probability is at most 4^(−c). This works also on arbitrarily permuted subsets by restoring the indicated order before elimination.

For a fixed off-diagonal pair the probability is therefore at most 2^(1+32d_r−(N−w_a)), taking k=2 as worst case. The squared bias is at most

    2^2272 (2^(−2580) + 2^(1+32 max_{r∈A} d_r−(N−w_a))).

This is below 2^(−196) when N−w_a−32 max d_r ≥ 2470. Six rows can be chosen by taking the six smallest widths, because w_(j) ≤ floor((195072+4096)/(11−j))+512 for increasing order starting at j=1. Here are sufficient tests from suffix.log.

| Rows selected | Width cap | Maximum d_r | Sufficient total defect strictly below |
|---:|---:|---:|---:|
| 1 | 20428 | 628 | 15725 |
| 2 | 22641 | 559 | 14000 |
| 3 | 25408 | 472 | 11825 |
| 4 | 28964 | 361 | 9050 |
| 5 | 33706 | 213 | 5350 |
| 6 | 40345 | 6 | 175 |

For the last column use total word count minus joint rank for all 44 rows. Delete any row whose defect given all the others exceeds the maximum. Each deletion reduces the total defect by at least that maximum plus one. Reaching nineteen rows would require 25 deletions. Thus the stated strict inequality suffices for twenty good rows. Taking any twenty at the end can only reduce their conditional defects.

A separate sufficient condition is 2048−r₊−r₋ ≤ 24, where the ranks are those of the root M in the big CRT fields. Choose a row basis on each factor. At most 24 products are missing from the intersection, and each touches at most one local S1 row. At least twenty entire S1 rows therefore use independent uniform products, giving d_r=0 throughout. This covers six outputs irrespective of column support. For M beginning with a 1024 by 1024 identity and otherwise zero, the per-row width counts in suffix.log are at most 17984 and all ten outputs qualify. The 640-row truncation is handled in repair.md.

Apply the full Fourier transfer of pricing.md with bias 2^(−98) and its structural-zero accounting. The comparison error for the original unsplit price is covered inside the earlier reference by selection.md. The cubic comparison of cubic.md gives the further savings in suffix.log. For example six such additional images give Pr[H3] ≤ .003871952 + L20 + Δ76 + ∫D, using all preceding unconditional comparisons. The test has changed only the set of proven positive excesses. The multiplier and all remaining charges keep their original definitions.
