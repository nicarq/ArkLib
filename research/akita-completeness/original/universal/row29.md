# Row 29, retaining all suffix contributions

Fix a request, ordinary query and returned root proposal satisfying the weak first lift in suffix.md. No assumption on F, root openings or the setup prefix beyond that lift is needed. Fix a single prospective L1 proposal independently of the setup, from the ordinary valid proposal law. Average over the original L1 point. Evaluate the below row even on a failed L1 proposal. Then the joint law of the **ten** T₂ products of S₂ row 29 differs in total variation from uniform by **less than 2⁻¹⁷⁶**. This is a marginal estimate. For an event on the reached process, first dominate L1 selection by the single-proposal law times 1.000000002 as in carry/argument.md. This applies the same conditional formula on successful proposals. No L2 or later proposal changes these products. Charge any failure of the root test separately.

The computation uses the setup only once. It relies on the layouts and rank and opening estimates in suffix.md, complete.md, free.md and terminal/raw.md. Run row29.py next to their scripts. Use the same big ring R, small ring S of degree 128, and q=2³²−99.

## The row and the linear maps

Use Stock.{foldParts,consistency,aQuotient,compressed,images}. In 128-word cells the last row starts at 29696. Its first 64 cells are the last half of the T₁ product at t=108. Its next 128 cells are the whole product at t=109. The remaining cells are exactly the suffix and padding described in suffix.md.

Reserve the first 96 cells of this row. Their 12288 raw digits are the eight digits of 1536 field words, namely the last 1024 words of product 108 and the first 512 of product 109. These are aligned groups of 256 words. Write H for the 1536 words and X(H) for their packed digit cells. Denote by W the remaining 1536 words of product 109. The unused first half of product 108 need never be conditioned into the final estimate.

Write R₀(U) for the first six big setup slots in each of the ten bands. These are all the setup slots used on the reserved cells. The result of applying them to X(H) is denoted by L_{R₀(U)}(X(H)). A band is 64 consecutive big slots and each big slot contains 16 ordinary cells.

For the affine argument expose the following earlier data Ω in their true order. Use the actual root readings, including T₀, B₀, D₀, aQuotient₀ and the first 32 big setup slots, hence S₁. Fix F=T₁[0:65], the first two formal B₁ slices (computed from F), and formal D₁. All these are affine observations with coefficients given by earlier answers. The point and prospective masks are fixed for these observations. The remaining setup is uniform on the affine leaf. Knowing Ω, the following additional values suffice to compute every complementary cell:

    a = A₁, the 2047 free positions of the actual high quotient,
    b = the final two formal B₁ products (511 coefficients each),
    w = W.

The first 32 setup slots determine all compression operations given the reduced readings. The consistency term is fixed already. Conditional on Ω, for **candidate** values C=(a,b,w), let Φ_C(U) be the ten products using only the complementary cells, calculated with those candidates. This is a fixed linear map of the setup on this leaf. On the actual candidates the complete vector is exactly

    Z = L_{R₀(U)}(X(H)) + Φ_C(U).

Let T denote all T₁ readings. Once Ω is fixed, T and A₁ are affine in U. Once T is known, both late B₁ formal maps are linear with known multipliers.

## Two rank tests and why they suffice

For the **actual** values of C require:

1. On the Ω directions preserving R₀ and Φ_C, the joint map to A₁ and the whole products 108,109 is onto.
2. On the Ω directions preserving all T, A₁, R₀ and Φ_C the two late formal B₁ products are jointly onto.

The first test uses only Ω and the candidate C. For the second also use T. Neither test needs the values of Φ_C or R₀.

Here is the order of integration, important because C itself contains the outputs of the maps being tested. For a nonnegative test f≤1, insert the two rank indicators then sum over all candidate triples, with equality indicators for their actual values. For each fixed triple condition on Ω,T,A₁,R₀,Φ_C. Test 2 implies that the indicator for the two late B₁ products can be replaced by q⁻¹⁰²² on passing leaves, since every other term is already fixed. Drop the test 2 indicator after this equality. Now condition on Ω,R₀,Φ_C only. Test 1 implies that the indicators for A₁,W cost q^(−2047−1536), and H is independent uniform there. Drop test 1 after this comparison. We have the resulting upper bound on the contribution on good paths:

    q^(−2047−1022−1536) Σ_C E_{Ω,U} E_{H*} f(L_{R₀(U)}(X(H*)) + Φ_C(U)).

Here H* is a new independent field vector for the estimate. The expectation over Ω,U uses the **original** joint marginal. In particular the integration has not introduced a density for conditioning on values of Φ_C that might not have full rank, nor assumed independence of those values from the candidates. The two rank failures will be paid on the original experiment, not summed over candidates.

At fixed U the last summand is within the variation distance of L_{R₀(U)}(X(H*)) from uniform, uniformly in the added translation. On averaging, R₀(U) has the unconditional uniform law, since the setup is uniform prior to all readings. For two distinct H*, the difference of the two packed digit arrays contains a nonzero cell, by injectivity of the digit map and invertibility of packing. Each such cell difference is a unit of S by the short sign argument of ten.md. Consequently the probability of a collision on distinct arrays, over R₀, is exactly q⁻¹²⁸⁰. The bands are disjoint. The expected chi-square divergence from uniform is at most q^(1280−1536), so the expected variation is below 2⁻⁴⁰⁰⁰ by Cauchy. This argument uses the random tape marginal only after removing the good indicators. No uniformity of R₀ conditional on Ω is claimed.

## Earlier comparisons used only for rank failure probabilities

Use the root substitution in suffix.md with the B₀ correction supported on [640,1408) prior to the far-tail lift. With 768 big slots, the price in its Hankel argument is below 2⁻¹⁰⁰⁰⁰. The formal D₀ costs ≤511 scalar constraints. Thus on good leaves any change in [0,640) respecting D₀ there can be lifted through the root readings by first correcting T₀ and the setup part of aQuotient₀ in [1408,2560), then B₀ through [640,1408) with the same tail correction. In particular no such exterior change touches the ten setup bands. The marginal substitutions used in complete.md remain valid with its <2⁻¹⁸² allowance, since the replacement exterior bound is already stronger. The prefix and D₀ are jointly independent of T₀ under the weak lift, and B₀ is separately uniform after substitution. The actual root high quotient need not be independent and will be avoided in the rank calculation.

To evaluate test failures use the comparison of complete.md: T₁[65:110], A₁ and the late B₁ readings can be taken as independent uniforms after their good indicators are removed. The 4096 prospective union in that estimate only makes this fixed-proposal version easier. In addition D₁ can be replaced by an independent uniform formal reading **after** exposing F and the two early B₁ readings. Indeed use the interior opening argument of free.md on [132,218), with no need for any of its fixed-F hypotheses. There are at most 65 reduced ring constraints and now 1533 other scalar constraints (D₀ and two early B₁ maps). Their coefficients are independent of T₀ at the initial comparison: the early B₁ maps use just F, and F is fixed by the setup prefix and prescribed multipliers. The same raw.md interior estimate has cost 2·2⁻¹⁷⁸ for the exceptional part and <2·2⁻⁵⁷⁸ for the remaining rank test including densities. The new free D₁ **values** do not change the original D₁ direction map. All comparisons for failure estimates are after evaluating the actual rank at the corresponding leaf. For this statement retain only the first 32 big setup entries and F, D₀ and the early B₁ readings. Their joint marginal can be sampled by drawing the earlier prefix, computing those readings and forgetting the unused prefix coordinates. Do not retain all 256 big entries when replacing D₁. Under the initial comparison this marginal is independent of T₀ by the original free prefix and far-tail lift.

## First test

Use the direction sets of suffix.py for 109 and 108, removing big positions whose offset modulo 64 lies in [0,6) or [12,14). The first restriction preserves R₀, and the second avoids the consistency cells at offsets 192,…,223 within the complementary row. It leaves 84 and 188 slots, respectively. Only two or four bands occur; each adds at most 128 scalar equations for Φ_C, all complete reduced products of degree 128.

In the failure estimate vary precisely the raw T₀ word groups meeting the indicated slots in the tested row. These groups are internal by suffix.py. On the chosen directions all other coefficients are fixed under this variation once the previous auxiliary values are fixed. In detail:

* The D₁ map never uses the opening of the varying row or of 109 on these directions, by the original exclusions. Other rows of S₁ stay fixed there; the potentially T₀-dependent root high quotient is avoided by [129,141).
* F and the early B₁ maps use fixed rows and the original initial prefix marginal. In the case of 109 only its first half is used. For 108 the earlier 109 multiplier is fixed on the chosen directions.
* In Φ_C, the complement from product 109, A₁, the late B₁ values and D₁ values are fixed by the independent substitutions. The other B₁ values and compression prefix come from the earlier marginal. The consistency cells were excluded. This exhausts the suffix list.

For 109 impose F and the scalar constraints d=2044+2·128=2300. The two-sign test on the 84 big slots has one-sign rank ≥19·1024−d and two-sign rank ≥19·2048−d. At two bits per pivot this leaves >1500 bits after the respective dual counts, and the exact first surplus is 1544 bits, enough also for the union and density.

For 108 impose the 66 earlier ring equations (F and 109) and d=2044+4·128=2556. Test this product and the whole actual A₁ jointly by the anchor identity of suffix.md. It is valid without observing the other raw products. In the dual, the terms from every row other than 108 are fixed coefficients on these directions by the preceding variation argument. The Hankel matrix for the two tested readings therefore has the same form as before. At rank r<64 use complete.md with c=128 and sixteen rotations, since all scalar constraints are complete formal sums or complete reduced products of widths divisible by 128. Thus the equation rank is at least 122r−floor(2556r/128). At larger r use 122r−2556. At most 21r top pivots suffice. The same projective counts give cost <2⁻¹⁹⁶ after density. This proves the first test with the claimed charges.

## Second test

Restrict to [80,216) except the first six slots of each band. There are n=124 slots. Preserve 110 reduced ring products, D₀,D₁, both early B₁ readings and the full formal product with z₁ as in complete.md, with 6139 scalar equations in addition to the ring products. The three bands represented add ≤384 scalar equations for Φ_C. For these rank estimates all multipliers in the two late B₁ slices in this range are independent raw digit grids after the usual density charge. In particular the fixed W used in Φ_C is from product 109, whereas the fresh multipliers being tested use at most product 108, as in suffix.md. No conditioning on the actual late B₁ values has been used to infer their freshness: use their prior independent substitution. The kernel does not depend on the tested multipliers.

Use the **joint** Hankel rank r of the two-slice concatenation, with common homogeneous kernel divisor G as in rank/tile.md. The number of nonzero projective dual pairs is at most 4·2^(32(3r−1)) when r<256 and 4·2^(32(1022−1)) at full rank. The scalar rank lower bounds are

    112r−floor(6523r/128)          if r<64,
    112r−floor(6139r/256)−384    if 64≤r<128,
    112r−6523                    otherwise.

The last two follow directly by ignoring the new Φ equations until the end in complete.md. For the first, intersect the indicated direction kernel with a second copy pulled back by S, multiplication by X¹²⁸ in every big ring. These shifts preserve the reduced big equations. The intersection has dimension at least 14·2048−2·6523. Shortening at width 128 is valid because all affected small equations are either full formal sums or whole reduced products, including the pulled-back ones. The two tests of the degree-256 chunk remainders modulo G, on u and Su, together detect all the 128-chunk remainders. Indeed if one chunk is aᵢ+X¹²⁸bᵢ, its shifted counterpart is bᵢ₋₁+X¹²⁸aᵢ, with the negative wrap at i=0. Vanishing of both modulo the finite part of G implies bᵢ₋₁=X²⁵⁶bᵢ there, giving (1+X²⁰⁴⁸)bᵢ=0. Coprimality forces every bᵢ and then aᵢ to vanish there. The conditions at infinity read the top positions of bᵢ and aᵢ respectively. This proves the detection assertion. Each test on this intersection has rank at most the rank of the original 256-chunk test on the unshortened direction kernel, since both u and Su belong to it. Divide the joint lower bound by two, proving the first estimate. The number 64 here is the smallest CRT degree of the reduced products.

At four bits per pivot the minimum net exponent before the projective factor four is 184. Summing and paying the density costs <2⁻¹⁸⁰. Combining all test prices and the final collision estimate gives the advertised result. This is a marginal calculation prior to L1 selection. It makes no assertion of joint independence with other T₂ rows or the whole setup.
