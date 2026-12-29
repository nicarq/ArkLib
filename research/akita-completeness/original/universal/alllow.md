# Separate half comparisons on all 24 low images

Fix an arbitrary input, query and returned root proposal in the original experiment of [innovate](innovate.md). Before subsequent stopping, each half of each T₂ image on rows 23…28 and bands 0…3 has a separate uniform upper comparison, retaining structural zeros. The halves here are the first and last 64 scalar words. All 48 comparisons hold after deleting common mass below 2⁻¹⁴⁹, including the energy cutoffs below. The statement uses one shared setup and imposes no rank hypothesis on the request. It makes no joint uniformity claim, even for the two halves of one image.

This removes the last five low images left by [adjacent](adjacent.md). Together with [grouped](grouped.md) and [innovate](innovate.md) this covers every raw image on rows 16…28 for separate energy bounds. The joint fresh score tail remains open.

Run [alllow.py](alllow.py) with universal on PYTHONPATH. It compiles [alllow.cpp](alllow.cpp). Use the prerequisites of [opposite](opposite.md), including [shiftcalc](shiftcalc.md), [twohalf](twohalf.md) and [modulation](modulation.md).

## Setup and earlier comparisons

Use P,T,G,Y,R,S and the two big signs of [spanrun](spanrun.md). Here q=2³²−99, ι²=−1, and each big sign field has degree 1024. P is the first 256 big setup slots. T consists of the native readings supplying the nine X₁ rows R. S stacks the G native equations on the whole tape and R padded outside P. The nine products Y supply one visible half at each endpoint E={0,8} and both halves in the middle. In one low band B of 64 big slots, the keys for a visible half occupy four consecutive slots. Put O=P∖B.

Write Qₛ for the native rank on G and Q₀ₛ for that on packets met in O, both using the entire tape. For each sign s write

    Lₛ = attainable Y directions through T,           tₛ = dim Lₛ,
    L′ₛ = attainable Y directions through T and B,    rₛ = dim L′ₛ,
    Nₛ = rank of Sₛ off B,                          zₛ = max(0,maxᵤ Q₀ᵤ − Nₛ),
    k = maxᵤ(Qᵤ−Q₀ᵤ),                              dₛ = Qₛ + tₛ − Nₛ ≤ tₛ + k + zₛ.

Use ηₛ(I) and η′ₛ(I) for the dimensions supported on I in these two spaces. Put x=t₊, y=t₋, e=minₛ ηₛ(E), h=x+y−e. These tests depend only on T before reading Y.

Take the previous comparisons whenever available. In particular row 23 is settled by [opposite](opposite.md). Retain the structural and single-edge cases there. In the remaining cases tₛ≥1 on each sign. If both zₛ vanish apply [blocked](blocked.md). If L′ₛ has a coordinate axis use [axis](axis.md). If η′ₛ(E)>0 on both signs use [twohalf](twohalf.md). This last case includes rₛ+e−tₛ>0 on both signs.

As in [opposite](opposite.md), let aₛ be the indicator of any axis in Lₛ. When aₛ=1, use [digitline](digitline.md) and [blocked](blocked.md) to freeze also the keys of all free products for the scan of B. Outside the earlier comparisons, the augmented system has no axis, attainable rank at most tₛ−aₛ, and mark count d′ₛ between dₛ and dₛ+aₛ. If aₛ=0 use the original system. Always use the original S for the exterior and its L′ₛ. We have rₛ≤tₛ−aₛ.

## Two directions sharing one product

Suppose two directions of L′ₛ have supports meeting in just one product i. In the absence of an axis they are independent. Scale their entries at i to one and, with T,B fixed, hold an affine complement of these two directions in the variations of Y. For a nontrivial character of the requested output half, the average is of the form

    E_{u,v} f(u+v) g(u) j(v)

over independent uniform big field elements u,v. All phases have modulus one. Only product i contributes to f. Fourier inversion followed by Cauchy and Parseval on the other two functions bounds this by the largest absolute normalized Fourier coefficient of f.

For a middle product, [modulation](modulation.md) bounds the mean square of this maximum by 2^(−4096−460). Indeed its majorant is uniform over every scalar modulation and every offset between the two visible halves. For an endpoint use the one-half supremum in [blocked](blocked.md). Its mean square is at most

    (q ρ⁴ c⁸)⁵¹²,     ρ=2³²/q,     c=Σ_{|i|<16}(16−|i|)²/16⁴.

In both cases the majorant uses only the slots of product i. Drop the branch indicators before taking its expectation on their original marginal. Parseval on q⁶⁴ characters and Cauchy give mean variation below 2⁻¹⁶⁸ for each prescribed sign, index and output half. There is no enumeration of possible directions.

On the remaining branches every subset I obeys

    2η′ₛ(I) ≤ |I|.

Here is a proof. Take a minimal violating I with supported subspace V of dimension v. The case v=1 gives an axis. Removing any i drops dimension by at most one, so |I|=2v−1 and the subspace V₀ vanishing at i has dimension v−1. On J=I∖{i}, the coordinate functionals on V₀ satisfy |A|≤2 rank(A) for every A⊆J, by minimality applied to J∖A.

These functionals partition into two bases. To see this, maximize the total size of two disjoint independent lists. If an entry is uncovered, let D be all entries that can become uncovered by successive exchanges replacing one list entry by an uncovered entry while preserving independence. In every reachable pair each uncovered entry belongs to both spans by maximality. In its expansion in either list each nonzero coefficient gives an exchange, so only entries of D occur. The span of each list's entries in D is therefore invariant under exchanges. Both original lists span D using their entries in D. Counting the two disjoint bases of D and an uncovered entry contradicts |D|≤2 rank(D).

Take the two solutions in V with coordinate i equal to one and vanishing respectively on these two bases. They have supports meeting in just i, as excluded. This proves the inequality, in particular rₛ≤4.

## No extra loss at the wrap

Use the forward cyclic scan of O immediately following B in [oneoutside](oneoutside.md), with all columns outside P first. Mark every column increasing the rank on tested sign s. Split at the wrap from 255 to zero into ordinary intervals. If there is a second interval, on either native sign its new packet rank gain costs at most its number of marks.

Indeed if all its columns are marked the packet count suffices. At the first unmarked column c, numbered from zero in this interval, use the run argument of [spanrun](spanrun.md) with the packets of the first interval already available. A basis on the complement of B now has size rₛ. Through c the gain is at most f+η′ₛ(I), where f counts new packets finished strictly before c and I indexes the remaining new packets at c. By the previous inequality use f+⌊|I|/2⌋. The check in check_wrap gives at most c except for two cases below. Later additions each meet at most one new packet. A native gain forces a mark by the single-slot prediction in [innovate](innovate.md), since L′ₛ has no axis.

* At c=0 the exceptional pair consists of the first slot of one packet and a slot containing a top octal digit of another. Hold only earlier packets. The projected slot pair which puts the column in the earlier span lies in a known affine space. Its direction contains no axis on the branch under consideration, since such an axis would belong to L′ₛ. Abstain otherwise. Each of the two entries thus determines the other. If the first packet gains native rank on either sign, its first slot has maximal atom at most (ρ/8⁸)²⁵⁶. Indeed its eight lower octal digits read 256 uniform scalar words, using one free big sign and the centered 32-bit grid. The other slot has at most (5·8⁷)²⁵⁶ values because one plane is a top digit. A projected short slot determines the whole slot. Thus success costs at most (5ρ/8)²⁵⁶<2⁻¹⁷³ with arbitrary dependence. If the first packet gains on neither sign it is fixed, and a gain in the other packet requires a single-slot prediction.
* The only other case is row 28 at c=1. At column zero the new entries are A[10] on row 0 and D[0] on row 4, with brackets indexing packet slots. Column one has C[0] on row 0 and D[1] on row 4. Omit row 0 and express column one by column zero and the earlier columns. Choose coefficients deterministically using the first interval's packets and D. If no expression exists, column one is marked. Otherwise on the unmarked branch the expression holds also on row 0 by absence of an axis. Thus C[0]=a A[10]+b with known a,b. If C gains over the first packets and D, count the possible A[10] as above. Otherwise C is determined by that list. For a total gain of at least two on a native sign, A must then gain over the same list. If a is nonzero predict A[10]. If a=0 the column is in the earlier span without column zero. Apply the preceding two-entry argument directly to C[0] and D[1], which includes a top digit. In this last argument hold just the first interval's packets.

All span and prediction tests use prescribed lists and drop the rank-event indicators after their implications. Thus these costs are on the prior.

## A small window when the exterior deficit is two

Fix a tested sign s. By [oneoutside](oneoutside.md) we may take zₛ=0 when rₛ≤1. Suppose zₛ≥2. On the native sign realizing max Q₀, every nonempty interval J in the first interval satisfies

    native rank of packets met on J ≥ rank Sₛ on (off P) ∪ J + zₛ.

Indeed the second interval incurs no extra loss. Expand J in either direction to the whole first interval. Each step meets at most one new packet and any native rank increase forces a mark as above.

Use the nested windows of check_first, starting at one fixed offset for both signs. Write ℓ for the length and m for the number of packets. By the first length with m≤ℓ+1, the S columns modulo those outside P must have failed full rank. At their first failure they have rank ℓ−1 modulo those outside P. Let K be the kernel on these ℓ columns of the native equations modulo the native columns outside P. Then

    Vₛ = Rₛ(K) ⊆ L′ₛ,     vₛ = dim Vₛ = dim K−1 ≤ 4.

Here R is restricted to the window, since off P its entries vanish.

On **either** native sign the rank of packets in this window is at most m−9+vₛ. Otherwise a native basis omits fewer than 9−vₛ packets. Each omission spoils at most one row, leaving at least vₛ+1 complete independent rows. The local kernel test of [outsidedefect](outsidedefect.md) forces rank vₛ+1 on K. Explicitly, take those rows successively. Use the preceding rows to choose a nonzero kernel vector killed by them. In the new row choose a packet meeting a nonzero coordinate, and observe the other packets of the row. Vanishing on the vector now predicts a nontrivial slot combination of the chosen packet, at cost below 2⁻¹⁸⁷ by [shiftcalc](shiftcalc.md). Sum over possible packet choices. No row has fixed entries on these windows.

But on the maximizing sign the rank is at least ℓ−1+zₛ. The checker gives m−9+vₛ≤ℓ+1 for 0≤vₛ≤min(4,ℓ−1). Therefore zₛ≤2. Equality requires one of

    vₛ=3,   ℓ=4,    both native ranks ≤5,
    vₛ=4,   ℓ≤12,   both native ranks ≤13.

In particular zₛ≤min(2,max(0,rₛ−1)). The vₛ=3 and vₛ=4 windows are nested across signs because the starting offset is common.

## Two exterior deficits of two

Suppose both zₛ equal two. Let H be the packets touching the larger window and let v=v₊+v₋. Both native ranks of H are at most p, where p=5 for v=6 and p=13 for v≥7. In applying this test, decide the first deficient lengths by the windows alone. All window ranks, kernels and Vₛ up to those lengths are functions of T₀[H] and the fixed native matrix.

With T,B fixed, take variations in V₊ and V₋ and hold an affine complement. Their image on the 16·1024 visible scalar words has dimension 1024v. Indeed a vector in the kernel must vanish on the seven middle products in both signs. If both signs admit an endpoint-only direction through B, [twohalf](twohalf.md) applies already. On a single sign the projection to a visible endpoint half is injective. Thus the scalar orthogonal space W has dimension 1024(16−v), and depends only on T₀[H].

Fix a nonzero character of the selected output half. Both small signs are active by [opposite](opposite.md). Write Fᵢ(a) for the normalized one-word transform of its radix-16 digit phase, as in [twohalf](twohalf.md). The absolute conditional coefficient is bounded independently of the affine translation by

    Σ_{w∈W} ∏ᵢ |Fᵢ(wᵢ)|.

For averaging this upper bound hold only T₀[H]. On one big sign at least 64−p slots of B are jointly free, since H imposes at most p equations on the whole tape. Fix the opposite sign and take such a deterministic coordinate set. Drop the 256 factors per omitted slot by bounding each by one. On each retained slot, the ordinary multiplication pairing followed by transpose packing is invertible on each plane of 256 words, since both small signs are active. The same operation acts on every plane. Consequently for each word the first four coefficients are independent uniforms and the last four are their respective translates after multiplication by ±ι. The free quadruples are independent across words and slots.

Use the positive majorant of [twohalf](twohalf.md) with sample size 6000,

    |Fᵢ(a)| ≤ ρ ∏_{j=0}^7 P((ξᵢⱼ−16ʲa)/q) + 99/q.

Here P is the expected absolute sample mean of independent signs with mean the real centered 16-term exponential average. Its degree is at most 45000. The two frequencies in a paired expectation must separately vanish since 2·45000²<q. This holds with arbitrary shifts. Thus the majorant has the expectation for eight independent uniform coefficients. The rational interval calculation word_cost uses 65536 intervals, the midpoint sine bounds and derivative allowance of twohalf, and P²≤D²+1/6000 there. It bounds the mean word cost by u<2^(−22.8).

Dropping indicators only after fixing the window data and taking the positive majorant gives a mean variation bound at most

    q^(64+1024(16−v)) u^(256(64−p)) < 2⁻⁵⁰⁰.

This uses the sum of absolute character bounds, without squaring. There are at most nine larger lengths 4…12 to charge. In particular this argument never takes the setup band to be uniform given the entire T.

## The last rank profiles

Use the half-output affine comparison of [opposite](opposite.md) whenever either dₛ<4h. Apply its following restricted form too. For I containing E hold the products off I at fixed T and let Cᵢ denote the key positions for the products in I. The remaining visible scalar rank is at least 1024h(I) where

    h(I) = η₊(I) + η₋(I) − e.

Indeed only endpoint-only directions on both signs can cancel on the visible words. For a fixed nonzero half character, differences of possible failure pullbacks are supported on Cᵢ. Use the [spanrun](spanrun.md) restricted count. If deleting Cᵢ loses dₛ(Cᵢ)<4h(I) on either sign, at most 2^(8192 dₛ(Cᵢ)) multiplier arrays are possible against a maximal atom q^(−1024h(I)). The opposite big sign can be used for the pullback when the pairing exchanges signs. Even summing over q⁶⁴ characters costs below 2⁻²⁰⁰⁰. Absent this comparison any scan must have at least 4h(I) marks in Cᵢ, also with the augmented equations since every original mark remains marked. In particular e=2 forces all eight endpoint keys to be marked.

Use the run recurrence of [spanrun](spanrun.md) on B in both orientations. For each fixed row basis A sum over runs the number of finished packets and the bound on supported dimension for the live row set J. The latter is |A∩J|, reduced by one for nonempty J⊆A by absence of axes. A smaller basis may be extended to size tₛ−aₛ for this upper bound. For e=1 and aₛ=0 take a middle basis of size tₛ−1 extended by row 0. Row 8 can replace row 0. Thus also reduce by one when 0∈J and 8∉J, taking only one reduction if both rules apply.

The C++ table maximizes over run partitions with exactly d′ marks, then bases. In candidates take the smaller of the two orientation bounds for k, the lower bounds

    d′ ≥ 4h,     k ≥ max(0,d′−aₛ−tₛ−zₛ,4h−tₛ−zₛ),

and the bounds on rₛ and zₛ above. The two signs must have the same k. Excluding the earlier comparisons leaves only x=y=2 or 3, e=1, no axes, and k=10 or 11 at rank two or k=16 at rank three.

For each surviving profile, final_cases tests every middle basis separately using each sign's upper mark count tₛ+zₛ+k. Every feasible basis must include row 4. Removing row 4 therefore drops the middle rank by one on each sign. Hence ηₛ(E∪{4})=2 on both signs and h(E∪{4})=3. The restricted count forces at least 12 marks in [0,4), [28,36), [60,64) together. Repeat the same run recurrence counting also the marks outside these positions, at most tₛ+zₛ+k−12. Every basis now gives a bound strictly below k. This rules out the last profiles.

## Common cost and use

The new prediction tests use fewer than 2²⁶ choices at 2⁻¹⁸⁷ each. In the window test the list of rows can be fixed in basis order, with at most six packets per row. In the wrap test enumerate all 512 bases and the possible 128 terminators. Single-slot predictions have the stronger cost of [innovate](innovate.md). Allowing 128 two-entry wrap costs, 40·18 split-support estimates, 40·9 window estimates and 80 restricted affine estimates gives less than 2⁻¹⁵⁷ of new exclusions. All the older individual tests used above are covered by twice the budget of opposite, one for each output half. Trim the marginal excesses and lift to the common experiment as in [residue29](residue29.md), before later stopping indicators.

Include the 255 subset caps of [sorttile](sorttile.md) and the additional vector test of [vectorprice](vectorprice.md) on all 48 halves. The late cost is bounded by

    2·2⁻¹⁵¹ + 2⁻¹⁵⁷ + 48·256·ρ⁶⁴·2⁻¹⁶⁶ < 2⁻¹⁴⁹.

With the fourth-image and high-pair costs of vectorprice the auxiliary total is below .004838·2⁻¹³⁶. The extra 160 response halves of [halfbands](halfbands.md), where eligible, still fit .005·2⁻¹³⁶.

Thus the secondary positions of vectorprice may include any subset of these 24 fixed images. Using all of them gives V₁₈₂ and W₁₅₀, requiring 118 and 150 actual image values respectively with their original response hypotheses. With the eight other rows fully eligible as in [positions](positions.md), A can use 70 actual image values. All these alternatives use the same primary tests as before. On the complementary histories their deterministic price implications are unchanged. Erasing more images may increase the prices, so these alternatives can coexist with retaining some images. The remaining sufficient hypothesis is the same .975·2⁻¹³⁶ bound on fresh success with every chosen score above 39/40. This argument supplies no bound on that joint tail.

In [Stock.third_of_scores](../DrawLaw.lean) take the exclusion to be the **actual union of cap violations**. Proportional trimming bounds the mass of this event. It does not define a Boolean indicator on the original draw. Use [the fresh transfer](../DrawLaw.lean) just once. The .992 factor there already accounts for first-passing selection.

Select `all_low` in [replay.py](../replay.py). The second check, [allscore.py](allscore.py), reuses the 255 subset prices, vector test and tile rules, and verifies deletion on a synthetic buffer. It does not estimate the probability of passing that score.

Over 142 saved histories, [the checker](allscore.py) using the original half prices gave the following diagnostic. Only the W column and the two V and A extrema are evaluated. A record passing the arithmetic test may lack a required rank comparison.

| Score | Maximum below | Histories at or below .975 |
|---|---:|---:|
| V182, favorable placement | .777969 | 142 |
| V182, worst placement | 1.016733 | 37 |
| W150 | .833322 | 142 |
| A230, favorable placement | 1.012906 | 44 |
| A230, worst placement | 1.237267 | 14 |

[The stronger singleton calculation](planeall.md) is separate.
