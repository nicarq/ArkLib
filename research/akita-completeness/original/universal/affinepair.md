# All seven image groups assuming only T onto beyond 639

Fix the request, ordinary query and returned root proposal. Suppose the native map T is onto on big slots [640,2560). The [seven separate marginals](together.md) hold with **joint price below 2⁻¹⁷³**. This deletes the last chunk hypothesis of [dshift](dshift.md) from both of its image conclusions. Use [plainhigh](plainhigh.md) for the simultaneous 126 readings and for the remaining marginal arguments. No statement here needs the [joint 45-reading replacement with the L1 suffix retained](complete.md). That replacement can fail even under the present hypothesis by [lowcarry](lowcarry.md).

It suffices to supply the two low pairs of row 29, each with the other low readings of its group retained exactly as in [group29](group29.md). Their combined bounded-test error is below 2⁻¹⁷⁵ before the single-proposal multiplier. This is a written comparison, with arithmetic and layout checked by [affinepair.py](affinepair.py). Run the checks for plainhigh, group29, [formal270](formal270.md), [clipped16](clipped16.md) and [upper29](upper29.md) too. The ordinary norm cutoff, the opening and phase estimates outside these image comparisons and inputs failing the T assumption remain separate.

## The readings used in the comparison

Use the [original fold](../StockFold.lean), a single prospective L1 proposal and the fresh L1 point. Evaluate all readings even off passage. Fix group k=0 or 1 and bands B={2k,2k+1}. Write P for the other low outputs in the group, with 10 or 12 degree-128 readings as in group29. Use q=2³²−99. All ranks below are scalar unless specified otherwise. In a formal product omit its padded final zero.

Observe the actual root readings T,D,A,B₀ with both root compression layers in their true order. This determines X₁. Observe the first two big setup slots, the 109 products T₁[0:109], formal D₁, and the first three formal B₁ slices. Number the slices 0 through 3 and write L for the still unobserved last slice. The observed products determine all the multipliers for P. Observe P too, together with any group openings 12 and 13 on the high bands still retained in step 2 of together. These additional readings have multipliers determined before the L1 observations and stay in the test along with P. In what follows a test of P can always depend on these retained high openings too. Additionally hold the setup positions R consisting of

* [216,224),
* offsets 4,…,11, 14,…,21 and 25 on both bands in B.

All these observations are affine on the successive leaves. Put H=T₁[109], V=A₁ and write L=G+W(digits(H)). In fact slice 3 starts at product 82. The last product thus uses positions [216,224), so W is linear on the digits with coefficients known from R, and G is linear on setup with known multipliers from products 82,…,108. Both H and V are affine on the current leaf.

For each candidate reduction b of L, observe the first two L1 formal compression products J_b using this reduction, the earlier three reductions and the D₁ reduction. These and the first two setup slots determine the second layer. With this candidate the only variable cells in the row-29 multiplier are the complete H, the 2047 words V, and the 255 words of the upper part of L. Their digit blocks start at big offsets 4,14,25 respectively. In particular the first four big slots from the last half of T₁[108] are already known. Observe Φ_b, the pair of complementary products from all the other cells. This is a linear observation on the candidate leaf. The actual pair on reduction b is Φ_b plus the two evaluations against R of the three indicated digit arrays. This step and the observations use no independent copy of the setup.

At the true b test two properties on this leaf, **before** imposing equality with b.

1. The affine image of (H,V) has codimension at most 199 in 4095 words.
2. On its kernel the duals annihilating G form a space Λ of dimension at most 18. Every element has Hankel rank at most 18.

The rank argument later gives an upper bound on the cost of failing these tests. First consider the comparison on success.

## An affine comparison with a digit-dependent last slice

Expand a test in [0,1] by summing over b with equality indicators. For each candidate use its own unconditioned affine observation tree above. On a good leaf, conditional on (H,V), G is uniform on a translate of the annihilator of Λ. A representative of the translate is affine in (H,V), by choosing a linear section of the image. Write ℓ for this representative. Relative to a free 511-word L, the conditional density is exactly

    Σ_{λ∈Λ} exp(2πi λ·(L−ℓ(H,V)−W(digits(H)))/q).

There is no bound on the pointwise size of this density used by itself. Sum only over L of reduction b. In the free sum this gives weight q⁻²⁵⁶ times a free uniform upper part, since upper and reduced words are linear coordinates.

Let ξ be a nonzero character of the output pair. For this candidate and leaf, consider its expectation multiplied by the equality indicator, with the common q⁻²⁵⁶ taken out. The summand for λ is the expectation of a digit phase on the 4350 words of H,V and the free upper part of L, up to constants and affine modulation. Its digit frequencies are the usual ξ evaluations on R, except for a translation on the H frequencies by −Wᵀλ. In particular this translation depends only on [216,224) and λ. The source has codimension ≤199. By the affine estimate of upper29 its squared modulus is at most

    t⁻³⁹⁸ ∏ᵢ max(fᵢ²,t),       t=22/240,

where fᵢ is the [one-word Fourier supremum](clipped16.md) at the indicated frequencies. Cauchy costs at most q¹⁸ on the sum of these squares. Enlarge the sum to all 511-coordinate duals of Hankel rank ≤18, at most 4q³⁶ including zero by [tile](../rank/tile.md). The result now depends only on the setup keys. Drop the indicators before averaging this upper bound over the original uniform tape.

The keys at offsets 4,…,11 are disjoint from [216,224) and the other two hash key sets. Thus one can integrate the H factors first at fixed remaining keys and fixed λ. If both small signs occur among the character components, all eight frequencies per word are independent uniform field scalars as in upper29, unchanged by the translation. With only one active sign, the groups of size at most two still have uniform individual eight-frequency marginals, even under these fixed translations. Use Cauchy on each pair exactly as in upper29. The remaining V and upper keys have their ordinary joint uniform law on disjoint positions. This order accounts for the possible overlap of offset 25 in band 3 with [216,224).

With C(t) and A* the clipped estimate and fourth-moment constant of upper29, the sum of squared bounds over all nonzero ξ after averaging costs at most

    4q⁵⁴ t⁻³⁹⁸ [ 2⁸¹⁹² C(t)⁴³⁵⁰ + 2·2⁴⁰⁹⁶ (A*+t²)²¹⁷⁵ ] < 2⁻³⁸⁸.

The zero-frequency term is kept as its **actual** mass. Parseval and Cauchy therefore give error below 2⁻¹⁹⁴ against a uniform pair with that same mass, after averaging over the candidate trees and using Σ_b q⁻²⁵⁶=1. Indeed for each leaf the variation from its mass times uniform is bounded by one half the square root of the sum of squared nonzero characteristic coefficients, including the common q⁻²⁵⁶ in the unsquared coefficients. The good indicator is constant on the leaf for this candidate. Summing the actual masses with a function of P alone returns the original retained P law restricted to success. This argument neither normalizes on a rare candidate nor asserts that G is free.

## Earlier laws for testing rank

A change within [0,256) is corrected for T by a fixed section through [640,2560). Preserving D,A costs 2558 arbitrary scalar equations. Use the high B₀ correction of [nofar](nofar.md) as in plainhigh when the remaining high openings must be preserved on the original path. Specifically the restoration on [256,640), followed by the exterior T correction, makes no net change to the retained high openings and does not touch the low slots. The test for this restoration is fixed by the earlier T and request. Count its 2⁻²¹⁰ failure cost even in this separate low-pair estimate. For the probabilities of other rank failures and the Fourier bound, drop its indicator and forget these openings. The first part of [near](near.md) restores B₀ outside [0,256), at exception below 2⁻¹²⁹⁰, and supplies its independent earlier substitution at fixed first 256 slots,T,D,A.

In the rank **probabilities** keep the first 32 big slots, the fixed-map products F=T₁[0:65], the two early B₁ values and D₁. The preliminary T₁ argument of plainhigh still works through these extra three formal readings. Add 1533 scalar conditions, giving 4091. The windows omit the opening pairs of 109 and the varied row. The early B₁ direction maps use F, and all other earlier conditions on those windows are fixed in the same variation. The minimum surplus is over 10000 bits. Thus all 45 late T₁ products can be taken independent uniform at this step, with no V or other late B₁ value retained.

Three further rank bounds are needed. In each formal reading, ruling out annihilators of rank ≥r gives codimension at most r−1 by the [Wronskian argument](formal270.md). The dual count through Hankel rank h is ≤4q^(2h). Apply the two-sign rank estimate of [suffix](suffix.md) before subtracting the full scalar losses.

* To test D₁ after the early readings but before the late T₁ products, use [132,218) as in [row29](row29.md). Its 86 positions are interior openings. Charge the same 2·2⁻¹⁷⁸ for the opening comparison. The direction constraints here use only the fixed F and early B₁ maps and pulled-back D,A. At rank h≥24 the surplus on the four-bit grid is at least 4(8·21h−3580)−64h≥272. Thus the formal D₁ density relative to a free reading costs at most q²³ in later failure estimates.
* Test formal slice 2 after all T₁, using [80,216) with its independent products 65,…,81. At h≥22 the surplus is at least 4(8·26h−4091)−64h≥532. The density costs at most q²¹.
* Test the reduction of slice 3 after slice 2 on the same window. The tested products 92,…,108 are disjoint from the preceding slice. The smallest nonzero rank is 128. An extra 511 equations from slice 2 leave surplus over 70000 bits. Thus this reduction can be substituted freely.

These replacements are used in reverse order on the actual earlier marginals. Errors are charged once on the bounded events before paying densities on the remaining tests. For the H,V tests take the two densities together at q⁴⁴ and use the earlier P₀ independent of T to supply F and the early B₁ readings. For the G test retain D₁ with its actual earlier observations and pay only q²¹. All required compression **values** can be computed on this probability marginal from the first 32 setup positions and the readings. In the actual direction tests only the first two positions, R and the specified affine readings are held.

## Projecting directions onto selected slots

Let E⊆[2,256) avoid R, and C⊆E. For p reduced big equations on E, if their restriction to E minus C has rank at least l on both big signs, the kernel projects onto at least

    m = |C|−p+l

free sign positions in C on each sign, by elimination. These positions can differ on the two signs. Thus applying the same rank-h scalar map separately on the C positions gives rank ≥mh, by the two-sign argument of suffix. Subtract additional scalar constraints afterwards.

Use l as in extras in the checker. Choose l distinct columns of E minus C and l previously constrained raw rows of T₁ so that the whole square of multiplier slots belongs to the raw strip. Its sign determinant is nonzero except with price ≤2·2⁻⁴⁰⁹⁶ per leading minor per sign. Indeed at the first singular step fix every raw digit except the new diagonal big slot. The previous minor makes its projected sign value prescribed. A projected sign determines the entire short slot by the [paired coefficient calculation](disjoint.md). The usual two-bit pivot count on the 2048 letters includes boundary tops. This is a count on the marginal T grid, including when a word has digits outside the varying slot. These auxiliary rank tests require no substitutions of D₁ or the late slices.

For the two low groups the total extra scalar cost, besides the reduced T₁ equations, is

    d = 2558 + 3·511 + 511 + 4·255 + 128(|P|+2) = 7158 or 7414.

This includes formal D₁ and three B₁ slices, the two first compression products at each of two levels, P and Φ_b. The second compression layers use only the first two slots given the preceding readings.

## Rank of H and V

Use the sets E,C of anchor in the checker for t=109 and 92. Start with [4,254) minus R. Remove the A,D-sensitive columns of [dshift](dshift.md), the two D₁ addresses for t and 109, the consistency offsets 12,13 on B and, when present, the opening of 109 in row 15. Also remove from E every position where a response in P reads a D-sensitive column. All these responses avoid A. Use C for the tested multiplier positions. Remove from C any big slot whose underlying eleven-plane group meets a response source column in P in that same X₁ row. At t=109 also restrict C to its raw half.

Vary only the raw letters of t at C on the earlier grid. All other digits can be held fixed for counting. In particular, the test at 92 holds the T₁[92] **value** by the earlier substitution when needed in a coefficient, and its **map** is the one equation handled by transposition below. On E the other ring equations, the D₁ and earlier B₁ direction constraints and P are fixed. In row 15 the varied t=92 is before the openings 96,…,109. The root D-side compression directions miss E. Compression values used in Φ_b are determined by the substituted readings and prefix, and the consistency part has been excluded. The only possibly changing part of the response z₁ on E in the test at 92 is the direct contribution of that donor on C. All these facts concern the variation in counting rank failures, not actual increments on a fixed leaf.

For H take p=109. The two groups have (|C|,l,m)=(80,43,14) and (100,43,34). Use separate pure-sign tests as in [packet](packet.md). A nonzero functional imposes at least 1024m−d projected pivots, each specifying two short letters with at most 256m tops altogether. After the q¹⁰²⁴ count and q⁴⁴ density the minimum surplus is 1717 bits. Thus H is onto.

For V with H also preserved use t=92. Impose the 109 other reduced equations first. Now (|C|,l,m)=(153,23,67) and (150,38,79). A dual ν annihilating V after imposing product 92 extends by some reduced dual on that product. By [the anchor transposition](group29.md), its dependence on the varied letters is through a Hankel sequence

    h·L′ = θ·red(L′) − ν·upper(L′)

for an unrestricted θ, composed with multiplication of the letters by the unit expanded mask. The contribution from the upper of the mask times the reduced product is absorbed into θ. The pair θ,ν is uniquely encoded by h. The other terms at these directions are fixed. For rank r of h the resulting equations have rank at least mr−d. Use the same r spanning columns in every slot as in complete. At most 15r can be tops. Hence for r≥200 the surplus after the dual count and density is at least

    floor((8(mr−d)−30r)/3)−64r−32·44 ≥437.

The space of all h giving such a relation is linear, allowing the dual on product 92 to vary. By formal270 its dimension is at most 199 after this exclusion. Projection to ν can only decrease the dimension. Together with the H test this proves the first required rank property.

## Annihilators of G

Impose all 110 products and add 2047 scalar conditions for V. Use E=[2,256) minus R. Start C at E intersected with [2,148). These positions see products at or after 82 and before the start of row 28. In group zero only, also use

    148+j for j in [20,40) ∪ {60,61},

removing 128+j and 192+j from E for each such j. This is the key overlap calculation. A slot c of the last B₁ multiplier reads exactly the digits present at big offset c−148 in row 28, continuing backwards into earlier rows for c<148. The only late raw row in P is 28. Its two band addresses for each newly used offset are precisely the two positions removed. The selected cells never reach row 29. Thus varying the T₁ digits feeding C changes no P coefficient on E and no Φ_b coefficient. Slice 2 ends before these T₁ products. The direction map of V uses z₁ and the maps of T₁, all fixed in this variation.

Use all available interior rows for extras, allowing row 65 as well since the auxiliary columns here start at 148 or later. The two groups have (|C|,l,m)=(134,42,66) and (132,44,66). Each big slot gives eight width-256 chunks for the Hankel test. At rank r≥19 the surplus on independent T₁ digits is at least

    4(8·66r−d−2047)−64r−21·32 ≥396.

This proves the second required property, including the dimension by formal270.

## Accounting

All estimates refer to one prospective proposal and the actual L1 point. The integer checker allows 2⁴⁰ copies of the smallest enumerated margin 2⁻²⁷² per pair, covering the rank sums, determinant and sign tests and grid factors. The opening and root exceptions and Fourier error are separate. The two errors total below 2⁻¹⁷⁵. Use them as in group29, after the simultaneous high release and before removing the remaining low readings. The single-proposal comparison and the common submeasure construction of together with the plainhigh price give the stated result.
