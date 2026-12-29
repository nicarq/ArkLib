# Both first compression uppers of X₂

Work in pairgap.md for N=2 and a fixed root proposal. Run python3 -B hy.py. Use separate affine comparisons for the two eight-cell groups at 752–759 and 760–767 in row 29, on the original fresh L1 experiment. Outside joint mass **below 0.000016** the first group Y has 127 uniform source words, and the second group H has at least 125. Each assertion is joint across the indicated source words of that group. Positions are chosen before reading those words. They refer to the output before decomposition and Stock.pack. Neither comparison holds the rest of X₂. Drop L1 admission for the costs.

Here Y uses the bits of the final nonzero reduced B₁ slice and H uses the reduced D₁ bits, per Stock.compression. Both formal products have degree at most 254, so upper index 127 vanishes. Write C for the full first root compression product, v for its reduction and V for the second root compression upper. These are the only setup-dependent root compression observations needed. Keep the first native reading T and setup exterior to all slots being varied. All slots varied below are below 1287, keeping B₀ fixed at fixed T. Keep masks and L1 endpoint as well. Once C,V are retained, X₁ and its opening E₁ are fixed.

## Correction prices

C uses the final two cells of each slot 0–31. In a set of slots let at most three be pivots to preserve T and one further big product with fixed short entries. Each sign needs at most two pivots. If there is a nonzero entry the corresponding column is nonzero on both signs and can be included in both bases, giving at most three in the union. Use a fixed linear section to correct both products on those pivots. For T alone one pivot suffices.

For each free slot one may use both final degree-128 cells. The corrected C maps are formal multiplication by their own binary cells plus linear translations from the pivot slots. If pivot choices depend only on T and the native coefficients, qone.md applies on the independent B₀ bit grid conditional on the pivot bits, at density η²⁵⁶, η=2³²/q, and the universal/initial.md exception. We use two results of that checker:

* On 16–31 preserving T,T₁, 26 free cells in groups 4,4,4,4,4,6 give C codimension ≤9 outside grid cost below 5.1·10⁻¹⁰. Here T₁ means the row-109 product with X₁ held fixed. Its coefficients on these slots are raw packets or zero, determined by T.
* On 4–31 preserving T, 54 free cells in six groups of four and six groups of five give codimension ≤1 outside grid cost below 7.2·10⁻⁷. With all native coefficients zero there, C is onto except at cost 2⁻¹²⁸+127·2⁻⁵⁵: charge a zero first form, otherwise a common projective root among its 127 labelled roots as in qone.md.

Thus after a proposed change elsewhere we can restore C by imposing at most the indicated codimension in extra linear constraints, provided the other retained products are already preserved. The corrections avoid slots 0,1 used by V. These subspaces can all be chosen from the fixed data prior to the bits of the tested product.

## Y

Observe C,V and T₁, then the final B₁ reduction. Slots 216–223 of B₁ are held fixed in the variation below. The T₁ marginal of pivot.md and reduced B₁ marginal of bands.md cost, beyond the initial exception,

    2·2²⁵⁶/q²⁵⁶ + q²⁵⁶·2⁸¹⁹²/q²⁰⁴⁸.

The B₁ rank comparison by varying 216–223 retains T, all other slots and T₁. In particular the other observations determining our test can be used before extending the B₁ reduction to the independent bit grid. No subsequent good indicator is required.

In slots 2–15 use T,T₁ pivots as above, leaving eleven whole slots. Restore C on 16–31 up to nine constraints. This preserves V automatically. Y reads only slots 0–15, at cells 6,7,14,15 of each. For a nonzero test on its upper indices 0–126 normalize the first nonzero coordinate at 127−r, with 1≤r≤127. There are q^(r−1) such tests. Its transpose on one free cell has rank r in the corresponding bit multiplier by the anti-diagonal calculation in vlaw.md. The 44 free multipliers are separate on the grid. Pivot corrections touch other multipliers only, and the C corrections do not touch Y. Restricting to the remaining setup directions can reduce the rank in the bit equations by at most nine. This gives grid cost Σ q^(r−1)2^(9−44r) before density η²⁵⁶.

## A boundary test for D₁

D₁ reads two big slots 218,219 with eight width-256 cells each. Write Pᵢⱼ for their digit multipliers, i=0,1 and j=0,…,7. For variations of these slots alone retaining T, at least one reduced D₁ word among 254,255 is uniform except at the following price.

Let Wᵢᵏ denote the setup pullback of reduced coefficient k on slot i, in ordinary dot-product coordinates viewed as a big polynomial. For k=255 each cell is Pᵢⱼ reversed. For k=254 the first 255 entries are positions 254 down to 0, and the last is −Pᵢⱼ[255]. Put Y₀=X²⁵⁶ in the big ring. Then

    Wᵢ²⁵⁴−X⁻¹ Wᵢ²⁵⁵ = −X²⁵⁵(1+Y₀⁻¹) Σⱼ Y₀ʲ Pᵢⱼ[255].

The annihilator of the T-preserving variations is stable under simultaneous cyclic shifts with sign. Each pair in it is determined by its entry at a nonzero native pivot by the unit property. If both coefficients fail, the displayed pair belongs to that annihilator. Its prefactor is a unit as Y₀⁸=−1. Thus one of the two digit vectors determines the other, with both zero if there is no native pivot. The two scalars represented are components 1 and 3 of E₁[109] lane 127. By compact.md this lane is uniform on K except at cost (2²⁹/q)³²+11/q⁴. Hence the relation costs at most 1/q. We can also require component 1 nonzero at cost 1/q.

## H by one bit cell

First suppose there is a nonzero native slot in 4–31, or both 2,3 have zero native entries. Using the boundary test on the earlier marginal, among the two tested words there is a nonzero negative bit in planes 16–31 except at cost 2¹⁶/q. Indeed one uniform field word suffices. The setup changes for this marginal leave X₁ fixed, since 218,219 affect no earlier observation through T.

For the H comparison itself hold 218,219 and D₁. Vary the single degree-128 cell in slot 2 or 3 with that bit at index 126 or 127. Use 4–31 to repair T if necessary, and restore C there through T up to one extra constraint. V stays fixed. H uses only 0–3. The formal upper map from the chosen cell has rank at least 126 by its highest nonzero multiplier degree, and at least 125 after the one constraint. Select an information set of output coordinates. This argument does not require a joint distribution of the two boundary words.

## H with a native pivot in 2,3 and none in 4–31

For the pricing marginal, D₁ reduced is uniform with the earlier v held. Indeed slot 218 can vary freely: repair T in 2 or 3 and C on 4–31. This keeps V too. The nonzero digit cell from component 1 above is a unit by universal/initial.md. The rank of this D₁ variation only needs the opening and earlier correction tests. Drop their indicators after the uniform replacement. The earlier v marginal is uniform by vlaw.md. Thus the grid price below uses independent bits of v and D₁ at density η³⁸⁴. Its test depends only on those bits and the fixed native coefficients, after the C correction is available.

For the H comparison hold T,C,V and slots 218,219, hence D₁. Vary 0–3 repairing T with a pivot in 2 or 3 and C by the pure correction on 4–31. Before preserving V there are three free big slots including 0,1. Loss of an H upper functional of length r means its pullback agrees on these directions with a V upper functional of length s, 0≤s≤63, allowing s=0 for the zero functional. The lengths are as for Y, using width 64 for V. There are at most q^(r+s−1) pairs with the H test normalized.

Each free 128-cell gives the last r transpose positions from H. In slots 0,1 the two width-64 halves each give the last s from V independently. Their sum covers the union, by the triangular transpose and independence of the source bit cells. Corrections on the native pivot read only separate H bits. Hence the rank is at least

    48r + 32 max(0,s−r) + 32 max(0,s−max(0,r−64)).

Summing the pair counts times two to the negative rank gives cost below 1.1·10⁻¹⁴ including density. Here all 127 upper positions are free. The checker uses the worse of the two H cases and includes the initial and v exclusions once.
