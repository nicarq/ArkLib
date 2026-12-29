# Pricing L5 with a determined opening product

**Which hypothesis does this eliminate?** The fifth-field comparison no longer requires any lower bound on the rank of D₃ when T₃ can be read with D₃ and its first compression product held. This includes the case where both are already determined before T₃. It also handles intermediate ranks. Only 84 of the 180 occupied cells of the last row of X₄ supply independent bits in the new comparison. The estimate still needs a T₃ comparison, outer tests and the earlier and later hypotheses below. They can fail on legitimate requests.

## Scope and order of readings

Use [seed](seed.md) with its request and query fixed before setup, one of its two earlier laws, d₄=0 and p₄≥1/200. Keep its p₃ condition for the six-interval version. On the original pre-T₃ record use either the [staged tests](staged.md) or the following alternative. The decision between the two arguments may depend on that record. In particular the rank of D on the directions preserving T₃ is known then. Use G for the intersection of the conditions with the tests of the chosen alternative. The claim is

    E[1{reach X₅, G} (1−p₅)⁴⁰⁹⁶] < .795 · 2⁻¹³³.

Write D for the two reduced D₃ answers, H for the two reduced outer answers and W_D,W_H for their first reduced compressions. By [Stock.suffix](../StockFold.lean), the multipliers of D are fixed before T₃. Read D first. Then read W_D using the actual bits of D. Both are linear readings on their respective leaves, of **arbitrary rank**. Require T₃ onto after these readings. The direct bits of D and the bits of W_D are now arbitrary fixed translations in response columns 52…115 and 148…179 and in opening row 7. The earlier laws concern the original record, never a law conditioned on any particular translation.

This reordering uses the actual setup once. The final fiber through T₃,D,W_D is the same in either order. Keeping the actual H,W_H subsequently gives the same T₄ test. Since W_D is a function of D and the prefix U of the first 64 setup cells, one sufficient condition is T₃ onto on the prior directions preserving D and U. If D and W_D are already determined on the prior fiber, only ordinary F₃ is needed. If D is onto on the prior directions and loses rank on preserving T₃, the present alternative does **not** repair that loss.

Let K be the directions preserving D,W_D,T₃ on the prior fiber. Require H onto on K. With L=K∩ker H and the projections of [root64](root64.md), put q_J=dim P_J(K), v_J=dim P_J(L). For W_H alone use thresholds 241 on either sign, 784 on both. One sufficient test for every J is as follows.

* If q_J is smaller than its threshold, require H onto on K∩ker P_J.
* Otherwise require the deficiency there at most q_J minus its threshold.

The conditional deficiency is q_J−v_J. Thus the second test is needed only to exclude v_J below threshold. The [outer reductions](root64.md#the-conditional-outer-products) apply unchanged with this K. The later T₄ directions are still contained in L and the only low-dimensional cases have v_J<784. Earlier exposure of W_D fixes K before T₃ and costs no density. The pre-T₃ slope tests therefore suffice with the smaller thresholds.

Keep the signs M with low projections for W_H by the same rule as for the pair in [staged](staged.md), substituting 241 and 784 for 380 and 1356. For example if both signs separately have v≥241 and their joint dimension reaches 784, keep none. When the joint dimension is smaller but exceeds the smaller individual dimension by at least 241, one can keep just the smaller sign if low, and neither otherwise. In all cases H is onto on K∩ker P_M.

On L, apply the [one-product incidence estimate](staged.md#a-one-product-incidence-test) to W_H with the H bits in place of the D bits. This restores its complementary signs retaining P_M. Integrate through T₄ and these signs **before** reintroducing the actual prefix as in [seed](seed.md#when-to-exclude-a-prefix). Charge the bad-prefix event in the bounded integral. Transfer the retained signs using just grid 1, at no greater cost. In particular no direct bit of grid 2 needs a Fourier expansion. For the faces below where the entire row 7 opening is bounded deterministically, use the same grid 1 score with the row 7 phases omitted. Counting both versions, a second grid 1 energy and range score with the same Markov thresholds costs less than another 2⁻¹⁶⁰ per test. All these mixtures are fixed by the independent L4 point, candidate and enumerated parameters. They have no dependence on D or W_D.

Upon transfer, the positive comparison integrates independent H and W_H grids and the full T₃ grid. Here and below the density bound η⁷⁶⁸ of seed dominates all the remaining binary grid densities. No donor count for the T₃-based column estimates depends on the bits that were fixed. The odd exception uses no opening. The estimates on response columns and the reservations on opening rows 4 through 6 are uniform in those translations. This follows from [the backward order](../terminal/l5.md#layout) and [the three opening reservations](joint.md). For the removed factors in the transfer error use the same normalized upper prices as in seed.

## The 84-cell endpoint estimate

In X₄ row 7 the independent positions of the reference law are [0,52) and [116,148). They carry four independent fair bits per logical lane before the pack map. The missing 96 cells may have any bits fixed before the T₃ comparison. Use the eight point coordinates u,v with u at bit zero. We need the old chi-square price on ordinary points and on the two single Boolean choices of u.

Take Q=p⁴. In the notation of [opening](../terminal/opening.md#endpoint-price) a present leaf carries the squared modulus f of the characteristic function of four independent bits on K, and a missing leaf carries 1. For a positive integer a<p the mean over K* of fᵃ is at most

    c(a) = (binom(2a,a)/4ᵃ)⁴.

Indeed the mean over the entire field is the probability of equality of two sums of a independent 4-bit vectors. The four counts in each sum are binomial and there is no wrap. Deleting t=0 deletes the maximal value. Powers remain nonnegative characteristic functions.

For a set of positions on a subcube, use independent uniform multiplicative ratios in its axes. Let M(k,a) bound the k-th moment over the ratios of the mean over t∈K* of the product of the leaf functions to power a at t times their respective monomials. At a leaf use c(a)ᵏ or one. Split at any unfixed axis. If one half is empty use the other alone. Otherwise condition on the remaining ratios. Write F,G for the two child products already raised to a, A,B for their means and U,V for their mean squares on K*. At the new ratio r let Z be the mean of F(t)G(rt). Then

    Eᵣ Z = AB,   0≤Z≤min(A,B,√(UV)),
    Varᵣ Z ≤ 2⁻¹²⁷ min(U,V).

The variance bound follows by the [multiplicative Parseval argument](../../images/partial.md), since Q/(Q−1)²≤2⁻¹²⁷. Taylor expansion at AB with the second derivative bounded on the displayed interval gives

    Eᵣ Zᵏ ≤ (AB)ᵏ + binom(k,2)·2⁻¹²⁷ min(U,V) min(A,B,√(UV))^(k−2)

for k≥2, with just the first term at k=1.

Use subscripts 0,1 for the child moments. For the first term take the minimum of

    √(M₀(2k,a) M₁(2k,a)),
    (M₀(k+1,a)ᵏ M₁(k(k+1),a))^(1/(k+1)) and its reverse for k=2,3.

These are Hölder bounds on the common remaining ratios. For the expectation of the last two factors in the remainder take the minimum of

    M₀(k−1,a), M₁(k−1,a), √(M₀(k−1,2a) M₁(k−1,2a)),

also using M₀(1,2a) and M₁(1,2a) at k=2. Indeed U≤A,V≤B and min(U,V)≤√(UV). Each new split may be chosen separately in each bound. Only eight splits are possible along any path, so a≤256.

[thinbits.py](thinbits.py) rounds the bounds upward in units of 2⁻¹¹⁵² with integer roots. For the original point ratios nonzero and different from −1, the conditional mean of the row 7 score of opening is at most

    (Q−1) ((Q−1)/(Q−2))⁸ M(1,1) < 2⁻¹⁷⁰

without any Boolean coordinate and below 2⁻³⁸ on either single Boolean choice of u. This covers these events at the old prices for both energy and range. Include points with two or more Boolean coordinates in the original point discard.

## Fourteen other faces

For each single Boolean choice in v keep the original prices on the other three later opening rows. Charge row 7 by its full ceiling. For upper bounds on nonnegative quantities involving only the first four opening rows one may now use all seven remaining axes, including u. Each face has original probability 1/Q before imposing any other restrictions. The new comparison is on the active part of the earlier law. On missed native activity one can charge every such face directly by its intersection with the missed activity event as in [columns5](columns5.md).

**Range.** For the three even cells at indices k=21,22,23 use the same deterministic ceiling 224·1024 as for one of the first twelve cells at the endpoint of its table. The three cells have the same two low T₄ entries as the earlier twelve. Retain the actual donor counts for each one. For the earlier cells use the two ceilings 200,000 and 224·1024, with the second charged additionally at the [single-face price](separate4.md#the-twelve-cell-range-charge) above the first. The [degree-60 comparison](totaldegree.md) with this substitution costs less than .020 in units of 2⁻¹³³ for all fourteen faces, including the factor 225.

**Energy.** Row 7 contributes at most 224·5124. Its normalized reference price already pays 224(1717.9375+4) by [seedpower](seedpower.py). Increase the argument of the pointwise energy price by 768,000, which covers the difference.

For each of the first four rows use the [three-draw pair test](separate4.md#character-and-rank-estimates-on-one-row) or its [one-mask version](columns5.md) at u₀=32/33 on the face. There are at least sixteen vertices in an available list. For the test of a specified pair, if three draws all have affine rank below two then the two stacked differences have affine rank at most three in dimension four. Of fifteen subsequent samples at least twelve must stall at codimension at least one, with four scalar pivots for every stall. Use δ=20/2¹²⁹+2D(1,1) with D from columns5. The total price on the face, including up to two exceptional values of u per pair by the nonzero minor, is at most

    64 [4100 (δ + (binom(15,12)·16⁻⁴⁸)^(1/3)) + 2/Q] < 2⁻³⁹.

For the remaining values use the [eight-word tail](../terminal/finish5.md#exceptional-tails-and-sum) T₈ on the remaining six axes. Every nonconstant phase has bias at most 6/Q there, so its allowance 8/Q suffices. Apply Jensen across all 64 pairs of the four rows at once, with weights proportional to their common within-pair weight. Integrate the tail against the successive price increases as in separate4, now with the displacement above. The total for the fourteen faces is below .010 in units of 2⁻¹³³ apart from their rank price.

## Combining the alternatives

At fixed earlier record each branch is bounded by the **same** positive reference prices on all the ordinary terms. The extra deterministic face estimates can be added using the whole earlier law. Integrate away D,W_D where exposed early after taking the bounds independent of their values. Thus one does not sum two complete fifth-stage prices. All discarded incidence and prefix events are charged in the original law. The additional prefix events mentioned above fit within the slack of the .764 price in seed. Including another 2⁻¹⁵⁵ for incidence gives an upper bound, in units of 2⁻¹³³, of

    (.764+.010+.020)(1+3·2⁻²⁴) + 14·2¹³³/(Q·2³⁹) + 2⁻²² < .795.

Run the [replay](../replay.py) sections last_bits and mask_differences. The latter invokes [thinrate.py](thinrate.py) with the same degree table. This is a written argument with arithmetic checks. The [fifth field](../unrestricted.md) remains open.
