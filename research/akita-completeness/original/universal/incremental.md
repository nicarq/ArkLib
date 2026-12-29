# Incremental ranks in the 150-product test

The conclusions and prices of [whole150.md](whole150.md) with [wholedef.py](wholedef.py) hold with the following weaker hypothesis. These tests use the native matrix alone.

For each late source r=23,…,28 and each donor t in its list Y in increasing order, let A be the native indices meeting X₁ row t. Let B be all earlier indices in Gᵣ strictly before A. Thus for the first donor 66 at r=23 include in B any earlier indices used only by 65. In each sign take the rank loss in the newly included indices,

    |A| − rank M[B∪A] + rank M[B].

It suffices that the sum over the two signs be at most one at **each addition**, even if the losses accumulate to more within Gᵣ. An index touching two donors is in A both times, so no claim about independent losses at shared boundaries is needed.

Indeed in each ordinary or last-decrease test for this step first expose the true B readings. Conditionally the A readings are uniform on an affine space of exactly 1024 times the summed loss in codimension. Use the corresponding density against independent field readings on A only. Extend those to the grid and then expose the earlier digits from A needed to specify earlier equations. In each shared word they form just a prefix of the digit list, or can be extended to such a prefix. The remaining count is exactly the projected short-digit calculation of [ten.md](ten.md). Other words from A have no cost in this count. The pre-step kernel depends only on the fixed rows and preceding digits, together with provisional boundary values already paid for in whole150.md. Subsequent V ranks and later product equations are not imposed in pricing this event. The high-direction annihilation estimate only uses these ordinary Y tests. The other probabilities do not incur a rank-density cost. This proves the substitution.

For example removing a single native block outright costs two signs in this test unless handled separately. A more useful variant avoids charging whole-block loss for arbitrary zero packets: delete the zero positions **before** computing each rank cost. This changes the number of positions freely projected in the fresh multiplication test. Use the following general calculation.

## Rank profile

For each donor t fix any subset A′ of the touching indices. Before revealing any products, add the other indices of A to B, and compute the two-sign incremental deficit δₜ for A′ against this enlarged B. If kₜ big positions of t are supplied by the excluded indices, replace m by m−kₜ in the single step. Indeed on the pre-step kernel the projection onto the other positions loses at most kₜ big dimensions per sign, by rank-nullity. Coefficients at the excluded positions are fixed on this count. No need to preserve them in setup directions is inferred. These choices can be made separately per step.

In place of |Gᵣ| in the projected dimension counts use g, the larger of the two actual ranks of T. At the j-th donor use j−1 preceding donor equations in place of the full-list maximum. At source 23 still charge the six boundary products before those j−1. Use precisely the same exterior rank threshold and majority construction. For each prefix call require

    floor((16((m−kₜ−1)1024−d)−512(m−kₜ))/3) − 32768(1+δₜ)
       − boundary charge − 4096n ≥ 730

at every step, with m−kₜ positive. In a high call check the ordinary rank estimate on the unrestricted P-only test with m=256−g−(j−1), kₜ omitted, d=0 and n equal to the high call size. It suffices to apply the same displayed inequality there, which is more conservative than dropping the lost 1024 pivots of a decrease step. The high calls only concern 24 through 28. This proves the same 21-group conclusion on these explicit rank conditions. The choice of A′ may change from test to test, with no simultaneous event requiring any particular realization of the discarded values.
