# Through both B₃ readings without independent early X₂ rows

Use the setup, weak lift, terminology and counting conventions of [beyond.md](beyond.md), with hypothesis 1 on the 28 sets Hs of [partial3.py](partial3.py) instead. Each set contains at least 2038 ordinary cells. **Drop hypothesis 2 completely.** There is no lower bound here on the rank of the first 23 X₂ rows. For instance all structural zeros among them are permissible. The early rank tests are sufficient conditions without a probability bound for their failure.

Outside joint mass below **2⁻¹⁵⁵**, on the qualifying original paths the following hold at their respective arrivals.

* The intrinsic T₂ image and B₂,D₂,V₂ conclusions of beyond.md hold. In particular the 70 products from rows 23 through 29 are jointly free while all earlier T₂ products are retained.
* The 64 T₃ products on rows 0 through 5,10,11 are jointly free on their incoming affine setup fiber. This is a marginal projection. It need not retain the other 32 products.
* After holding **all 96** actual T₃ products, the two reduced B₃ readings are jointly free, even with the first 512 setup cells fixed.
* With the additional prefix test below both D₃ readings are jointly free with B₃ after all T₃, and V₃ is jointly free subsequently by [the four binary reductions](fourbinary.md).

All changes are to the proof's linear rank tests. The observation order and tape are unchanged. A statement after reaching uses unnormalized mass. As in beyond.md the auxiliary grids are used in reverse order by positivity, always dropping success indicators after their implications.

## Reserving directions

Use the new sets of the checker. Q has 2281 cells. In addition to the pivot sets for the exterior rank proofs, reserve 96 lower-digit addresses d of T₃ indices 80,…,95 and their copies d+672. They constitute I3. The unknown T₃ products of rows 6 through 9 have B₃ addresses

    [336,560) and [1008,1232).

Call their union U. Keep U out of Q and out of all exterior test positions except for two controlled additions below. This separation will matter when the unknown readings are correlated with the fresh ones.

Prove the exterior reserve projection of beyond.md with the same late B₁ test and eleven Bits out of the fifteen available. As there, for the next 26 low additions use 25+2h positions in Q per step. The checker omits row 29 in band 1 during those steps. Its 192 raw positions in that band lie inside U. Add this last product on the 79 positions W1 on that band, still through H. Permit corrections for this addition inside Q. The test Hs includes Q minus all the other copies and corresponding B₁ positions in R1. Thus every earlier map on those directions is independent of the 79 varied letters. The count is

    4(79·64s−1022−27·128)−2048s ≥ 256

for s active signs. Hence the same projection holds with W1 removed from the freely reserved cells. Corrections into W1 can be chosen inside one fixed scalar space of dimension at most 128 on any given history. Indeed do every earlier correction on Q alone, then correct this product by a linear section of its 128 outputs on the preceding kernel supported in Q and W1. This choice works for every subsequent use of the projection.

All additional corrections for high T₂ bands are beyond the B₃ domain, apart from earlier low corrections already considered. The prefix lift and [extension.md](extension.md) give the same level-2 reductions. For subsequent grid uses, freeze the actual earlier T₂ rows 0,…,22 and use only rows 23,…,29 on the independent comparison.

## Projecting eight T₃ source rows

Use the 42 J positions for the six exterior response rows as in beyond.md. Their fresh digits come from X₂ rows 24,…,28 in the T₁ comparison, with all copies and B₁ addresses excluded from the relevant corrections. There is no use of a T₂ image rank for those tests. Next add only row 10 on the eight Y3 positions, and then row 11 on the eight L3 positions, with six contractions and two final tests apiece. The Y3 offsets are above 32, so their raw products have index ≥230. All row-11 pivot letters are raw from index ≥290. These use only the 70 free products. The L3 copies are allowed to meet U but avoid I3, W1 and the other tested positions. For this second controlled addition, use a linear section for the seven row-11 outputs. The needed corrections on the L3 copies therefore lie in a space of dimension at most 7·128. Earlier operations do not use these positions.

Add the first B₂ on J2 with F2 held fixed as in beyond.md. The chosen J2 positions now require raw T₂ index ≥230. The second B₂ is handled above 4096 as usual. All corrections so far retain arbitrary I3 changes. Their cumulative effect inside U for changes supported on I3 is confined to a space of dimension ≤128+7·128 by the two sections. Indeed the other exterior additions use only Q and their own pivot positions, all outside U, except for the specified section corrections. The sections may depend on the entire X₃ but never require the values of T₃.

In the interior use the six response tests of beyond.md, then just row 10 on [336,512), and row 11 on [64,77). For the last product use at most the four C₁ restrictions after correcting C₁ on [168,256), plus the earlier D₂ corrections as in beyond.md. No D₃ needs to be held at this point. This proves the 64-output marginal.

## Restoring B₃ with every actual T₃ product held

Start with arbitrary increments on I3 and correct as above, with the prefix [0,512) zero. Set the changes on U to zero at cost ≤128+7·128 scalar dimensions. Impose all 32 outstanding T₃ readings at cost ≤32·128. The resulting section is fixed before reading T₃. It preserves all prior measurements including both D₃ if needed. No changes on U are now possible.

On the marginal of 64 free T₃ readings extend the 16 products in rows 10,11 to their signed radix-32 grids. At fixed lower digits each top has at least four possible lifts on the extended 32-bit interval, from at most five possible digits. Thus the simultaneous linked-top enlargement costs at most (5/4)^(16·128)<2^(16·42) as in beyond.md. Fix those tops and all other known T₃ digits. No contribution from the 32 unknown readings occurs on the section. For a dual pair of B₃ with s small signs active in its union, each d supplies a fresh 128-word multiplier common to the two copies. The transpose has rank 64s on that multiplier before the extra restrictions, by the perfect multiplication pairing on each sign where either component is active. All 96 multipliers are distinct. The net surplus is at least

    5(96·64s−32·128−128−7·128)−4096s−16·42 ≥ 352.

This uses only the marginal 64-product comparison. In particular there is no conditioning on the values of rows 6 through 9 to obtain a digit grid.

## A prefix test for D₃ and V₃

Before the T₃ values, require the following deterministic linear projection, with the actual X₃ known. Every change on [32,168) whose C₁ change belongs to the image of C₁ on [168,256) must extend with [0,32) fixed, preserving all T₃, all T products and earlier noncompression measurements including B₂,D₂, and C₀,C₁. Do not impose H₀,H₁ or V₂ here. These, as well as earlier second compression layers, are preserved by [0,64) fixed when needed. This test concerns directions only. B₃ can subsequently be corrected with the entire prefix fixed. A sufficient case is the corresponding projection argument of beyond.md when its full T₃ additions are available.

Use the paired seven positions for D₃ as in beyond.md. The possible four C₁ constraints are fixed by the earlier C₁ only. Row 10 of X₃ has fresh digits throughout [32,512). The opening comparison of [forward.md](../rank/forward.md) still works. On any single Boolean stratum choose a six-free-bit face with a fixed one among high bits 6,7,8 distinct from the Boolean axis if needed, setting that bit to one to avoid the first 32 cells. The remaining axes give at least six freely varying non-Boolean bits. The Cauchy price is unchanged. This proves both D₃ readings while all T₃ are held. Use the B₃ correction afterwards.

For the simultaneous V₂,V₃ rank test, a change on [32,64) costs at most one C₁ condition after allowing [64,256). Use the prefix test, then D₃ and B₃ corrections. The [four-reduction argument](fourbinary.md) needs no H test. For its binary grids one integrates B₃,D₃ on the actual fiber first, then drops the T₃ observations and integrates B₂,D₂ as in beyond.md. This avoids needing a joint uniform grid for the 96 T₃ readings.

All omitted numerical prices are those in beyond.md. The new B₃ and last low tests have more than 200 bits before the same allowance for unions and grid densities. There is no T₄ claim.
