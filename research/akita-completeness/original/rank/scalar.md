# A scalar variant for the actual early observation maps

This variant of proof.md trades extra tests on partial histories for removal of **all** embedded-subspace hypotheses. The two files use the same observation tree, setup, geometry and costs for the exterior four bands. Run check.py and scalar.py. The mass of the first unpriced rank loss **on paths carrying the stated tests** is below 2^-236. The result is still conditional. It neither estimates the frequency of the tests nor proves that a particular input passes them.

## Why a scalar variant matters

Stock.compression retains upper products when the degree is 2048. At h=0,1 the first binary inputs to F have lengths 2048·32 and 1024·32 scalar words, giving setup supports of 512 and 256 cells. Each first H uses 64 cells. The second layer reads 32 cells at degree 64. An upper product of degree 128 is generally only scalar-linear as a map of R. Preserving a whole CRT-linear space in its kernel can be expensive. For example if its 127 upper coefficients are tested on multiples of a vector by every element of one factor, they can impose up to 127 equations over that factor, despite being only 127 ordinary scalar equations when testing single directions. Thus a dimension count based solely on the number of preliminary observations cannot establish the embedded tests in proof.md. The variant below works with individual directions throughout.

All ranks below are over F. For a window in a band take directions *supported* there in the indicated projection of the actual kernel. For some local subset L let (a,b) mean that projection to the cells in L has rank ≥b and projection further to **each** CRT factor separately has rank ≥a. No simultaneous independent choice of the two factors is presumed. Imposing k extra scalar equations lowers each of these ranks by at most k.

Here is the scalar row test. If a new product does not add all 128 ranks on a space, some nonzero functional λ annihilates it there. If λ is supported on a single CRT factor, the rank of the linear equations it imposes on digits in L is exactly the projection rank to that factor. For λ supported on both, it is exactly the full projection rank. Indeed, in a field the pairing (x,y) ↦ λ(xy) is nondegenerate for every nonzero λ. Packing is an invertible precomposition. Union over <2^(32·64) functionals per single factor, <2^(32·128) on both. For low cells of T₃ or T₄ condition on all other low planes and compare only the affected top planes to independent five-value grids. At most 42 bits per affected image polynomial suffice since (5/4)^128 < 2^42. This allows dependence of the tested row on the tops. The global representative-to-grid factor less than two of proof.md is used once for each probability estimate.

## A scalar route through T₃

Keep proof.md's pre-T₂ T₂-fullness and exterior tests verbatim. Retain its P, Z and exterior correction. Replace the other interior tests as follows.

1. On each of the four width-512 interior bands require Z to add 768 ranks on [272,512). After killing it require (1152,1600) on that window. Require (704,1216) on [64,77) from directions supported on [64,77) ∪ [272,512) **before** Z.
2. In P with first 64 cells fixed, require full projection onto U[64,168). It suffices instead to have a free pair of cells j,j+84 for every j in [70,77), with all other cells of that prefix fixed. This only concerns 14 individually testable slots.

Conditional on the first 64 cells, the exterior argument makes B₂ uniform and permits correcting it while preserving all interior directions. The six Z products and five successive fresh rows on the high window are priced as in proof.md, now by the scalar test. At most four new rows (512 scalar equations) have been imposed before the last one. D₃ is identically zero as a linear map on this window. For row 11 impose D₃ on the low-plus-high space, at cost at most 128 scalar dimensions. Its coefficients there use rows 9 and 10 and do not see the row-11 low digits. The high cells of row 11 are zero. Test its rank on this space before imposing the other eleven products, which can all be corrected via the high window alone. This proves full T₃ rank even conditional on D₃ and the first 64 cells.

D₃ itself is onto under the first-64 freeze except with one additional grid charge 2^-256. The row-10 opening of S₃ is a linear combination of a whole row of fresh packed Y₂ cells. At any fixed point the weights sum to 1 by Stock.eqWeight, Stock.embedded and linearity. At least one is nonzero in a chosen CRT component. The opening vanishes with probability at most 16^-64 by a pivot in that cell. Hence one of its seven unpacked digit cells j in [70,77) is nonzero. A nonzero short cell projects to a nonzero element of each field by the squares argument of proof.md. The two directions at j and j+84 then give both D₃ products. The exterior correction ensures B₂ can be held fixed, and the frozen first 64 cells keep F₂,H₂ fixed. Consequently D₃ and T₃ are jointly uniform on these frozen S₃ leaves, conditional on the actual earlier readings. When using this statement, return to the tree just before observing D₃. Its map is known already.

## Response projections and T₄

Use J=[64,116) ∪ [180,244) in each width-256 band b. The last row of S₄ on J consists of the last 52 **D₃** bit cells followed by zeros. There are no B₃, F₃ or H₃ bits there. This is why the alternative can keep U[0,64) frozen for all T₄ rank estimates.

Here and below the response tests are auxiliary *projection* tests. They can be evaluated on a passing proposal, before reading the next images. They add no test to the stock protocol. For each row r=0,…,3 of the packed z₃ and every band b use the 14 even positions j=180,182,…,206. Write c=128r+j/2 for their input columns. Remove from J the fourteen positions j+1 and all c−256(b mod 2). Keep all other positions. In P restricted to this smaller window impose the 12 T₃ equations of the enclosing width-512 band, D₃ and the preceding r packed response rows of that proposal. Require full scalar projection onto the fourteen even cells. This is a test on directions before adding the current response row. The first 64 cells are untouched. All omitted T₃ exterior and B₂ equations can be corrected by the exterior argument.

To price a failure of rank on J with the test passing, vary the 14 raw Y₂ cells giving S₃ row 7 at those c. They are absent from all T₃ multipliers on the smaller window by construction. D₃ uses the row-7 opening only on global [49,56) and [133,140), disjoint from the window. The preceding response rows have disjoint input columns. In the auxiliary B₂ law all these maps are fixed. Among the response coefficients tested on the smaller window only the 14 low cells can change. The high partners are omitted. For a fixed λ, varying setup increments over all 14 projected cells forces at most one value of each packed low cell in at least one CRT factor. Its short preimage is unique. The common response count of proof.md applies independently at the 14 columns for that fixed tuple, retaining its admission indicator. Union over λ costs at most 4096 bits, leaving 14·320−4096 ≥256 bits. Union over proposals separately. This proves full rank of all four z₃ rows on J except for the charged events.

For the remaining T₄ tests use the true prior kernel, imposing T₃,D₃ and U[0,64) as linear constraints **before observing D₃ or T₃**. Project onto U[0,1792). All B₃ and T₄ reads then lie in the projection. Unless otherwise specified, in each window additionally annihilate the four fixed packed z₃ rows. The following are sufficient projection tests.

| Window | Projection subset | (a,b) |
|---|---|---|
| J in each band | For each S₄ row 4,5,6, positions containing lower Y₃ planes of that row | (896,1344) |
| J in each band | [64,116) | (2688,4736) |
| Band 1, [70,108) ∪ [192,240) | Positions at which B₃ output 0 uses lower planes | (1152,1536) |
| Band 3, [66,108) ∪ [184,244) | Positions at which B₃ output 1 uses lower planes | (1152,1536) |

On J add rows 4,5,6 by the scalar test, losing at most two earlier rows before each addition. Each lower subset touches at most 20 images. For row 7 condition on T₃ and compare D₃ to the uniform bit grid, using the joint rank already proved. The first seven rows do not depend on D₃ on J. After the three imposed rows, the remaining lower bounds 2304 and 4352 give 256 bits of margin in the single-factor and both-factor cases. The uniform bit grid costs <2 by injectivity. This test uses no T₃ digit comparison.

Finally test the B₃ outputs on the two smaller windows. Impose the other four S₄ rows, costing at most 512 additional scalar dimensions. On each window the B₃ multiplier indices are disjoint **by whole Y₃ image groups** from all T₄ multipliers there, and use at most 16 groups. The scalar test gives both outputs, preserving all T₄ products. The opposite B₃ output is untouched. The first 64 cells are fixed. Hence F₃,H₃ are preserved when B₃,D₃ are held fixed. The full T₄ rank on J extends to the actual tree, and B₃ can also be replaced by an independent pair in the marginal needed to test the next response. This is exactly the good-indicator step in proof.md.

## Response projections and T₅

Here remove the temporary first-64 freeze. For each width-128 band b and packed z₄ row r use the 13 pairs (j,s) and window W generated by scalar.py's pick(b,r). Equivalently any deterministic choice satisfying the following checks will do. The j are distinct even offsets in W with j+1 outside W. Put c=64r+j/2 and p=256s+c−1108. Require p in [0,672), p mod 7 different from 6, c outside 128(b mod 2)+W and neither p nor p+672 in 128b+W.

Take the actual kernel before T₃ with D₃ and T₃ equations imposed, projected to U[0,1792). On W impose B₃,F₃,H₃, all eight T₄ source rows of the enclosing band, and the preceding packed z₄ rows of the proposal. Require full scalar projection onto the thirteen even cells. For this test the actual B₃ value and first 64 cells may be used to **compute** the multipliers. The first 64 cells are not held fixed as direction constraints.

As above vary the 13 indicated lower Y₃ cells. The geometric checks ensure that none occur in the T₄ or B₃ coefficient lists on W. F₃,H₃ are fixed maps at fixed auxiliary B₃,D₃ values. Compare any affected top planes to the independent top grid first. The earlier response rows use other input columns. The same projection proof costs at most 2^(-13·(400−42)+4096) ≤2^-256 for each proposed tuple, row and band. This yields z₄ rank four on the whole band.

After S₄ is known and before observing T₄ require the following final test. In the actual kernel with the T₄ equations imposed project onto U[0,1024). In each width-128 band take its supported directions killing the four packed z₄ rows. Require (832,1152) on the lower-plane subset of each of S₅ rows 4,5,6. Add these rows in order, losing at most 256 scalar dimensions and comparing at most 23 top groups per row. This proves full T₅ rank.

## Costs and geometric sanity checks

The single/both-factor margins and group counts are checked in scalar.py. The sum of the first failures along paths passing each required projection test is bounded by

    [2·3(9+1+24+7·3+7+2+8·3) + 2·4096(28+32)]·2^-256 < 2^-236.

The actual pre-T₂ tests are T₂ fullness, the exterior conditions of proof.md and the two numbered conditions above. The remaining tests are on reached histories through the corresponding response. They use selected masks and partial observations of the setup. None require full rank of the newly added response row being priced. All are scalar ranks. The large exterior contraction minima of proof.md remain a separate issue.

The smallest reduced z₃ window here has 88 cells before imposing the 14-cell projection. For orientation, in the first band it meets one T₂ band with 30 rows, one D₂ row, 12 T₃ rows, at most two D₃ rows and at most three previous response rows. The two early first-F formal maps cost at most 510 scalar equations combined. Subtracting these leaves over 35 cells' worth of scalar dimension before other constraints. The smallest reduced z₄ window has 103 cells for a 13-cell projection. Even charging 30 T₂ rows, two D₂, 12 T₃, two D₃, eight T₄, two B₃, four F₂,H₂,F₃,H₃ and three response rows leaves 40 cells before earlier compression or earlier high-degree constraints. These are only dimension budgets. They do not prove that the actual earlier equations have independent exterior corrections or that the remaining dimensions project onto the requested positions.
