# A single early rank test for the intrinsic T₂ image and Four

Use the [weak root lift](suffix.md) on the original experiment. This test is made after X₁, the L1 choice and point, and F=T₁[0:65], **before** seeing any of the other 45 T₁ products. It uses no L2 data. No quantitative estimate on failing the test is assumed. All rank statements concern the same setup and its actual affine leaves.

Use big slots of 2048 words. Form these direction maps on [0,640).

* A comprises D₀, all 110 reduced T₁, the upper setup product with Z₁, formal D₁ and the **first two** formal B₁ products. For D₀ take its values modulo its image on [640,1408). If this quotient vanishes omit D₀. All other maps are supported below 256. The first two B₁ multipliers use only F.
* P comprises the 92 low T₂ products on rows 0 through 22 and bands 0 through 3. Their multipliers are already known. In particular the last of these rows ends within product T₁[60], and the mixed part of row 15 uses only indices 0 through 4.

Let S consist of the 58 positions below, using half-open intervals, and C=[32,256) minus S.

    [32,39), [47,53), [67,72), [91,96), [111,116),
    [131,136), [155,160), [175,180), [195,200), [215,220), [239,244).

The one sufficient test is

    rank (A,P) on C = rank A on [0,640) + rank P on [0,256).

This is an equality of scalar ranks. Equivalently A retains its image on C and P on the resulting kernel has its full unrestricted image. The latter rank is 4·64 times the sum of the two ranks over degree-64 CRT factors of the 23 by 1024 matrix of packed source rows. For a direct calculation eliminate T₁ on each degree-1024 factor on C. On the resulting kernel append the scalar rows of the smaller maps and the upper product. Repeat for A alone on its full support. No lower bound on either rank is imposed. In particular earlier T₁ equations may have dependencies. A failure of the test may reflect a limitation of the designated positions.

Except on joint mass below **2⁻¹⁸¹**, on reaching X₂ and meeting this test,

1. T₂ projects onto the product over the ten bands of the **intrinsic image** of the 30 source rows, with the first 32 big setup slots fixed. The only relations are the intrinsic ones among rows 0 through 22. Rows 23 through 29 are jointly free with those earlier readings retained.
2. Any changes on the first 32 big slots can be lifted preserving the earlier noncompression readings and all T₂. This is also the prefix requirement of [extension.md](extension.md).

In particular full F₂ follows if the first 23 rows have rank 23 on both signs. [Four](../terminal/free4.md) follows as to its image condition if on each sign rows 3 through 22 are independent modulo rows 0 through 2. Indeed indices 34 through 289 are bands 4 through 9 of row 3 and every band of rows 4 through 28. Their exterior contains the first three rows, but none of row 3 in the six bands being used. These early sign conditions are necessary as well, by looking within a single high band. A zero row or an earlier dependence is therefore handled by the intrinsic image statement even when Four fails. In particular a structural zero among rows 12,13,16 through 22 prevents the full Four comparison. No uniform replacements for structural zeros are made.

## Testing on the actual kernel

Use [response.md](response.md) to lift changes of [0,640) in the kernel of the specified D₀ quotient. First cancel the D₀ change on [640,1408), then correct B₀ preserving D₀ there, lifting through the far tail for T₀ and the root upper product. Thus the first 640 slots may be analyzed using just A. With the first 32 slots fixed all early binary layers use only fixed data once the noncompression readings are preserved.

Put H=(A,P). The test gives arbitrary increments in S with a section correcting H on C and leaving [0,32) and [256,640) unchanged. Fix such a section using H alone. Prove the following additions in order on [32,256): both late formal B₁ products, then row 29 on band 0, then its other three low occurrences, and finally the other 24 low products on rows 23 through 28. Every addition means surjectivity on the kernel of all preceding maps. Consequently all these additions project independently of the entire image of H. The tests concern actual multipliers after the necessary observations, regardless of the order in which the linear maps are stacked for these ranks.

Price the failures using the [complete comparison](complete.md) on the earlier law, before imposing any of the new successful rank indicators. It supplies the 45 T₁ products and the late formal B₁ readings as independent field products with their deterministic final zeros for formal readings. Its comparisons retain the first 32 setup slots, X₁, the L1 choices, F and all the other readings needed to determine H. In particular H is fixed over every variation below. The actual A₁ quotient and the entire non-raw X₂ suffix can be held fixed when varying T₁ digits. No estimate conditions on L2 selection. The selected L1 mask is retained in this earlier comparison so no further proposal count is needed.

## Both late B₁ products

Vary the 31 positions J=S∩[80,216), using the H section with all other S positions zero. The two formal B₁ multiplier slices on J use disjoint fresh digits within T₁[65:110]. None of these digits appears in either late multiplier on C. For a tuple of two formal duals with maximum Hankel rank r, use the selected slice of rank r alone. The contraction rank on its selected digits is 31·8r, since each big position has eight degree-256 slots and arbitrary changes there are available before the correction. The count of [complete.md](complete.md) is at most 16q^(4r), including the possibility of either slice vanishing. Four bits per pivot leave at least 864r bits before constants.

## Band zero of row 29

In row 29 the first 12 big positions are raw T₁. The first Y compression bits occupy local positions [27,43), by [StockFold](../StockFold.lean). Each big position contains two planes of the 1024-bit-per-plane array, and the final half of each plane uses just the two late B₁ reductions. The formal comparison permits varying these reductions independently with the upper words held, because the 511 formal coefficients split bijectively into 256 reductions and 255 upper words. The upper B₁ digits of row 29 are fixed. All derived changes outside the Y bits are confined to local positions [47,53), starting at cell 30448. These are in S on this band.

Use arbitrary changes at [32,39) through the H section, thus fixing the derived positions, and impose both late B₁ maps at cost 1022. The late **direction maps** depend on T₁, not on their reduced answers being varied. No other row 29 product has been imposed yet. The seven selected positions contain 7·8 independent ordinary cells of fresh bits after extending the reductions to the full binary grid. A dual with s active small signs gives at least 7·8·64s−1022 equations on those bits. Each scalar pivot costs one bit against at most 2q^(64s) duals. The surplus is at least 514 bits before constants.

## Remaining late rows

For row 29 on bands 1 through 3 use local positions [3,8) in the target band. For each row 23 through 28 on every low band use [47,52). All these positions are in S, including every other low copy of the same positions except the row-29 copy on band zero which is in the fixed prefix. Use the section projecting freely on the five chosen positions and zero on the rest of S.

A selected raw letter at local big position j of row r belongs to raw index i=64r+j−988 in the eight-position expansion of T₁. Its product index is between 65 and 109. Its only B₁ address is i−8a with a=55 or 82 according to its slice. Every such address belongs to S or [0,32) and misses the selected target positions. Hence the restricted direction maps of both late B₁ products are unchanged under the varied letters. The other low products are unchanged as maps on these directions, since the copies are frozen, distinct rows use disjoint source digits and the non-raw suffix is fixed on the auxiliary comparison.

Charge the two late formal B₁ products and up to 27 other low additions. The s-sign contraction rank on the grid is at least 5·1024s−1022−27·128. Thus four bits per pivot against 2q^(64s) give at least 520 bits before constants. This includes the final low addition.

## High bands and the prefix

The obtained low projection implies that in an unrestricted individual band the last seven source rows are independent modulo the first 23 on each small sign. Otherwise that band alone would contradict the low projection. Thus the high bands can simply take any values in the same intrinsic image using disjoint setup positions. Correct their D₀ contribution on [32,256) while preserving the other earlier noncompression readings and low products: this follows from the full joint image of A,P and the additions, since any D₀ change from a high band occurs in A with all its other coordinates zero. This proves the first assertion.

For the second, any prefix change gives an A increment in its image. Its P increment is likewise in the unrestricted P image. Correct these along with the two late B₁ maps and every late low reading on [32,256) by the same surjectivity, lifting externally as before. This reasoning uses fixed linear multipliers throughout. It preserves the noncompression readings; arbitrary prefix changes need not preserve binary layers.

The grid costs, address checks and exceptional budgets are in [fourrank.py](fourrank.py). The earlier complete comparison costs below 2⁻¹⁸² and the exterior lift below 2⁻¹⁰⁹⁷⁰. The new counts fit in 2²⁰·2⁻⁵⁰⁰ inclusive of the two grid densities.

Finally [extension.md](extension.md) supplies D₂,B₂,V₂ on the prefix condition with a further exception below 2⁻¹⁵⁸. In the Four case keep all exterior T₂ products on the actual reached leaves. Integrate V₂, then B₂ and D₂ on the successful affine projections and discard the corresponding indicators. The binary suffix is determined by these reductions and the fixed first 32 ordinary cells, since the second binary layer uses only those cells. Integrate the 256 indicated T₂ readings last with the remaining T₂ kept. This yields the stated comparison of free4.md with density at most η^(256·128+768) for the independent digit and bit grids. The suffix comparison precedes the independent L3 point and masks. This argument addresses the projection and binary law, with no assertion on the additional exterior moment requirement of free4.md.
