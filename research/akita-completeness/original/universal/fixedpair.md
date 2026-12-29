# The last two tiles and paired trace without a prefix lift

Fix the request, ordinary point and returned root proposal. Assume only that T is onto on big slots [640,2560). For the [two comparisons at the last tiles](lastpair.md), this suffices without **any** extra condition on lifting changes of the prefix through the upper or opening products. In fact only two choices are needed. Use row 18 if any of F[20:29] is nonzero, and row 25 otherwise. No restriction involving the compression products, rank of F, opening or first upper quotient is added. The joint charges for the first and second comparisons remain below 2⁻¹⁷² and 2⁻¹⁸¹ respectively. These are separate averages under the actual first-passing rule, retaining just the observations specified there. The witness and [fold](../StockFold.lean) are unchanged.

Combined with [affinepair](affinepair.md) this supplies the two comparisons and the paired trace bound 11.26 in the [first conditional L4 argument with 62 joint products](../terminal/reflected.md) under this sole native hypothesis. Indeed δ=d₂₅₆=0 in [halfpair](halfpair.md), the earlier uniformity before the L1 suffix in [plainhigh](plainhigh.md) supplies the required marginal of 44 products and deleting the 62 products from the seven lists gives N=7. Use the same common restriction to the remaining readings as in [outerbands](outerbands.md) and the separate trace charge of [generaltrace](generaltrace.md). This does not bound the remaining tests involving later images, opening and matrix statistics. In particular it does not replace the complete donor comparison used by other L4 moment calculations. It gives no estimate on the complement of the native hypothesis.

Run [fixedpair.py](fixedpair.py) with the checks for lastpair, [transverse](transverse.md), [hashlaw](hashlaw.md), plainhigh, affinepair and halfpair. The argument below is written mathematics with integer checks. In the notation of those proofs all ranks are scalar except for ranks expressly on big signs.

## The first comparison

Use the 126 substitutions of plainhigh at fixed first 256 big slots and the original earlier readings. In particular X₂ and all other products are fixed. This includes the 62 products chosen off M=[208,224). To remove the second B₂ output first, use [extension](extension.md#correcting-the-second-b₂-output) on ordinary cells [4096,4800), before the substitutions. Lift through T by a fixed section on [640,2560) in big slots, then impose D₀,A₀ and all B₀ slices at cost 2558+4088. This uses the whole arbitrary scalar cost. There are still 336 ordinary cells with fresh multipliers for testing failure. The remaining equations on the direct changes are just 30 degree-128 products. They and the exterior constraints have fixed coefficients at the earlier affine leaf used by plainhigh. At a nonzero dual of the new product the grid surplus is at least

    4(336·64−30·128−2558−4088)−4096 >39000.

Thus the same exterior correction works. This test uses the fresh law only in the rank probability, dropping the good indicators after applying it. No earlier prefix address or first B₂ key is changed. Its charge including the plainhigh comparison is below 2⁻¹⁷⁴. The two integrands of hashlaw use the original 256 distinct high columns of lastpair. Their frequency price concerns the original key marginal and is unchanged. The plainhigh price below 2⁻¹⁷⁵ and these charges fit 2⁻¹⁷². This argument removes the binary readings only in the specified positive integrals.

## High readings on M

On the second comparison keep all 32 initial big slots. The two possibly needed high pairs are Y(12,4:6) and Y(18,8:10) where Y denotes T₂. Both use multipliers known from the first 256 slots and fixed inputs. Use the [high correction of nofar](nofar.md#recovering-b₀-with-high-products-retained) preserving precisely these four readings. For this purpose the rank test at fixed multipliers does not lose any of the 384 available positions. Its rank is at least

    8·384r−floor(512r/128)−2558     for r<64,
    8·384r−512−2558                otherwise

for largest individual Hankel rank r among the eight duals. The 4⁸q^(16r) count and two bits per scalar pivot give total price below 2⁻⁴⁹⁰. The initial 256 slots and T are independent as needed for this calculation. Thus either high or low changes followed by the native correction, subject to 2558 arbitrary constraints for D₀,A₀, can restore B₀ without disturbing the indicated changes to these four products.

When row 18 is active use the proof of lastpair on its two bands. For any dual on this pair a rank failure puts the pullback on their direct changes in a fixed space of dimension ≤2558 after the native correction. On any active band choose just one active small sign. Inverting its multiplier and using [one-sign packing](mixedphase.md) places the raw projected pairs in an image of dimension ≤2558. They have at most 256 choices per determining scalar and specify the two short digits by injectivity. Thus the list of possible rows, including duals, has size ≤q²⁵⁶·2^(8·2558). The row recovers a uniform half product, giving price below 2⁻⁴¹¹¹. This uses the original prefix marginal without any conditioned setup rank.

## When row 18 is zero

The fixed rows F now have rank at most 56 on each big sign. Always use the two row-25 products. Keep the competing two low row-6 products and the high pairs above. Take J=[32,256) and use the bilinear map Ψ of transverse, with the 64 logical big slots y of row 25, a pair of small product duals λ₂,λ₃ not both zero and the formal dual ν of length 511 on slice 2 of B₁. Write

    Ψ(U)(y) = λ₂ P₂(U,y) + λ₃ P₃(U,y) + ν Q(U,y).

The letter U denotes setup increments. Let R be the scalar rank of this map into functionals of y **on ker F on J**, measured before any other constraints. It is fixed by F and the duals. The only addresses of Q are I=[172,216), corresponding to the first 44 slots of y. The rest of y enters the other formal slice only at positions below 20, which are held. In testing an annihilator one first takes the kernel with that affected slice omitted, then absorbs its linear map by extension of the dual. Thus ν is unrestricted. Nothing here supposes that the slice has full rank.

### Preserving Ψ

If R<16000 correct T₁[65] first, on [141,254) at fixed F and Ψ. On each pure big sign projection there are at least (113−56)1024−16000 scalar dimensions left. The cost of Ψ on ker F is at most R by definition. Next correct product 109 on [34,126) at fixed F and any already imposed 65. On this window Ψ vanishes. For R≥16000 leave 65 to the final scalar charges and start with 109.

Now add the 43 interior rows using [32,254) without [129,141) and without the D₀-sensitive columns of [dshift](dshift.md), leaving 198 big positions. Product 109 on these positions depends on the earlier substituted B₀ and prefix but neither A₀ nor D₀. On each pure big sign Ψ costs at most 64·1024, by the quarter turn in transverse, and one can charge at most 56+2+42 preceding big equations. All three steps test the actual direction maps, with initial and earlier observations restricted to the indicated windows. Independent B₀ at fixed first 256 slots,T,D₀,A₀ is needed only to price failures on the earlier grid. The first 256 slots and T are independent. In the 65 and 109 tests the other row multipliers are fixed just as in plainhigh. The 109 test can use all of [34,126) even after 65 since 65 is fixed there. The fresh eleven-plane groups are internal to the varied row and all other coefficients of the tests on those windows are fixed in this count.

For each step test onto on pure signs as in plainhigh. Even after the union over duals with 1024+256+511 scalar coordinates the two bits per pivot leave at least 12320 bits. On success any starting directions in ker F on J can therefore be corrected to preserve the specified products while keeping their initial Ψ. The construction uses only the fixed multipliers, duals and earlier X₁ rows. The resulting section is independent of y in the next count.

The remaining equations cost

    d=2558+511+2047+3·511+2·128=6905

for D₀,A₀, D₁, the upper product with Z₁, the other three B₁ slices and the two row-6 products. When R≥16000 add 2048 for product 65. All product changes are zero after these operations, so the upper product preserves A₁. Earlier compressions are determined given the first 32 slots. These counts refer to restrictions pulled back onto the starting directions. The fixed T correction is through the exterior of the ten bands. The high correction above is applied last, whenever the D₀,A₀ constraints are met.

For these failure prices use plainhigh's earlier 45-product law **before** observing the L1 suffix. Only the retained prefix and root readings, F and late T₁ values are needed for the coefficients. In particular D₁ and the upper product with Z₁ use fixed multipliers there. No value of the L1 upper quotient or of the formal L1 slices is kept. Thus y has the ordinary grid upper comparison with all remaining coefficients fixed for counting, including the fixed offsets from the rest of the affected slice. A full scalar pivot on y costs four bits.

### Sufficient rank or a short list

For R≥16000 direct counting gives at least

    4(16000−6905−2048)−32·767=3644

bits. For 13440≤R<16000 it gives at least 1596 bits since 65 was corrected. If one λ has both small signs, the ordered argument of transverse on that band has at least 16 big sign dimensions in ker F. It already gives 16·1024≥16000 rank before corrections. We now bound the list needed below 13440.

Project ker F onto the two upper bands [128,256). The image has dimension at least 144 in total big sign dimensions, since each sign loses at most 56 of its 128 positions. Write n for the total dimension of its further projection on I. On the kernel of this latter projection at least 144−n dimensions remain. At a shared offset in both bands, if λ₂,λ₃ are on opposite small signs the two maps into the functional of y are independent. The two small-sign spaces in the logical dual are disjoint by invertibility of packing. On each band the big slots act separately at each offset, with rank 512 per free big sign position, by transverse. Thus in the opposite-sign case R≥512(144−n)≥28672.

For equal active small signs, on setting I to zero there are only twenty offsets shared by the two remaining bands. Set one copy at each shared offset to zero at a further cost of at most 40 sign positions. For a single active λ instead set the other remaining band to zero at cost ≤88 since it has at most 44 surviving slots. In either case we obtain at least 512 max(0,144−n−88) ranks using only the common active small sign on y. This uses the ordinary two-sign projection argument on the surviving big positions.

Now restrict y to the kernel of that small sign on every degree-128 cell. This kills both P terms. In the logical pairs a digit vector then has the form (x,ιx) on each such cell, with one fixed square root ι of −1, by mixedphase. The test of ν on one width-256 chunk is a matrix with columns 0,…,255 and rows indexed by [0,64) and [128,192), with entries

    v[i+j],     v[k]=ν[k]+ι ν[k+64],      0≤k<447.

Denote its rank by r. Each big slot in I acts on its own distinct slot of y. The transpose rank restricted to these inactive-sign inputs is at least 4nr. Indeed a pure big sign gives four arbitrary chunks and the other four a fixed multiple, and the two resulting image spaces on a slot are complementary within their sum since the multiples differ. Choose free positions on each big sign. This rank adds to the preceding bound since on directions zero on I the restricted test vanishes. Consequently

    R ≥ 512 max(0,56−n)+4nr.

For r≥60 the right side is at least 13440.

For r<60 there are at most 2q^(64+2r) choices of ν at this rank. To see this, take the two length-319 sequences starting at 0 and 128 in v. Each has a 64 by 256 Hankel matrix of rank at most r. By the homogeneous kernel argument of [tile](../rank/tile.md), the right kernel of each consists of the degree-255 multiples of one homogeneous form of degree equal to its individual rank. Indeed the ranks in complementary degrees sum to twice that common rank by symmetry. At degree 63 the rank is below 64, so the first nonzero kernel degree is at most 63. If the first kernel degree is e>0, the rank is e at degrees e−1 and 319−e. It cannot increase from e−1 onwards by multiplying kernel elements by the two variables, so it equals e at least through degree 255. The multiples then exhaust the kernel by dimension. For a zero sequence use the constant form one. Intersecting the two kernels shows that the least common multiple has degree r. It therefore gives one recurrence of degree r on both sequences, including homogeneous endpoint constraints. The ranges of shifts overlap and cover every shift on v. There are fewer than 2qʳ projective forms and at most qʳ solutions per form by independence of the shifts. The map from ν to v has kernel dimension 64. This proves the count.

Finally use the ordered one-sign count of transverse on one active band. The leading terms occur at shifts +44 or −20 and are unchanged by correction of the setup. The 16 big sign positions give at least 16·512−6905 projected pivots after the scalar constraints. Each determines two short digits. At worst the two small duals use 128 scalar parameters in total. Thus the minimum surplus is

    8(16·512−6905)−32(128+64+2·59)=376.

In the one-sign count, the projected pair coordinates need only be used within the current slot. Order the slots so that the address of a contribution through Q, when in the active band, comes later than its occurrence through P. On the setup subspace supported up to each slot in this order, its current letters therefore enter only via P. The correction preserves that identity. Given the previous letters, the equation count applies on this subspace by elimination. The full scalar charge d applies just once by telescoping the losses of the filtered dimensions.

The rank counts and sign choices, grid factors, 45 correction steps and 4096 L1 proposals fit 2⁴⁸ copies of the worst bound. Adding the earlier root and product prices and the separate high correction fits 2⁻¹⁸¹. These tests use no prospective L2 mask. They are known before the 62 high readings. In the M marginal drop the high-comparison indicators and use the earlier marginal as in lastpair. In particular the second comparison is never asserted after conditioning on the exterior of M.
