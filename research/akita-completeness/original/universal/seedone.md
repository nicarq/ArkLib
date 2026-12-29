# A single small sign of rank one at high seed rank

Use the original fp32 process of StockSource.lean, StockFold.lean and Challenge.lean, the weak lift of suffix.md or the extension of damaged.md, and the good-path experiment through tilt9.md, including keep9more.py. Work before T₂ except for the 26 low products needed to keep row 9, and hold the high setup slots as in that comparison. In particular hold Y₉ and the eight outputs called V there. No other T₂ or D₂ rows are held. The incidence here is per fixed nonzero output frequency, for use in the complementary terms of seedprice.md. Run seedone.py.

Use ordinary ring R of degree 128. Represent the frequency λ on the 6 by 8 response products by small-ring multipliers under a perfect Frobenius pairing. Assume the matrix of multipliers has rank one on one small CRT field L and vanishes on the other. Thus on L it factors as αᵢβ_b. Pick i with αᵢ nonzero. The scalar rank d of Πλ on increments of big slots [16,256) preserving the fixed 65 T₁ equations F, **before any other restrictions**, equals that of the list

    P_j(u) = Σ_b β_b u[512b+j] in L,    0 ≤ j < 512.

Here the index in brackets is that of an ordinary 128-word setup cell reduced to L. The equality follows from the perfect trace pairing on L and invertibility of packing. The ambient scalar dimension of P is p=32768. Use d*=d on a weak lift. Under damaged.md one may take d*=d−2048, or d*=d if the first three native blocks are not exceptional. These ranks depend on the fixed request, root proposal and λ, before the setup and remaining masks.

Consider the event that λ evaluated on the response products annihilates all setup directions in this observation kernel. On the common good submeasure through the cited comparisons its **unweighted** mass is below the indicated powers of two, in addition to the common discarded mass already paid outside any frequency sums. The estimate works with any independent prospective L2 masks, including off-passage extensions with the actual balanced low plane and arbitrary higher planes determined within each column. Use actual L1 selection or a fresh proposal as in tilt9.md.

| lower bound on d* | bits saved |
|---:|---:|
| 29300 | 10370 |
| 28640 | 9050 |
| 27252 | 6250 |
| 26680 | 5100 |

The estimate also applies when more directions are available. No condition on the independence of the F rows or the point is added. This is an estimate at one frequency, not a common exceptional set over adaptive λ.

## Directions and observation order

Use only the directions on [16,256) preserving F, the 45 further T₁ products and the upper product with z₁. As in complete.md, after the T₁ readings, preserving that upper product suffices for the true A₁ value and is equivalent to preserving the entire formal product with z₁ because its reduction is a combination of T₁. In addition impose the following scalar equations on the directions.

* Preserve the 511 formal D₀ equations, 255 formal equations on the first root Y compression, 511 formal D₁ equations, and two early formal B₁ products of 511 equations each.
* Keep the 26 low ordinary products needed for Y₉, and eight ordinary V products. The total through these two items is a=6651.
* Preserve the penultimate B₁ formal product, for 511 further scalar equations. Call the resulting direction space K.
* Finally preserve the last B₁ formal product L₃, using subscript 3 for the slice starting at T₁ row 82.

The lift and B₀ correction of keep9.md and tilt9.md then give actual directions of the required kind. With all first 16 big slots fixed the other compressions are unchanged. The observations establishing these directions use the actual product multipliers. The high prefix [256,640) is held throughout. The common exceptions of the earlier comparisons are taken once. Below we use their unrestricted majorants to assess the **additional** λ-dependent incidence. Uniformity conditional on a passed test is never used.

## Preserving seed rank through the 45 products

First impose those 45 products on the F-preserving directions. Except at the prices below this loses at most d−d* from the rank of P. For this step no preliminary formal equations are imposed. Apply the pivot test of suffix.md in order 65,109, interior other than 66, then 66, adding P=0 to the direction restrictions in each test. Under damage one may skip testing 65, imposing this map directly at scalar cost 2048. Its multiplier on the later tested directions stays fixed when the relevant fresh digits change.

Use the old windows except that 109 uses [16,126) and 66 uses the enlarged window of keep9more.py. On the window for 109, the changing T₀ groups are internal to 109 and do not affect 65. The variation of the true root upper quotient on that window is absent as in suffix.md. The preliminary D₁ equations have not yet been imposed. Interior windows tolerate deletion of up to 22 positions from damaged.md, with both 109 and 66 untouched.

For a dual on one big sign, restrict directions to that sign. Adjacent ordinary chunks eight apart inside a big slot are proportional by a fixed prime-field scalar, because on that sign X¹⁰²⁴ is a square root of −1 and the opposite component vanishes. Thus the 512 equations P=0, each of dimension 64, cost at most p/2 scalar dimensions on that sign. For a dual on both signs they cost at most p. On an n-slot window after at most h preceding big reduced products, with s active big signs, the transpose rank on the fresh digits is at least

    s (n−h−16) 1024.

This uses invertibility of the nonzero dual multipliers on the chosen signs. At two bits per pivot the surplus over 32768s bits is ≥24000. Add at most three choices of sign set per product. A successful test permits the new equation to be corrected without changing P, proving the rank assertion.

## The A₁ loss is at most 127

Consider T₁[66] and the entire upper product jointly, after all other reduced products, still requiring P=0. Use the anchor transposition of suffix.md with the prospective L1 mask. The pair of duals maps linearly and injectively to a width-2048 Hankel matrix, with a common invertible mask action on the varying source. The 224-slot window leaves at least 115 big dimensions before P, hence at least 115·2048−p scalar dimensions in the kernel with P. This kernel is invariant under simultaneous signed rotation of all big slots by 128 coefficients. The earlier ring constraints commute with the rotation, and the 16 consecutive P outputs within each block rotate with the same sign convention. This is why the preliminary equations were deferred.

For Hankel rank r between 128 and 255 use all m=16 rotations by chunks of size 128. For 256 through 511 use m=8 rotations by chunks of size 256. The m tests together are injective on whole slots. Indeed, by rank/tile.md, the kernel is divisibility by a homogeneous form of degree r. The finite factor is coprime to X²⁰⁴⁸+1. Comparing each polynomial to its next rotation shows that the finite factor divides every wrapped chunk, using the identity in complete.md. An infinity factor forces the corresponding high zeros of every rotated polynomial. Since the total degree of the form is at least the chunk length, every chunk vanishes. If the multiplicity at infinity alone reaches the chunk size this is immediate. The m individual ranks on the invariant kernel are equal, so each is at least (115·2048−p)/m. For r≥512 use 115r−p by the big-sign estimate of suffix.md. Indeed one big sign gives 115 times its one-slot image dimension by projection to free slots on that sign. Quotient each output by that image and project the other sign to its own free slots to get the remaining dimensions, as in suffix.md.

Use the common coordinate choice of complete.md after the anchor mask, with at most 22r top letters. For the displayed rank lower bound R the bit price is at least max(2R, floor((8R−44r)/3)). The sum over at most 2q^(2r) duals at each rank r≥128 is less than 2⁻¹²⁹⁰⁰ before the common density and L1 factors.

Here is why a subspace of these surviving Hankel matrices has dimension at most 127. Each nonzero functional has a minimal homogeneous divisor G of degree equal to its rank in the sense of rank/tile.md. For two such functionals let H be the least common multiple of their divisors, of degree at most 254. Every combination annihilates multiples of H. For any irreducible factor f of H, the pair cannot both annihilate multiples of H/f, by minimality and the kernel description in rank/tile.md (extend each multiple to the middle degree if needed). Thus at most one parameter in a pencil of the two annihilates multiples of H/f. Avoiding at most 254 parameters gives a combination whose minimal divisor is exactly H. Taking a functional of maximum rank proves that all the others have divisors dividing its divisor. Annihilating all multiples of this single form imposes membership in a space of dimension its degree. This proves the claim, including a zero space.

The deficiency of the joint T₁[66], upper map on P=0 is consequently ≤127. Since T₁[66] itself is onto there, the additional reduction of P-rank upon imposing the upper after all T₁ is ≤127. This estimate is before the a+511 scalar equations above. All of these transposed rank tests are on raw T₀ digits and unrestricted earlier observations, as in suffix.md. In particular no upper quotient value is assumed fresh after P is observed.

## Low pivots are spread through the seed

View the dual coefficient list for the P outputs as 512 entries of L under a trace pairing. Take the annihilator N of the P-image after just F and all 45 T₁ products, so dim N≤p−d*. Order the entries by j. Let bⱼ denote the increment of scalar rank on projecting N to the initial segment ending at j. In each successive 16-entry block the bⱼ are nonincreasing. In fact after projecting away later blocks and setting earlier blocks to zero, the resulting block space is invariant under signed one-chunk rotation. The projection to positions 1 through h has the rank of the projection to 0 through h−1. Submodularity with the prefix of length h gives concavity of the prefix ranks. This reasoning does not assert independence among the 16 positions.

Use the 170 private triples from seedprice.md in row i, with lows j=3k−512i and j+2<512. Within a block the low residue is f=(i−16·block) mod 3. For a prefix of length n the number on this residue is at most (n+2−f)/3. Summing this inequality against the successive differences in the nonincreasing sequence, using bⱼ≤64, shows that the sum of bⱼ on the low list is at most

    floor((p−d* + 2112)/3).

The 2112 bounds Σ 64(2−f) over the 32 blocks. If N is enlarged by t scalar dimensions, every increment can only increase and their total increase is t. Thus the displayed bound increases by at most t. This applies to the annihilator after passing to P(K) with t≤127+a+511.

For a fixed affine translate of such an enlarged N, keep all grid letters except those of X₂ row 26 at the 170 private columns k. Each is an independent raw T₁ digit cell of the last slice. An arbitrary fixed affine translation may depend on all the retained data. At j the dual coefficient list is the sum over response rows of the projected packed digits times their α multipliers. Reveal the 170 columns in increasing order. At a new low j every earlier entry has already been fixed. Conditional on the past, the allowed entry is in an affine space of dimension at most the corresponding increment b′ⱼ of the enlarged N.

By terminal/finish3.md the conditional low digits given an attainable parity are independent, each uniform on eight choices. The low sign projection after Stock.pack is an invertible transform of 64 independent logical pairs x_h+εx_(h+64), ε²=−1 the chosen sign. Indeed for h=4u+l write these pairs as w_l for fixed u. The projected output is w₀ for l=0, and w_l−εw_(4−l) for l=1,2,3, with a permutation of indices. The transformation is invertible. The 64 possible values per pair are distinct since a short difference with x+εy=0 would have x²+y²=0 modulo q and hence as an integer. Multiplication by αᵢ is invertible. Thus an affine subspace of codimension c costs at least 6c bits by solving for c paired coordinates. No independence from the higher digits of this column is required. Multiplying the conditional bounds gives the saving

    B = 6 (170·64 − floor((p−d*+2112)/3) −127−a−511)

before the last slice. An additional t scalar restrictions on the setup directions cost at most 6t bits here.

## Absorbing the final B₁ slice

The direction kernel K is independent of the last slice's raw Y digits on the keep9more comparison. In particular the penultimate B₁ multiplier stops at product 82, exclusively. The observed X₂ suffix and the earlier products needed for Y₉,V are retained on the comparison. If the response functional annihilates K∩ker L₃ then on K it equals μL₃ for some scalar dual μ on this slice. For μ=0 use the preceding B bound.

Let r be the Hankel rank of nonzero μ. Necessarily μL₃ vanishes on K∩ker P. For r≥64 test on [16,224), all fresh in this slice. Apply complete.md with 110 big equations and b=a+4095+511+p other scalar restrictions. Use the full formal z₁ product, which is independent of these Y digits. The rank on the grid is ≥8(208−110)r−b and costs four bits per pivot. Summing over ≤2q^(2r) duals per rank gives <2⁻¹⁹⁹⁰⁰ before extension density. This bound needs no conditional low test.

For 1≤r<64 the 170 chosen columns occupy positions 320+k in ordinary cells relative to the last B₁ slice, by Stock.outerProduct and Stock.foldParts. They touch ≤86 degree-256 chunks and ≤12 big slots. Delete those big slots from the 208 and test μL₃ on the remaining directions in K∩ker P. The shortening and rotation argument at the end of terminal/keep9.md applies with n≥196, c=128 and the enlarged b. Indeed P=0 consists of complete reduced width-128 equations (one sign, equivalently multiply by the corresponding idempotent), and here the homogeneous degree is <64. The resulting rank lower bound is

    R = 8(196−110)r − floor(br/128).

This test concerns only the other grid letters. Condition now on all other data. On the whole K restrict the directions further by annihilating the action of the given Hankel matrix on the ≤86 touched chunks. This costs at most 86r dimensions. On this smaller space μL₃ is completely fixed, so the remaining affine condition on the P dual coefficient list has the preceding low probability ≤2^(−B+6·86r), also valid if the affine set is empty. The first probability costs 4R bits before counting the μ. The combined price over all these nonzero small ranks is <2^(−B−770). The use of different sets of letters for the two steps is essential.

All probability calculations in this last step and the low calculation use a single grid extension. The earlier rank tests use the corresponding T₀ extension instead. The factor four in the script covers the separate densities and prospective-mask allowances of tilt9.md and seedprice.md. With the tabled d* the inequalities are strict. No weighting by a successful rank test is used to obtain an independent grid.
