# All intrinsic donor tests for every repeated nonzero native block

Use [swaporder.md](swaporder.md), [fiveplus.md](fiveplus.md), [fourlate.md](fourlate.md) and [initial.md](initial.md). Fix any nonzero native block repeated identically in all 1024 positions and any ordinary query. No restrictions are imposed on the 512 packets. There is a selection of the donor for row 9, made from the input and returned root proposal, with the following properties on reaching X₂ except on joint mass below **2⁻¹⁵³**.

1. X₂ row 1 is nonzero, and row 8 escapes rows 0 through 3.
2. Either X₂ rows 16 through 22 vanish or the selected row s among them escapes rows 0 through 9.
3. X₂ row 15 escapes rows 0 through 9 together with rows 16 through 22.
4. X₂ rows 23 through 29 are jointly independent modulo rows 0 through 22.

Each assertion holds on both degree-64 signs. These are intrinsic properties of the actual X₂ row matrix. They do **not** show that its products can be varied through earlier observations of the setup. The last section gives the conditional implication through the level-3 image and outer reductions. Its hypotheses on the actual setup directions remain unpriced. See [repeatall.py](repeatall.py).

## Selecting the donor

Write Mᵢ for the 2560 native polynomials, F[t] for the X₁ multiplier row of index t<65, and m for the aggregate of one proposal of 1024 root masks evaluated at X³². Exclude m=0 by [aperture.md](aperture.md). Every nonzero Mᵢ then gives a nonzero response slot on admission, by the short unit property of Mᵢ and injection of the aggregate into the big ring.

Call a reading F[t] available if it varies freely in the big ring through T₀ and the eleven setup sums by residue modulo eleven on [0,1408). These are linear conditions using the returned root proposal and fixed native table. A nonzero F[t] always suffices if a native column beyond 1407 is nonzero. Correct the sums using positions in [256,1408), then restore T₀ in the exterior. It also suffices whenever two native entries at positions congruent modulo eleven in [256,1408) differ. One can make opposite changes there, since a nonzero difference of short native entries is a unit.

For an available t in 4 through 60 choose

    s=min(22,16+floor((t−4)/8)).

Use the last half on [0,64) if t<60 is 4 modulo eight, the first half on [960,1024) for t=60, and the whole product otherwise. The proof in swaporder.md applies unchanged for this larger range of t. In particular it uses only the restriction to X₂ rows 0 through 9, and at most four slots of unknown root high digits on a whole product. The charge is below 2⁻¹⁰⁰⁰ after the selection. If every F[t] in this range vanishes, then X₂ rows 16 through 22 vanish, and no donor is needed.

In the two easy restoration cases above take the greatest active t if any. Consequently for s≤18 all raw entries in X₃ row 9 from rows larger than s are zero. It remains to consider M zero beyond position 1407 and periodic of period eleven on [256,1408).

## A nonzero periodic tail

If the periodic tail is nonzero, the multiplier rows F[28], F[29], F[30] are three consecutive windows of a nonzero period-66 stream. Each has length 256, with shift 256 between successive windows. They depend only on native positions wholly in the periodic interval. After correcting the eleven sums, preserving T₀ imposes at most one further big equation on the free prefix. If none of the three readings is available, each of the three nonzero rows must therefore be proportional to this equation on at least one big sign. Two are proportional on the same sign.

This makes a shift by 256 or 512 of the period-66 stream act by a scalar, because every residue is seen in each window. Each shift has order 33 and generates all even shifts. The scalar has order dividing three since 11 does not divide q¹⁰²⁴−1. The order-three case is impossible by the Gaussian short-digit argument in [packetphase.md](packetphase.md). Explicitly, a nonzero pair a+ιb and its shifted value c+ιd would satisfy the homogeneous third cyclotomic equation. The corresponding Gaussian integer has squared norm at most 9·32²<q, hence would vanish, requiring a primitive cube root in the Gaussian rationals. Thus the stream has period two by short injectivity. For a nonzero fixed native column in the tail the six response digits at each coefficient are x,y,x,y,x,y. The response would be divisible by 4161, costing below 2⁻¹⁵⁷ over all proposals by packetphase.md. Otherwise choose any available one of these three readings, giving s=19.

## No tail

Suppose M is supported on [0,256). Now F[6] through F[59] vanish. The only candidates in the required range are 4,5,60. A nonzero F[t] is available precisely when on both big signs its multiplier is independent of M on the prefix. The eleven sums can be restored with no further effect on T₀.

First suppose some nonzero Mᵢ has its full six slots in either row 4 or row 5. Choose just one such i from the fixed data and its row t. If F[t] fails on one sign K, its multiplier is ρM there. Recombine the six slots of that i to get

    m Mᵢ = ρ Rᵢ,

where Rᵢ is the fixed recombination with weights 1,8,…,8⁵ of the six corresponding entries of M on the prefix. The left side is nonzero even on this sign, so Rᵢ must be nonzero. Choose a nonzero native prefix position c. The slot F[t,c] on this sign is m times the fixed nonzero scalar MᵢM_c/Rᵢ.

In K the aggregate ranges in the 32-dimensional base-field space spanned by 1,X³²,…,X⁹⁹². These 32 powers are independent, and X¹⁰²⁴=±ι accounts for the other 32 aggregate coefficients. Therefore 32 determining base-field coordinates of that slot suffice to recover m on the sign. Each has at most 8² choices by the signed radix-eight pairing. The aggregate integer coefficients are recovered by shortness since 2·4096²<q. There are at most 8⁶⁴ possible aggregates on that sign. Sum over both signs and 4096 proposals using the maximum atom modulo 256 in aperture.md. Off this exception s=16 is available.

Otherwise the only native positions able to affect F[4],F[5] are 170 and 213, crossing row boundaries. Their contributions are confined to local positions 0,1,2,3,254,255. If either F is nonzero, the relevant nonzero native position 170 or 213 rules out proportionality on either sign, since the F row vanishes there. Use s=16 again. In both cases of s=16 all entries of X₃ row 9 at offsets [64,464) vanish, but an endpoint from F[60] is allowed at [464,512).

Finally, if both response rows vanish, M is supported on [0,171). Every other nonzero native position would necessarily have a nonzero response in one of the two rows. If F[60] is nonzero its period-eleven opening multiplier has a nonzero slot beyond 170. It is available by independence on both signs, so use s=22. Otherwise all seven rows vanish.

Together with swaporder.md and fiveplus.md these cases prove the intrinsic assertions. The checker adds conservative allowances, without treating the cases or the different marginals as independent.

## Conditional later projection using low donors

Keep the pre-T₂ directional tests and reserve method of swaporder.md, still adding exterior rows in order 6,7,9,8,11,10. For s≥19 no changes are needed. For the zero alternative drop row 9 throughout, using the reserve for s=20 and leaving the extra positions idle. Its eight T₃ products are identically zero. Both B₃ and D₃ tests remain available by [last22.md](last22.md). For s≤18 use the following positions and bands for row 9. The earlier products held fixed are the same as in swaporder.md.

| s | interior bands | interior positions | exterior band | exterior positions |
|---|---|---|---|---|
| 16 | 6–9 | [32,64) | 5 | [24,32) |
| 17 | 3–8 | [88,136) | 5 | [104,112) |
| 18 | 3–9 | [168,224) | 6 | [192,200) |

For the interior comparison require the products on those bands jointly free through the earlier products. For the exterior require the one product through the earlier products and all other bands in row 9. The exterior proof is unchanged, with reserves checked in the script. In the interior high test use [272,464) instead of [272,512) for s=16, requiring the same C₀, second D₂ and six response projections on that smaller interval. The other high pivots all fit in the smaller interval as well. For all these low cases add the high interior rows 6,7,8,10 on a window where row 9 vanishes. There is no loss of an additional pivot in the tests of these high rows.

For s=18 add interior row 9 on [168,224) through C₁ and the first D₂, correcting all high products on the high window. The 56 independent cells give a one-sign surplus of at least 4(56·64−255−128)−2048. Impose its additional 128 scalar equations when subsequently testing interior row 11 on [168,256) with fresh binary cells. The one-sign surplus is still 88·64−255−128−128−2048>3000. Thus the first D₂ and C₁ corrections on this interval can preserve both rows, and D₃ is unchanged.

For s=17 add interior row 9 after both D₃ equations in the rank proof. Row 9 vanishes on all of [168,512), so the row-11 and earlier high corrections remain valid. On [88,136) impose C₁, the first D₂ and the second D₃ directly. The first D₃ is absent. The second D₃ uses only openings of X₃ rows 0 through 7 there, hence its coefficients are fixed in the donor comparison. Use the actual L3 point table, independent of these images before selection. The one-sign surplus is 4(48·64−255−128−128)−2048. All other changes are corrected on [168,512) as before. The row-9 correction preserves the first 64 cells. The two-sign surpluses in both cases are larger.

For s=16 all rank proofs for the other interior rows and D₃ can be performed with [32,64) fixed and changes in [464,512) zero. They therefore preserve row 9. For changes on [32,64) first correct the earlier H₀,H₁ maps on **five** cells, strengthening the eight-cell hypothesis of [beyond.md](beyond.md) only for this s and the possible additional C₁ obstruction on at most one more cell. The twenty-six further cells are freely prescribable, with a fixed linear section on these 32 positions depending only on H₀,H₁ and C₁. All later high and intermediate corrections can be made without changing row 9. In particular D₃ and the other interior products can be restored, and the exterior tests leave this prefix free.

For this case include the interior row-9 equation in the first compression tests on these 26 cells. First, to get all T₃ products, test it jointly with the two first L2 reductions. Then, to get the first L3 reductions, test it jointly with all four reductions as in beyond.md. The correction maps used on [32,64) are fixed before all the tested digits. The binary lists are independently extended to full grids by reversing the reduced outer comparisons. For the second test this first uses B₃,D₃ through all T₃, already obtained with the first test. After the B₂,D₂ reversal use the four-product T₂ comparison of the selected donor, retaining any corrections on the six other cells of [32,64) by fixing their digit letters on that grid. All four products together cover exactly these 32 ordinary cells. The first and second tests are separate marginal costs, with prior success indicators discarded after their implications.

On this grid there are at most five fresh multiplier cells per step, each of maximum atom at most 2⁻¹²⁸. Use the joint contraction count of beyond.md on the 26 free cells. From dimension at most 640, eighteen successful steps reducing d to floor(5d/6) leave at most 22 dimensions. Allow one failure in nineteen attempts. The pair cost is at most binom(19,2)·25·2⁻²⁵⁶. The last seven cells cost at most q²²·2⁻⁸⁹⁶<2⁻¹⁹². This argument does not assume invertibility of a corrected multiplication on a single setup cell.

The additional rank costs fit the original beyond.md allowance, or one may allow a joint conditional loss below 2⁻¹⁵⁴ including the new reductions. All directional hypotheses are on the actual earlier affine maps and are separate from the unconditional intrinsic assertions. In particular the five-cell H test in the sparse case has not been priced.
