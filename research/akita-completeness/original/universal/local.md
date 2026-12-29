# Local T₁ comparison by one aligned product and six-slot windows

Use the honest sampler of original/{StockSource,StockFold,Challenge}.lean. This is a written sufficient condition on the fixed native input M. It permits arbitrary queries and all root and L₁ search choices. Both tests below concern only M before sampling. There is no lower bound on its full row rank near 1024. In each test involving T₀ observations, the sufficient row test uses at most 23 native rows at a time. The more general scalar tests use at most 13 products' worth of field words. The conditions are sufficient, not universal.

## Conclusion

Use q=2³²−99, D=2048, R=F_q[X]/(X^D+1), and the 2560 big cells of the original setup U in R. The 1024 native rows give T₀=MU. Fix j in [0,512) before reading the tape. In S₂ the 60 cells at j+512i for 0≤i<60 include 27 or 28 cells from the T₁ block [15808,29888). Each is the pack of the radix-16 digits in a contiguous 128-word interval of a T₁ product t. Among these intervals let Y comprise all t≥65, and F the f intervals of t<65. The t's in Y, in the required order, are as follows.

| j | Y | f |
|---|---|---:|
| 0…63 or 448…511 | 104,68,72,76,80,84,88,92,96,100,108 | 17 |
| 64…191 | 93,69,73,77,81,85,89,97,101,105,65,109 | 16 |
| 192…319 | 82,66,70,74,78,86,90,94,98,102,106 | 16 |
| 320…447 | 71,67,75,79,83,87,91,95,99,103,107 | 16 |

Under the two tests below, the joint law of Y together with the data listed here differs from their marginal times independent uniform Y by <2^−243 in variation. This comparison works separately for every fixed j. It makes no assertion of a coupled replacement of Y at all j.

* Keep all independent proposal and point tables, T₀, U[0,32), the formal root B₀ and D₀ products and aQuotient₀, hence the entire S₁ including its suffix.
* Keep F. The selected L₁ mask and response, all E₁ openings, and L₁ consistency may all be retained since they use S₁ and independent data only. Stopping is handled as usual by intersection with reaching L₂. This comparison charges no L₁ selection multiplier.
* No assertion is made about the remaining T₁ readings or the later S₂ suffix other than consistency. There is no conditioning on L₂ passage. When extending uniform Y to raw radix-16 digits on nonnegative tests apply the density (2³²/q)^|Y| once, counting scalar words. Pack afterwards.

## Two tests

For the kth t in the table, numbering from zero, let C=[c,c+n) be an interval of big setup addresses as supplied by local.py and local.log. The first one is [44,61), n=17. All others have n=6. All lie in [32,256).

1. Arbitrary increments on C can be corrected for T₀ using only [1408,2560). Equivalently, the image of the restriction of M to C lies in the image of the far tail, checked separately over both CRT signs. This holds, for instance, when M has the same two ranks on the far tail as on the entire tape. For k=0 it suffices to lift on one complete CRT sign.
2. Use big output positions of the raw T₀ digit block, starting at zero. Product b occupies [11b,11b+11). A group g consists of 256 T₀ field words beginning at 256g in the undigitized list, occupying eleven width-256 planes in the digit list. Associate to any big interval all groups meeting it, including partial groups. Let A be the groups of C+256t−16768. For k=0 this interval equals C+1408r for one r in [0,8). Take O to be the groups of C+1408i for all other i in [0,8). For k>0 take all eight such i and also the raw groups of C+256u−16768 for preceding u in the table, omitting intervals wholly below zero. Require T₀[A] to be onto on the kernel of T₀[O], as a scalar linear map of the setup. In particular this holds if the native rows containing A are independent modulo the native rows containing O over each CRT sign. No requirement is made on independence among O rows.

The intervals C given in the log for k>0 are specified by the fourth number of each tuple, with length given by the third. A and O are disjoint even at the level of native rows. Their union involves at most 16 native rows and 104 groups when k=0, and at most 23 native rows and 93 groups otherwise. The final two rows in the second line of the table use C=[132,138) and [33,39), respectively. Thus t=65 uses only its raw half, t=109 uses only its raw half, and no chosen window ever meets the suffix in a preceding row. A preceding 65 in the last test contributes only fixed data there. These are integer checks in local.py. The tests can use different windows, provided the same geometry and rank inequalities are checked.

## Conditional rank proof

Fix a passing root mask and the independent points. This leaves the setup law unchanged. On each T₀ leaf impose the U prefix of length 32, formal D₀, root quotient and formal B₀, and F. All are now linear or affine in U since the root Z₀ and E₀ are fixed and the T₀ digits are known. The remaining setup is uniform on its affine leaf. S₁ is fixed, since the compression products use only that prefix. The T₁ products are therefore affine. It suffices that each Y interval is onto on the direction space after also holding its predecessors. All estimates of failure of this property are taken over T₀, before restricting to a good event.

For a fixed step choose a linear lifting as in the first test. The corrections have no effect on B₀, D₀, the compression prefix or T₁. They may affect the root high product, for which we impose the 2047 possibly nonzero upper coefficients explicitly. On each of these lifted directions the S₁ multiplier for the tested T₁ row on C is the raw digit array from A. A nonzero dual λ of the tested 128-word interval yields a nonsingular D by D negacyclic Hankel matrix Hλ on each big cell. Indeed in the perfect multiplication pairing the corresponding functional is a unit, by reversing and shifting its contiguous support to degree ≤127, smaller than the two CRT factor degrees 1024. This uses q of order 1024 modulo 4096. See extraction.py for the order check.

**Step k>0.** To estimate rank failure expose only T₀[O]. All B₀ multipliers on C are fixed, by the exact eight-slice layout of Stock.outerProduct. Earlier Y multipliers on C are fixed too. The constraints therefore impose at most

    2558 + 128(f+k) + 8·511

scalar conditions on the 6D directions, using 2558=2047+511 for the root quotient and formal D₀. The surviving directions are determined without A. If λ annihilates their output, testing the raw digits against all these directions gives at least

    s = 6D − 2558 − 128(f+k) − 8·511

independent scalar equations on the A digits by invertibility of Hλ. The second test makes the A field words independent uniform conditional on O.

**Step k=0.** Exactly one slice r uses the same raw groups as the target. Work on a single sign of the setup increments on C. Expose only T₀[O] as before. Impose all earlier requirements except the formal B₀ of slice r. This leaves dimension at least

    s = 17·1024 − 2558 − 128f − 7·511.

If λ annihilates the image after imposing the last B₀ constraint, a linear functional ν of its 511 formal coefficients exists such that λ plus ν annihilates the image before imposing that constraint. This is elementary extension of a functional from the image of the constraint.

For each big cell the action on the digits is now Hλ plus a block diagonal matrix consisting of eight identical 256 by 256 formal Hankel matrices of ν. The resulting map on single-sign directions is still injective. In fact write J for multiplication by X^1024 in coefficient order. It satisfies Jᵀ=−J. Bilinearity of the negacyclic multiplication pairing gives Hλ J=Jᵀ Hλ, so Hλ carries either eigenspace to the opposite one. The block diagonal matrix commutes with J and preserves the eigenspaces. Their intersection is zero. Thus the sum cannot kill any nonzero vector in the chosen eigenspace. This argument requires the *actual* alignment of the eight consecutive degree-256 slots of each big cell. It applies to all ν, including zero. Hence at least s independent equations on the A digits are necessary.

**Pivots.** In either case the conditional uniform A field law extends to the centered 32-bit grid at density <2, as A uses at most 2D words. Its radix-8 digits have ten independent low planes and a conditional top uniform on four out of five possible values. Select scalar pivot coordinates in the equations independently of these digits. If a word has h>0 low pivots and no top pivot, fix its remaining lows and allow up to five choices of the nonpivot top, at cost ≤(5/4)·8^−h≤2^(−8h/3). With a top pivot, the cost is ≤8^−h/4. The method fixes all nonpivots before solving the equations, as in original/rank/donor.md, so these bounds multiply. For k>0 use two bits per pivot. For k=0 at most 13·256 pivots are tops. The price in bits after union is therefore at least

    2s − 32·128                                  for k>0,
    floor((8s−2·13·256)/3) − 32·(128+511)       for k=0,

before density. Each is ≥250 by local.py. A union even over 45 tests costs <2^−243 including density. On good affine leaves the joint target is onto by successive lifting, so its conditional law is exactly independent uniform. Integrate the good leaves and bound the exceptional mass once. The two conditioning operations in this argument have different purposes. The final affine comparison holds after T₀, while the failure estimates average over T₀ after exposing only O.
