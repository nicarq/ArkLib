# Upper tails of the actual low energies

Keep the fixed honest input and query, the shared ideal setup, the original coins and the unnormalized reach convention in [the statement](README.md). These bounds also hold on the one-proposal law through L0 and L1. Use the low extension across L2 failures. Each probability in this note means joint mass with reach through L1. Each bound can be further restricted to arbitrary events, including those involving the common point, images and masks.

## At one actual S2 and one side

Write binary for physical residues in {0,8} modulo 16. Work at one p before the L2 proposal. Suppose some packed input vector y is not binary. Use that block's mask, holding all other blocks fixed. In the length-128 negacyclic ring modulo 16, y divides 8 by the 1+Y argument of pooledcost/twosides/local.md. Indeed extracting the maximal common power of two costs at most four and a polynomial with an odd coefficient divides two.

If L(p)≥14336−δ, an output coordinate with low digit different from −8 costs at least 15 times its weight. Given i such exceptional sites of weight one and j of weight two, projection onto the other 128−i−j coordinates requires a fixed tuple modulo 16. The image contains every multiple of eight on these coordinates. Thus MaskParity.kernel_projection gives codimension 128−i−j for the homogeneous kernel on support parities. The affine test has at most 2^(i+j) possible supports. There is no sign multiplicity penalty. With B=2^98 the conditional probability is at most

    u(δ)=B^−1 Σ_{15(i+2j)≤δ} C(32,i) C(96,j) 2^(i+j).

In particular u(255)<9.05·10^−12, u(383)<5.86·10^−6 and u(479)<.041. This is a bound before any pass restriction. Arbitrary offsets from other blocks are allowed. In particular this covers an unmarked side whenever one input there is nonbinary.


## A signed count at fixed S2

The following refinement replaces u throughout by the smaller bound U from signeddefect.py.

If y has some coefficient not divisible by four, its multiplier divides four both modulo 16 and modulo eight. For any omitted set of k coordinates, differences of solutions at the other coordinates must have binary projections in a fixed k-dimensional subspace. Use the modulus-eight kernel and MaskParity.kernel_projection, now with target entries killed by two in {0,4}. Choose k positions on the mask that project this subspace injectively. Record the signed mask on those k positions. This record determines the entire mask. Indeed equal records first imply equal support parities. The difference of the two signed masks is now even. Divide it by two and use the initial equations modulo 16 to obtain the very same modulus-eight constraints on this new difference. Equal records force this difference to vanish modulo two as well. Its entries are zero or signed ones. There are at most 3^k records.

For a class of n output sites with at most m exceptions use

    D(n,m,r) = min over m≤k≤n of r^k C(n,k)/C(n−m,k−m).

The upper bound counts omissions of size k that contain all exceptions. Each solution is counted at least C(n−m,k−m) times. Multiply the incidence factors when counting both classes of weights, using a Cartesian product of omissions. PooledCost.DefectCover.ternary checks the incidence bound for r=3 from an injective assignment of the records on each omission. With d=floor(δ/15), the resulting probability bound is

    (B·2^31)^−1 Σ_j D(32,min(32,d−2j),3) D(96,j,3),

summing over 0≤j≤min(96,floor(d/2)). Here j is the number of weight-two exceptions. The denominator counts actual signed masks. The argument ignores every restriction on filling the selected k mask sites.

Otherwise y is a multiple of four with some coefficient not divisible by eight. The output residues modulo four are fixed by the other masks. Suppose s weight-one and t weight-two sites are nonzero modulo four. They spend at least 15(s+2t) units of loss. For the remaining sites any exception costs at least 48 times its weight. On each omission, now including all s+t forced exceptions, use the original support-only count with factor 2 per omitted site. Thus take the maximum over all feasible s,t of

    2^(s+t)/B Σ_j D(32−s,min(32−s,m−2j),2) D(96−t,j,2),

where m=floor((δ−15(s+2t))/48). Use the corresponding range for j. The incidence inequality is DefectCover.incidence. U is the lesser of u and the maximum of the last two bounds. At δ=255,383,479,575,659 it is below 4.43·10^−20, 3.88·10^−14, 3.08·10^−10, 3.84·10^−6, .001753 respectively.

## Binary inputs

When every input vector is binary divide by eight and work over the cyclic binary ring F₂[Y]/((1+Y)^128). Let R be the largest dimension of the cyclic span of any input. A vector generating dimension d has order 128−d at 1+Y. The ideals are nested. For R≤m a power of two, every vector, the response, and its difference from all ones have period dividing m by multiplication by 1+Y^m.

For R≥r a power of two, fix a block attaining R and fix all other masks. A specified response forces the mask parities of the shifts in each class modulo r, since the kernel of its multiplication map is the ideal generated by (1+Y)^R. For one prescribed parity vector use the full shell as a nonnegative upper count. With c=128/r and E,O the even and odd terms of (1+x)^c, this gives

    q_r = max over a=0,...,r of [x^31] E(x)^(r−a) O(x)^a / B.

For r=8,16,32,64 with r≤R<2r, allowing equality at the top endpoint, the number of possible near-cap outputs is at most

    Σ_{i+2j≤floor(δ/(64·(64/r)))} C(r/2,i) C(3r/2,j).

A block of 2r repeats 64/r times and contains r/2 weight-one positions. Each exception costs 64 times its weight. Through δ=659 the products of these counts with q_r are below 1/16 for r=8 and .002955 for all larger r.

For R≤7 the response is eight-periodic and through this threshold must be all ones. If R=4, prescribe the four parities modulo four. If 5≤R≤7, the coefficient at degree four after Y↦Y+1 is fixed as well. It is the parity on classes 4 through 7 modulo eight. Indeed (1+Y)^8=1+Y^8 and the fourth coefficient for exponents 0 through 7 is one exactly for the last four. Count every eight-class parity vector under the actual colex layers, multiplying even or odd free-position polynomials in each class after subtracting its forced parity. Add counts with the same prescribed values, then divide by B. The maxima for the two cases are below .125000001 and .062500001 in signeddefect.log. No independence of parity bits is used.

## An ordinary missing side

For the same regions as proof.md the selected probability of L(p)≥13677 is at most .298955862. Work before the L1 selection factor.

For Q1 use the separate bound of consistency.md, paying .000061+.126+U(659). For other groups, when a live T1 or early B1 comparison is available use it before testing S1. A singleton chosen to avoid the terminal pad is binary with probability at most .126 by the uniform field-word estimate including its local error. Adding U(659) suffices.

Otherwise fix S1. If a low source has any active singleton lane, for the case of exclusively binary inputs with R≤4 the eight outputs on that lane must be a common zero or eight. They occupy the same physical class modulo four. Fix a nonzero multiplier row in this lane, leaving its L1 mask free. If it has a coefficient not divisible by four, the fixed translate test modulo eight has eight pivots and costs at most .235 as in proof.md.

Now let that row be a nonempty pattern of −4 coefficients. The common-output test costs at most .314 by SevenSupport.probability. If the pattern is nonconstant, at least eight shifts read a proper nonempty subset of the eight times. In fact each transition is read across seven possible shifts, and at least two distinct transitions give distinct sets. If any such shift is chosen, flipping its sign changes a proper nonempty subset by eight, so the conditional sign probability is at most one half. Missing all eight shifts has probability at most C(120,31)/B<.156 by the full shell count. Hence the common-output test costs at most (.314+.156)/2. On the all-ones pattern, adjacent differences of the eight outputs fix the seven intervening support bits. Only the new shift changes wrap in each difference, and its signed coefficient doubled is eight modulo 16. For any prescription the support count is at most C(121,31), giving probability below .210. This proves the .235 bound in every case.

On the complement of this necessary condition apply the fixed-S2 bound .062500001 for all remaining cases, including the nonbinary ones. The resulting active-branch upper is below .282813.

If no low singleton lane is active, all low cells have zeros at their singleton sites. For E1 on this fixed S1, any variable singleton gives .126+U(659) by the fresh-point argument. Otherwise the singleton sites of those cells cannot equal eight by the Boolean-vertex argument of proof.md. Bits and padding have the same property. Thus, for binary inputs with R≤16, all such cells vanish. Their periods divide sixteen and the singleton sites include the first sixteen consecutive positions. The only possible nonzero cells are the four carried-middle and four high inputs. Write C for the sum of their singleton fractions at eight.

For R≤3 a rank-one nonzero cell already requires C≥1. At rank two or three at least two cells of highest rank are necessary for an all-ones response, since multiplying by an odd-weight mask preserves the order at 1+Y. Each such nonconstant period-four input has two ones in four positions, by its even parity on that period. Thus C≥1 is necessary. For R=4 a nonzero cell gives C≥1/4 and its probability bound .125000001 fits this. For 5≤R≤7 use C≥1/8 and .062500001. For 8≤R≤15 use C≥1/16 and the preceding period-sixteen bound. All other cases cost below .002955. Hence in this branch the ceiling .002955+C suffices on averaging the point and L2 masks. Integrate C at fixed S1 using E C≤.296001 from proof.md. The exact calculations in signeddefect.py retain the unrounded largest binary bound before taking the L1 factor. All classifications use fixed S1 except the explicit uniform Q1 calculation.

## Near-cap pairs without a coverage assumption

For any nonzero root choose any active B0 slice b. Write a=(6+b) mod 8. Its negative bit planes occupy row 109 of S1 in columns c=152+floor((6+b)/8)+v, 0≤v<32, times 16a,...,16a+15 in all sixteen lanes. This is the placement of pooledcost/twosides/bits.md. For each such c and k, the side p=(48c+k) mod 1024 belongs to column j=3p mod 512. These are all 512 different columns. For each fixed j the packet index k=(171j) mod 16 is the same for any b. Only the side can differ. At each plane the 16×16 bit matrix is dominated for a nonnegative test of those bits alone by independent fair bits at density ρ=(2^32/q)^256 plus exceptional mass 2^−12000 by pooledcost/twosides/setup.md. Other entries may be arbitrary functions of these bits.

At the selected side consider its L1 low cell from c. For its packed physical residues to be binary, every logical response must be zero modulo four, since the singleton entries themselves are binary and in a pair both twice-inputs are sums or differences of binary residues. Fix all L1 masks other than that of row 109 and fix S1. Let W be the binary matrix mapping the support in that row to the 128 parities of the packet of logical outputs. Its rows are eight consecutive translates of the sixteen binary multiplier lanes. If W has R independent columns, then the signed-mask probability of the required congruences is at most

    P_R = B^−1 Σ_{j=0..min(31,R)} C(128−R,31−j) 2^−j.

Indeed, remove the R pivot shifts. The remaining signed positions determine the pivot support by reduction modulo two. Then subtract the contribution from all positive pivot signs and divide the remaining modulo-four congruence by two. This uniquely determines which hit pivots had negative signs by the same independent columns. For j hits on the pivots at most C(128−R,31−j)2^(31−j) records remain, out of B·2^31 masks. PooledCost.PivotSigns.signed checks this count under the stated deletion injection. If at least one pivot must be hit, omit the j=0 term and write P_R^+.

Let r be the rank of the chosen 16×16 bit matrix. The initial sixteen lanes span dimension at least r. Either the first eight translates span dimension at least r+7, or the span stops growing and equals the full cyclic span. In the latter case, if the full dimension is at least 16, W contains the entire period-16 subspace by the cyclic ideal chain. Thus it fixes the sixteen shift-class parities and q_16 from the preceding calculation suffices. When the full dimension is below 16, each of the sixteen lane polynomials is killed by (1+Y)^15. This sum of sixteen consecutive translates forces every lane to have even parity on the chosen interval. The grid probability is 2^−16 and, at dimension at least eight, use q_8 as well. When the full dimension is below eight, each chosen lane is periodic with period dividing eight, costing at most 2^−128 on the grid.

Use the exact rank recurrence for a fair binary 16×16 matrix. A new row at rank r has 2^r choices that maintain that rank and 2^16−2^r that increase it. Thus the upper bound on this cell being binary is

    ρ [ E_grid max(P_(r+7),q_16) + 2^−16 q_8 + 2^−128 ] + 2^−12000
      < .002161448.

Adding U(δ) suffices for L_j≥28672−δ since the chosen side must be within δ of its cap. At δ=479 this gives at most .002161448 per pair. peak.log includes the same bounds after the factor 1/(1−15·10^−10) for L1. The L0 law is integrated on passes with its true coefficient probability, as in assembly.md. No event depending on other parts of the setup was used in the bit comparison.

## Many large pairs

For one c, suppose t packets have a binary packed cell. Outside the event that the selected 256 bits are all zero, at least one of the sixteen row-109 lanes has an odd coefficient and divides two modulo four. The needed congruences on any fixed t packets force 8t independent support constraints by MaskParity.kernel_projection. After deleting pivots there are at most Σ_{j=0..min(31,8t)} C(128−8t,31−j) possible supports. Write P'_r for this count at r pivots divided by B. There are 32 choices of c. Therefore for at least 32(t−1)+1 pairs at energy ≥28672−δ the raw upper bound is

    32 [ C(16,t) P'_(8t) + ρ 2^−256 + 2^−12000 ] + 512 U(δ).

The all-zero plane test removes only one cause of a missing odd entry. An odd coefficient outside this plane is also harmless. The 512 U(δ) charge covers every instance with a chosen cell that is not binary. With t=10 and δ=255 the selected bound is below 2.243·10^−10. See peak.log.
