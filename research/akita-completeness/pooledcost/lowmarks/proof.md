# Ordinary low channels

Read source paths relative to the [research root](../../README.md). Work with the law of historymass/README.md and pooledcost/quotient/README.md. Fix the input, query and pre-setup choices including a passing L0 draw. Let p=16g+k with 0≤k<16. In ordinary regions of pooledcost/quotient/reached.md, including Q1 groups 12 and 13 and the early B1 groups 22 and 23, the new bounds are

    E L(16g+k) ≤ 14336−3624 = 10712
    E sum over k of L(16g+k) ≤ 16(14336−4236) = 161600.

The individual bound also applies on the latter half of group 52. The expectation integrates the common setup, fresh L1 masks, point and prospective L2 masks. Stops may be counted as zero. There is no rank, periodicity, activity or query restriction. No bound below the cap is claimed at an arbitrary fixed S2.

Each side reads the same physical channel of 30 packed 128-vectors. Convolve each with its own block mask, using negacyclic wrap. Sum to z. Put d(x)=((x+8) mod 16)−8 and w_i=2−1[4 divides i]. Then L(p)=Σ_i w_i d(z_i)^2. Read L1 low slots at S1 columns c with 3c=g mod 64, at logical indices 16u+ℓ using times 8k+u, 0≤u<8. Use the extension across stops of pooledcost/quotient/README.md. Any competing stopping conditions are dropped on the nonnegative energy before calculating gains.

## Transfer from marks at fixed S2

Let G=14336−E_m2 L(p) before L2 selection. Read the exact 2^98 colex support law at weight 31 and the proof of pooledcost/quotient/counts.md, Disjoint sites and hinges. A mark in one packed cell uses one physical residue outside {0,8}, called ordinary, or one pair of physical sites with residues 0 and 8, called mixed. A residue 4 mod 8 can instead receive the special single-site treatment. All marks in one calculation are disjoint and in one cell. A logical digit outside {0,−8} supplies a mark within its packing orbit. This follows by doubling the two inputs to (a+b,b−a) if both outputs are hard and equal.

Use the lower bound G≥F(d,p',m) from that calculation for d ordinary, p' special and m mixed marks. marks.py counts all m simultaneously even in the presence of special sites. More explicitly, let g_t be the old integer saving for t nonbinary signs minimized over offsets and amplitudes, in units of 2^31. Put R=32·2^31. For x,y,v marks of the three types having every site free in colex layer (n,h), the unnormalized lower saving is

    Z(x,y,v) = R C(n,h)
      − Σ_{t=0..12,j} (R−g_t) C(x,t) C(v,j) C(n−x−y−2v,h−t−2j).

Use zero for invalid binomials. Any hit on a special or a single hit of some mixed pair guarantees saving 32 by averaging two offsets eight apart. In the latter case choose the first singly hit pair and exchange its chosen member. Every other sign and rotation can be absorbed into the offset. If neither case applies there are t ordinary hits and j doubly selected pairs. The old sign enumeration gives 32 from t≥13.

As in counts.md use every layer with n≥100. Bound the loss in Z relative to (d,p',m) by nonnegative slopes times d−x,p'−y,m−v in that order. For x at least max(0,d−128+n), y=p', v=m choose the maximum missing quotient. Extend to every y at v=m after paying the x slope, then every v after both. A site is omitted on an interval of 128−n output rotations of total weight at most H=2(128−n)−floor((128−n)/4). For a pair use 2H. Floor the sum of the layer gains, each clipped below at zero after paying these losses, divided by 2^(98+31). No shift symmetry is assumed in the probability law.

## Partition of a low cell

Fix S1 and the setup before the L1 masks. Divide the logical sites of one L1 low cell into twelve disjoint sets respecting the packing orbits, as follows.

| Number | Lanes within each group of four | Physical orbits per set | Credit weight |
|---|---|---:|---:|
| 4 | 4i | 8 | 2 |
| 4 | 4i+1 and 4i+3 | 8 | 2 |
| 4 | 4i+2 paired with itself | 4 | 1 |

In both paired cases the partner time within the packet is J(u)=u+4 mod 8. These are the 32 singletons and 48 physical pairs of law/prefix.hpp. For a self-paired lane the same orbit is read twice, hence the half weight.

Call a set active if it has any nonzero S1 coefficient across its lanes, rows and 128 times. Suppose one low cell has all twelve sets active. Choose it from S1. For each set, if some lane has coefficients outside {0,−4}, take that lane, and let N>0 count all such coefficients in the lane. Write D for the number of its eight L1 responses nonzero modulo eight. These give at least D marked orbits, or ceil(D/2) for the self-paired case. Use the ordinary credit

    h(D) = [0,3609,4973,5872,6500,6500,6500,6500,6500][D].

If all coefficients in the set are 0 or −4, its physical outputs are multiples of four. Unless all physical residues in the set are zero or all are eight, the set supplies either a special mark or a mixed pair. Give it 6500 credit then and zero otherwise.

At each realization the weighted sum of the twelve credits is at most 20 G. In credit.py the dynamic program keeps the greatest weighted sum for each (d,p',m). Each ordinary logical marker from a pair may be ordinary or mixed. Other nonzero credits give exactly one special or mixed mark. States reaching d=40, p'=10 or m=8 can be discarded, since each such subcount alone gives at least 6500 gain. The other 2947 states pass 20 F(d,p',m) ≥ their maximum. This uses no independence among the sets. It remains to obtain the claimed credits in expectation.

## Ordinary lane with N positive

Let a hit at a time mean that the required shift for a chosen nonzero-modulo-four coefficient belongs to that row's L1 support. Distinct coefficients at one time use distinct row-shift pairs. When any such coefficient is hit, flipping its sign changes the output modulo eight. If exactly one out of all N is hit, the response is nonzero modulo four, regardless of other terms.

When N=1, D dominates the number of hits in an eight-shift cyclic window. Count every colex layer and forced shift, as in counts.md. The minimum expected h is 3842 rounded down. Averaging the 16 windows with starts eight apart gives at least 4417. The computation Hprofile in marks.py enumerates the starting residues. The starts can be arbitrarily shifted by the input coefficient.

For N=2 let K be the count over the eight times with exactly one hit. Use D≥K and h(K)≥2600K−325K(K−1). The quadratic is nonnegative through K=8. In rates.py retain only the first six colex layers in every relevant row. Compute the first and second factorial moments by summing the single and joint XOR probabilities. In one row a constraint with t required free shifts present and r absent contributes C(n−t−r,h−t) in layer (n,h), provided every other required shift is forced and no excluded shift is forced. A joint XOR with one shared shift has just the two patterns 101 and 010. Across two rows take products of the two-site multiplicities. The script checks every start and separation, reducing same-row separations to 1,...,64 by interchanging the two starts. It gives at least 4543 for each packet and 5004 averaged over the sixteen.

For N≥3 use h(D)≥3196·1[D>0]+413D. Choose a row with a coefficient indivisible by four. As in counts.md, Four active singleton lanes, its multiplier in the length-128 negacyclic ring modulo eight divides four. The eight-coordinate image contains every tuple of zeroes and fours. Thus MaskParity.kernel_projection gives codimension eight on the support parity projection of the kernel. With all other masks fixed, the event D=0 forces an affine translate of this projection. By EightLane.pivot_rate the support probability is at most .235. If the designated row has any such hit in the packet, the conditional sign probability is at most one half by the sign toggle. Missing all sites requires missing a fixed eight-shift window of one coefficient. Exact enumeration gives at most .156 for an individual window and .102 on a full group. Hence

    2 Pr[D=0] ≤ .235 + Pr[missing that window].

For ED choose n=min(N,16) coefficients. For the retained support layers (a,b) with a≥100 write λ_a=C(a,b)/2^98. At one time the probability of missing all chosen shifts in a row is at most the average of .761^z over its layer, where z counts chosen shifts below a. This follows by sampling without replacement since b/a≥.239. Use z=0 on discarded layers. Each such miss bound is nonincreasing in the free length a. The product of the row averages is bounded by the average of the products at a common layer, by the scalar rearrangement inequality for nonnegative functions monotone in the same direction. This comparison does not alter the independently sampled masks. By the chord of 1−.761^z on [0,n], summing over the times gives an any-hit lower bound

    (1−.761^n) Σ_a λ_a L_a,

where L_a=max(0,a−120) for a packet or a/16 averaged over all packets. Each retained shift sees exactly a free positions in a full group of times.

For n<16 add a lower bound on exactly one hit. Require each possible designated hit in turn to occur in its first layer a=126. In that row r competitors miss with conditional probability at least C(125−r,30)/C(125,30)≥.72^r for r≤14. In another row for r≥3 use C(126−r,31)/2^98≥.72^r. For one use the .246 upper bound on any shift's inclusion. For two use the same bound and add back the first-layer probability of both if both lie below 126. Otherwise the exceptional shift is chosen with probability at most 1−λ_126<.119. This proves the additional lower bound n λ_126 (31/126) L_126 ·.72^(n−1). Divide the sum of these bounds by two for ED by the sign argument.

For n=3 on a full group split by the parities of the three magnitudes before drawing any marks. Write z for the number of hits. The summed first moment divided by 16 is 93/16. Each pair has averaged coincidence probability over the 128 times at most .246·31/128. For two rows use the maximum inclusion probability. For one row gains.py enumerates every cyclic separation.

When all magnitudes have the same parity, conditional success is at least

    z − (3/2) C(z,2) + (5/2) 1[z=3].

At three hits either all magnitudes are odd or all are two. Thus the result stays nonzero modulo eight even with an offset divisible by four. At least 122 times have all three shifts below 126. Use first layers in their rows and probability at least λ_126³ (29/124)³ there. This gives

    ED ≥ (93/16)(1−1.5·.246)+2.5·(122/16)λ_126³ (29/124)³ > 3.834.

For mixed parities take hit indicators Iᵢ. Use the lower bound z − Σ_{i<j} aᵢⱼ Iᵢ Iⱼ. The pair cost is 3/2 for equal parities and 1 for different parities. Opposite parities make the sum odd, equal parities give at least half by flipping one sign, and at three hits the proposed lower bound is negative. The costs total 7/2. Hence

    ED ≥ 93/16 − (7/2)·.246·31/16 = 4.1443125.

The common-parity bound would give one at three hits on magnitudes 1,1,2 and offset zero, but only six of the eight sign choices succeed. [The exhaustive check](parity.py) includes this case. [LowParity.cases_checked](../pool/modules/LowParity.lean) proves the split for every choice of magnitudes, hit pattern and offset class. LowParity.mixed gives its integrated implication under the pair bounds.

rates.log gives the exact rational lower checks for n=3,...,16. The combined minimum ordinary credit for N≥3 is 3624 locally and 4241 averaged. PackedLanes.lane checks the slightly rounded full-group implication with 4236.

## Sets whose coefficients are only 0 and −4

For a singleton use the rank-seven proof in counts.md, with probability at most .314 of no payment by SevenSupport.probability. Consider a pair or self-pair. Fix the other row masks. Choose a row in which at least one of the two coefficient patterns is nonzero. Divide by −4 so the patterns a,b are binary of length 128, possibly identical. In arithmetic modulo four write A,B for the eight negacyclic outputs of this row. Up to the offset from the other rows, no payment requires both A and B even and A+JB equal to the constant zero or two. Indeed both packed values in each orbit must agree modulo 16 and must be either uniformly zero or uniformly eight.

The corresponding differences form the subgroup specified by A=B=0 modulo two and A+JB lying in {0,2·1} modulo four. The projection of this kernel to the binary support coordinates is a subspace. Hence every feasible support lies in an affine coset. If the first eight shifts of either pattern have binary span of dimension at least seven, the even equations give seven pivots immediately. Otherwise each length-128 pattern has order at least 122 at 1+Y over the binary field. Indeed the minimal polynomial of cyclic shifting the pattern is (1+Y)^(128−ν), with ν its order in the repeated-root ring. Consequently every such pattern repeats after eight positions. This is a case split derived from the equations, with both branches covered.

For the remaining case write a,b as 8-bit patterns and R_i as cyclic rotation by i. Let S_i be the parity of all selected shifts congruent to i modulo eight. Let y_i be the selection bit of shift 8k+i. Every nonexceptional column within a residue class is a common signed rotation of (a,b). For the exceptional shift 8k+i the wrap changes sign precisely at output i. Define eight binary columns of each type

    D_i = R_i a + J R_i b
    W_i = 1[t≥i] R_i a + J(1[t≥i] R_i b),

where the indicator is applied coordinatewise before J. In periodic.py J is rotation by four. Let r be the larger dimension of the spans of rotations of a and of b. The two even equations fix at least r independent constraints on S. At fixed S the vector A+JB modulo four is a fixed value plus twice Σ_i y_i W_i modulo twice the span of the D_i. To see this use the negative rotations as the base columns, absorb signs and even multiples into twice D_i and restore the exceptional change of wrap by twice W_i. Put Z=span({1}∪{D_i}) and l=dim(span(Z,{W_i}))−dim Z. Hence y is restricted by at least l equations at each S. Every (S,y) has 2^112 preimages among binary vectors since all eight classes still contain external shifts. The projected kernel has size at most 2^(128−r−l), so r+l≥7 suffices for seven pivot deletion. No uniform law on support parities was assumed.

The 4095 possible nonzero pairs at r≤6 leave exactly seven cases below that threshold. They all have a=b with period four, of byte values 51,85,102,153,170,204,255. In those cases D_i=0. The even equations determine A mod 2. For t=0,...,3 the condition on A(t)+B(t+4) then fixes up to complementation the four bits

    H_t = Σ_{j=t+1}^{t+4} y_j a_{(t−j) mod 4} mod 2.

Indeed the rotations coincide at t and t+4 except precisely at those four intervening shifts, whose signs differ. Thus a coset must fix the pair (A mod 2, H modulo constants). periodic.py counts its largest mass for each of the sixteen packet starts by a binomial recurrence over nonexceptional shifts grouped modulo four. It enumerates the eight exceptional positions directly, retains n≥100 and allows all omitted layers. The maximum is below .334 individually and below .249 after averaging the sixteen maxima, including arbitrary different offsets per packet. The generic .314 estimate covers the other cases. Thus the special credit has expected value at least 6500·.666 per packet and 6500·.686 on a group.

This proves the active bound via the weighted sum. PackedLanes.group verifies the averaging with eight full and four half weights.

## When no low source has all twelve sets active

Each of the four low cells then has at least eight physical zeros. This includes the case of an absent self-paired lane. A T1 window from a live row through 108 or an active early fixed-multiplier B1 window uses the stronger estimate from pooledcost/quotient/reached.md before examining S1. Otherwise those entries are zero. The remaining suffix in the stated ranges is zero, bits or Q1, and earlier E1 entries are treated next.

Fix the L1 masks when needed. At an E1 or Q1 cell consider the 128 time polynomials over the fresh twelve coordinates before digit extraction. Any nonconstant polynomial gives a nonbinary logical digit with probability at least 1−2e where e=2^28/q+11/q^4 by the slope test of counts.md. With 49 variable times in disjoint packing orbits the conditional gain is at least 6891(1−2e)>6018. Indeed, t≤49 marked sets give at least 6891 t/49. For at most ten mixed pairs, rates.py checks every case by the slope calculation. For eleven or more, use eleven mixed pairs alone and retain max(0,11−128+n) complete pairs in each layer without subtracting omission slopes. This gives at least 6990. The bound applies after fixing the L1 masks even for Q1. Otherwise at least 32 of the 80 orbits are entirely fixed. A constant E1 digit has magnitude at most four at a Boolean vertex. For Q1 use any absent low lane and that column as Boolean selector, giving zero identically in every row at that vertex. Every constant Q1 polynomial is zero. Thus each entirely fixed orbit has a site different from eight, since no pair of fixed E1 inputs of magnitude at most four can produce both eights.

Let C be the sum over the eight middle and high cells of the fractions of their 32 singleton sites equal to −8. As proved in pooledcost/twosides/local.md, L1 carry cost, E C ≤ .296001. Each such cell has at least 32(1−C) sites different from eight. If any cell has at least eight eights and eight zeros, eight mixed pairs give 6709. If it has at least eight eights but fewer than eight zeros, pair every zero with an eight and use its nonbinary sites. The low cells cannot have fewer than eight zeros. This gives at least 6018(1−C) via the mark line and the 32-site truncation. If any cell has at least 32 nonbinary sites that same bound holds.

In the remaining case every cell has at most seven eights and 31 nonbinary sites. Integrate signs in the first harmonic of the L2 response. In the first layer each block factor is a multilinear average of products of cosines over free positions. At a cube vertex at most 38 signs are negative, since every zero residue gives +1. The exact Krawtchouk sums K(126,31,t) of counts.md are at least −10^−6 C(126,31) through t=39. Thus each block factor and the product of the independent block factors are at least −1+λ_126(1−10^−6). The scalar inequality d(x)^2≤32(1−cos(πx/8)) gives gain at least 7168 λ_126(1−10^−6)>6018. The check is in gains.py. Thus even when the Q1 test depends on the L1 masks, the lower bound after the point and L2 mask averages is 6018(1−C). Integration gives 4236 by PackedLanes.inactive. No variable test is used to discard a carry cost on a selected conditional distribution.
