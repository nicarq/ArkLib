# A four-position comparison for the actual carried middle

Use the raw sampling law, packing and support estimates of `pooledcost/coupled/middle/README.md`, particularly its section on weighted colex bounds. [The replay driver](../../leanpool/experiment.py) checks the old numerical inputs. Other source paths below are relative to the locked research directory identified in [the bounds](README.md).

## Conditional variables

At a fixed S2, a channel p, 0 through 1023, receives packed inputs x_b at indices 1024b+p for 0 ≤ b < 30. There are 128 integers per cell with magnitudes at most 16. Each squared norm is at most 14,336. Define U as their sum over b, so U ≤ 430,080. Extend by x(b,i+128) = −x(b,i). With the 30 independent colex supports B_b, each uniform on the first 2⁹⁸ size-31 subsets, and independent fair signs on their entries, let

    z_i = ∑_{b,s∈B_b} ε_bs x(b,i−s)
    d(z) = ((z+8) mod 16)−8
    y(z) = d((z−d(z))/16)
    M(p) = ∑_{i=0}^{127} w_i y(z_i)²,     w_i = 2−[4 divides i].

These 930 signs and 30 supports are shared by all channels. The bound 14,880 on |z_i| excludes field wrap. Balanced low and middle extend through failure. The two physical sides of column j on plane a = 0,1,2 use p = 171(j−a) mod 512 and p+512. Every estimate for twice one middle transfers to a physical sum by averaging the two estimates via Jensen.

[analytic.py](analytic.py) expands the colex prefix into complete combination layers as in the previous proof and counts the inclusion masses. Their maximum is ≤ .246. Each input square contributes in expectation to the weighted sign variance with coefficient 62 minus the sum of inclusion probabilities of one residue class modulo four, at most 54.408. Hence E∑ w_i z_i² ≤ 54.408 U. None of these statements assumes invariance of the sampled law under a shift.

## Paired signs and short inputs

Let h(z) equal d(z) with −8 replaced by zero and set C(z) = d(z)² − 2z h(z). [SignedCarryCost.lean](../pool/modules/SignedCarryCost.lean) proves

    128(y(z)² + y(−z)²) ≤ z² + C(z).

This is the shorter balanced representative inequality applied twice, with cancellation at the tie. At fixed supports the following bounds hold for any finite signed sum z of integers with independent fair signs. The short case has amplitudes bounded by 4 and the general case by 16.

| Case | E d² | E C | E(d²+C/256) |
|---|---:|---:|---:|
| short | 32 | 53 | 257/8 |
| general | | 2427/8 | |

To see this, orient each sign so its coefficient a satisfies a ≡ j mod 8 for some 0 ≤ j ≤ 4. In the short case take a = j. Modulo 16 the difference between the two signed sums is a deterministic 0 or 8. Group identical j and write S_j for the sum of their signs. The j = 0 terms have zero correlation with h. For 1 ≤ j ≤ 4, exchangeability within a group gives a contribution to E z h of E S_j h times an average coefficient in [j−16,j+8]. When there are two or more j = 4 terms, conditioning on one of them leaves another ±4, invariant modulo 16 under adding eight. Their correlations vanish and their sum has the same residue distribution as that of two or three such terms according to parity.

For n = n₁+n₂+n₃ < 90, [signed.cpp](signed.cpp) convolves residue counts and signed sums exactly, maximizing over the general coefficient endpoints and the two possible offsets. The short check uses offset zero. There are 502,320 profiles. All counts involve at most 92 signs and the signed 128-bit sums have ample room even after the displayed multipliers. [analytic.py](analytic.py) checks the examples of equality with fifteen 15s, seven 3s and two 4s, respectively.

For n ≥ 90, use the Fourier expansion of d² on 16 residues. Its constant is 21.5 and its other complex coefficients are (−1)^k/(2 sin²(πk/16)), from summing the finite quadratic progression. Their absolute values sum to 42.5. Modes 4,8,12 contribute at most 2.5. For the others, each j = 1,2,3 cosine factor has magnitude at most ρ = .925. Thus E d² ≤ 24 + 42.5 ρ⁹⁰. In the sine expansion of h, mode 4 has coefficient of magnitude ≤ 1.0001 and the other six have total magnitude < 12. The derivative giving E z sin(πkz/8) uses one sine factor and the remaining cosines. Mode 4 survives only with one odd coefficient. For other modes bound the derivative by a_max (n+1)ρ^(n−1), since at most one j = 4 term needs to be considered. [analytic.log](analytic.log) records the resulting bounds.

Take the joint law of the signs, supports and i sampled with probabilities w_i/224 in `PooledCost.SignedCarryCost.channel`. Global sign reversal gives its symmetry hypothesis. We obtain

    E M(p) ≤ (6801/32000) U + 16989/64.                       (1)

For later use there is a separate short bound E y² ≤ 21.567352 for L1 with at most 3,410 terms. Write V = ∑ a² ≤ 54,560 at fixed supports. For V ≤ 5,000 use (V+53)/256. Otherwise take the real cosine expansion of the sign average of y² on 256 residues, writing c(t) = cos(πt/128). Its constant is 21.5. The first characteristic is at least c(4)^(V/16) since log cos(t) / t² decreases for 0 < t < π/2, by the increasing ratio tan(t)/t. The first coefficient is negative. Drop the negative third coefficient against its nonnegative characteristic. The mode 128 vanishes. For all other modes weighted AM-GM gives

    |E c(kz)| ≤ ∑_{u=1}^4 (n_u u²/V) |c(ku)|^(V/u²),

where n_u counts amplitudes of magnitude u. The weights are common to all modes, so sum the mode bounds before maximizing over u. [analytic.py](analytic.py) uses V bins of width 100 with directed powers and the angle table from `pooledcost/coupled/middle/angles.py` at scale R = 10¹⁴ and absolute error ≤ 1/R. The resulting packed L1 middle mean is ≤ 4,840.

## Keeping the common histogram

For t = 0,4,8 use f_t(z) = (2y(z)²−t)₊. Jensen bounds E(2M(p)−224t)₊/224 by the weighted average of E f_t(z_i). For one fixed i retain candidate shifts 0 through 125 in each block, with total retained squares T. Shift 127 never occurs and shift 126 has probability ≤ .12. Their discarded full energy is ≤ 15,360 and their discarded variance ≤ .12·7,680. For T ≤ N, with N respectively 18,000, 16,000 and 14,500, use twice the scalar estimate from (1), namely 2(.246 N + .12·7680 + 2427/8)/256.

Otherwise write b_k for the cosine coefficients of the even part of f_t, including the factor of two off the endpoints. Mode 128 vanishes. Mode one has negative coefficient. Its characteristic is at least

    exp(−77·10⁻⁶ (T + 3764)),

by checking c(u) ≥ exp(−77 u²/246000) for 0 ≤ u ≤ 16, applying Jensen over supports and using .12/.246 ≤ .49. Through k = 4 all factors are nonnegative, so further negative coefficients there can be dropped. Write B_k for the remaining absolute coefficients with these drops. For k ≥ 2 the signed colex bound (dropping shift 126 as well) gives magnitude at most

    (1+10⁻¹²) exp(−.185 ∑_b (126 − |∑_{s<126} c(k x(b,i−s))|)).

Each packed cell has 32 singleton entries of magnitude ≤ 8 and 48 disjoint pairs of magnitudes (a,b), 0 ≤ b ≤ a, a+b ≤ 16, a ≡ b mod 2. The two omitted positions are adjacent. Pair members have separation at least 32. Hence there are 30+r remaining singletons, 48−r whole pairs and r unmatched pair members with 0 ≤ r ≤ 2. Express these histograms as a convex mixture of constant profiles, taking the empirical distributions separately for the three groups. A profile has one singleton magnitude, one pair type and one unmatched magnitude. Let θ_l be its weight within its block and E_l its retained energy. Denote its cosine sum by A_lk. Concavity of 126−|A| bounds the total loss from below by the sum of the weighted profile losses. Drop zero energy profiles. The weights θ_l E_l/T now sum to one over all blocks and profiles. Jensen bounds the remaining positive exponential terms by their average using precisely these weights, simultaneously for every k. Each resulting comparison is

    b₀ + b₁ exp(−77·10⁻⁶(T+3764))
       + ∑_{k≥2} B_k exp(−.185 T (126−|A_lk|)/E_l).

The extra factor 10⁻¹² costs less than 10⁻⁹ since Parseval and Cauchy bound the nonconstant cosine coefficient sum by √254 times the root mean square of f_t. [profile_cos.py](profile_cos.py) checks that this product is below 1,000.

[profile_cos.py](profile_cos.py) and [profiles.cpp](profiles.cpp) check all 14,140 ordinary and 32 purely unmatched profiles on T bins of width 500 starting at 14,000 and dropping the negative term beyond 120,000. Exponent rates are rounded down to multiples of 10⁻¹⁰. Products generate bounds on exp(−j/10⁴) directed both ways at scale R. Upper costs plateau at j = 300,000 and lower bounds then use zero. The small T comparison is below the ordinary maximum in each case.

The weight of the exceptional profiles when T>N is at most the unmatched energy divided by max(N,U−15360). Under w_i/224 the mean unmatched energy is at most U/56 because each square's partner is omitted at two positions of weight at most two. This yields mean exceptional fraction ≤ (N+15360)/(56 N), including positions with small T assigned zero fraction. [pack_bounds.py](pack_bounds.py) rounds the resulting three bounds up to 44,741,879, 41,294,988 and 38,183,487 millionths. The first gives E M(p) ≤ 5,011.090448 even with no earlier random digit available.

## Retaining the dependence of four positions

Choose i with weights w_i/224 and form the four-vector X at offsets 0,32,64,96 from i, reducing entries to centered representatives modulo 256. For entries 0 and 2 define p₊ and p₋ as the sums of y² on the two absolute values and their negatives, respectively. Define q₊,q₋ from entries 1 and 3. Use the functions

    P_s(p) = ((p₊−s)₊ + (p₋−s)₊)/2
    H_s = (P_s(p) + P_s(q))/2
    G_t = ((p₊+q₊−2t)₊ + (p₋+q₋−2t)₊)/4.

At each absolute representative y² is larger on the positive member or tied. Global sign reversal preserves the law of z. Aligning all larger squares can only increase the sum of the two hinges, by `QuarterTurns.align`. Start this step with i < 32 and probabilities w_i/56, applying Jensen to grouped actual squares. Since the aligned functions are invariant under signed turns, their weighted averages then equal the averages on all 128 positions. Thus

    E_m (2 M(p) − 224 t)₊ / 224 ≤ E_{i,m} G_t(X).

The prior two-position certificate applies directly to E H_s. In its interpolation proof the intercept already uses aligned signs, as does the individual scalar fallback by Jensen. The radial moment argument uses only magnitudes, so alignment is harmless there too. [bands.py](bands.py) recomputes the old chord and scalar ceilings on narrower U windows with the old 250-unit directional grids. It also uses the radial moments of orders 2 through 12 at each upper energy endpoint and the direct pointwise comparison

    (y² − s/2)₊ ≤ z²/h + max_{a=0,…,8} (a² − s/2 − (16a−8)₊²/h)₊

for h = 88,96,…,256, and (1) at s = 0. [pairbands.json](pairbands.json) stores the resulting upper bounds multiplied by 224·10⁶.

### Signed turns and moments

For the full list of candidate shifts in all blocks, let the four columns u,v,w,x be the unwrapped inputs at these offsets. Each squared norm equals U. Consecutive dot products equal R₁, the lag-32 autocorrelation with the negacyclic sign. The endpoint dot product is −R₁. The lag-64 products vanish by pairing opposite terms. The two checked lemmas `QuarterTurns.project` and `QuarterTurns.correlation` give 2 R₁² ≤ U² and the following projection energy for k = (a,b,c,d).

    g = a²+b²+c²+d²,     z = ab+bc+cd−da
    E = U (g + 2 r z),   r = |R₁|/U.

U = 0 is trivial. If R₁ < 0 negate the second and fourth coordinates before applying this test. This changes neither aligned hinge. It preserves the projection cap because the two physical tuple families below are closed under alternating signs up to an overall sign, including turns.

Average c(k·X) over the signed turns (a,b,c,d) ↦ (b,c,d,−a) and reversal of k to give F_k. Opposite keys agree so eight terms suffice with multiplicity. These transformations preserve g and z. For the 46 mode representatives of ℓ₁ norm ≤ 5 and cap K ≤ 64, [quarter.py](quarter.py) computes K from the packed tuples

    (a,b+c,d,c−b),     (a+b,c+d,d−c,b−a)

and their signed turns, with the four variables in [−8,8]. The first bound is 8 times the sum of the outer singleton multipliers in absolute value plus twice the larger paired multiplier, with the factor 8 on both terms. The second uses twice the maximum on each pair. [audit.py](audit.py) checks all 16 corners of the box in each orientation. For a fixed direction the absolute projection is convex in each variable, so one of the corners attains the maximum. Every conditional sign factor c(h) is nonnegative because |h| ≤ K.

The integer rates A,B satisfy .245(1−c(h)) ≥ A h²/10⁶ and c(h) ≥ exp(−B h²/246000) throughout this cap, with the latter replaced by zero when K = 64. Jensen and the marginal bound give lower moment exp(−B E/10⁶) in the positive case. For the upper use the nonnegative colex estimate with 245 w'_s equal to 121 copies of 245, two of 230, three of 200, 118 and 0. If the projected inputs at i are h_bs and D_i = ∑(1−w'_s)h_bs² then the upper bound is exp(−A(E−D_i)/10⁶). The sum of weight deficits is 537/245. Their largest translated scalar product with w is 1029/245. Thus

    D_i ≤ min(E,537·30 K²/245),       E_i D_i ≤ 3E/160.

Here E_i averages the same unfiltered input translated through all positions. The probabilistic upper bound is applied separately at every translation.

On an energy bin with lower integer E₀ > 0, use L = min(E₀,⌈537·30 K²/245⌉) so D_i/E ≤ L/E₀. With h(v) = exp(−A v/10⁶), monotonicity and the chord on [0,L/E₀] give the upper bound

    h(E₀) + (3 E₀/(160 L)) (h(E₀−L) − h(E₀)).

Use 1 for E₀ = 0. The checker also verifies 3 E₀ ≤ 160 L at each bin, so upward rounding both values of h is safe. The lower bound uses the upper energy endpoint. [quarter.py](quarter.py) uses outward rational endpoints in U and r through .708 and bounds the exponentials by directed powers. If the exponent exceeds 40 then 10⁻¹⁴ is an upper bound.

### Checking the comparison on all residues

For each t and a range U ≥ N, choose μ_s ≥ 0 and signed λ_k. Find a constant b such that for every residue quadruple

    G_t ≤ b + ∑ μ_s H_s + ∑ λ_k F_k.

The files `rangeN.txt` give the knot, 32 nonnegative hinge weights and 46 signed mode weights for each comparison. [certify.py](certify.py) validates these integer coefficients in units 1/W with W = 10⁵ and invokes [exact.cpp](exact.cpp) to check the residual on every orbit. The signed turn puts a maximum magnitude a ≥ 0 first. A reflected turn sends (a,b,c,d) to (a,−d,−c,−b), so it suffices to check b,c,d in [−a,a] with d ≥ −b. The F averages and aligned hinges have these symmetries pointwise.

The scale of the residual is 8 W S with S = 10⁵. Sines and cosines are enclosed to 1/S. Combine the first two arguments in one angle, then expand the remaining two using addition. The error in each of four triple products is ≤ 3/S by telescoping, since every table entry has magnitude ≤ 1 in real units. There are eight turns per mode. After the third coordinate the implementation truncates the combined coefficients of five cosine and four sine terms with error ≤ 1 each in coefficient integer units. Therefore add 96∑|λ_int|+9S to the maximum. With ∑|λ_int| < 2·10⁷, the largest intermediate sum of two-factor products is bounded by 16·2·10⁷ S² < 2⁶³. The hinge sums have ∑μ_int < 3·10⁷ and fit as well. [audit.py](audit.py) also checks every maximizing quadruple by a direct one-angle evaluation.

Finally add the maximum of the signed moment prices and the H bounds over the parameter bins. Below N take the maximum of the prior narrowed two-position bounds on all intersecting intervals. Minimize over N = 16,000, 22,000, 28,000 and 32,000 and the previous unconditional ceiling. [four.log](four.log) lists the result and [bands.json](bands.json) retains the smaller U improvements for integration. At every stage the comparison holds conditionally on the complete entering cells.
