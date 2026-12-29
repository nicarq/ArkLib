# Signed overlaps for one L4 donor

The remaining one-donor Fourier estimate in [signgrid.md](signgrid.md) is effective on common masks. Here we bound the low-digit moment on the complement and prove a rounding estimate on all masks. This argument works with the original 129-bit draw. It never treats a selected support as uniform. [signedlag.py](signedlag.py) checks the numerical inequalities. Its application is in [onerow.md](onerow.md).

## How many shifts can align

Represent the signed support S as in [tworow.md](tworow.md#rounding-on-a-prospective-signed-pair). For l in ℤ/256 put D(l)=31−|S∩(S+l)|. This is half a symmetric-difference distance and is subadditive. D(128)=31 since a location has only one sign. For 1≤i≤30 let Bᵢ={l:D(l)≤i}. If ki≤30 then kBᵢ is contained in Bₖᵢ, contains 0 and omits 128. Its stabilizer is trivial since every nontrivial subgroup contains 128. By [Kneser's addition theorem](https://arxiv.org/abs/1303.3539) applied successively,

    |kBᵢ|−1 ≥ k (|Bᵢ|−1).

Across all nonzero shifts the total overlap is 31·30. Thus ∑_{j=1}^30 (|Bⱼ|−1)=930, giving

    |Bᵢ|−1 ≤ min(254, 2 floor(465 / ∑_{j=1}^30 floor(j/i))).

This uses symmetry under negation. [SignedLag.count](../SignedLag.lean) proves this exact inequality in Lean for every set of 31 positions avoiding antipodes, at 1≤i≤30. It uses the [compiled Kneser proof](../external.md) from PaperLib. For d≤min_{l≠0} D(l) and a nonnegative decreasing function h on [d,31], the code's charge(d,h) sums the resulting upper bound for ∑ h(D(l)) over all 254 nonzero non-antipodal l, by differencing consecutive h values. The separate probability bound for the minimum uses the run encoding of tworow.md. Only 127 shifts are needed for that union since l and −l agree. Neither the Kneser estimate nor the encoding assumes random signs after selection.

## Low scalar and pair moments

Use one translated donor at a column with independent digits at any tilts of magnitude ≤.065. Write f(r)=r²−85.5 on the 32-cycle. The absolute Fourier coefficients at h≠0 are aₕ=1/(2 sin²(πh/32)) by second differences. Their sum is 170.5, with sums 128,32,8,2,.5 at valuations 0 through 4, by summing the Fourier series over subgroups. The sum of squares is 5882.25. At frequency 16 the absolute convolution for f² costs ≤171. Put

    b=(.66,.292,.215,.181,1),   b(0)=1,

with the tuple indexed by valuation. For unpaired physical entries use these bounds on the characteristic factors before Pᵀ. On a pair of entries h,k the two factors at h+k,h−k have product at most b(h)b(k). The finite inequalities are checked with the squared clipped characteristics. The scalar h=16 uses a separate bound .033 because odd mask weight cannot vanish after Pᵀ modulo two. Thus at one site

    E f ≤ 171·.66³¹ + .033/2,
    E f² ≤ 5883 + 171²·.66³¹ + 171·.033.

In a pair of distinct output sites, unequal valuations cost at most .66³¹ since the smaller valuation appears at all 31 shifted mask sites. At equal valuation four pay .25 after the Fourier weights. At equal valuation three pay at most 4·.181², since each of the two mask supports has a site outside the other.

For equal valuations e=0,1,2, write a for the number of sites of either support outside the other. If the two frequencies h,k are not congruent up to sign modulo 16, every overlap sum has valuation at most three. The total characteristic is at most (.66²)³¹. Otherwise the two orientations k≡h or −h mod 16 are disjoint. For one orientation a+b=D(l′), with b the number of overlaps of valuation e+1, just as in tworow.md. For the other orientation use the other lift of l. At each orientation the sum of coefficient products is bounded by

    ∑_{v₂(h)=e} aₕ (aₕ+a_{h+16}) ≤ (5633,385,33)ₑ.

In particular the two orientations are summed by one charge over 254 shifts. For e=1,2 use bₑ₊₁^D as the price since bₑ²≤bₑ₊₁. For e=0 use the paired estimate of signgrid.md. If p of the 2a exclusive sites are outside the singleton intervals, its bound is .66^(2a+p) .355^b. As the first site ranges through the 128 positions at a fixed lag, each exclusive site is in the two singleton intervals exactly one quarter of the time even when weighted by wᵢwᵢ₊ₗ. This follows from the two length-16 intervals and the period-four weights. By the upper chord of .66^p on [0,2a] the weighted relative factor is at most (1+3·.66^(2a))/4. Thus we can use

    h(D) = max_{1≤a≤D} .66^(2a) .355^(D−a) (1+3·.66^(2a))/4.

It is important here that the price holds in the sum over positions at fixed lag. All sign orientations still use the same two oriented shifts in total. For each lag ∑wᵢ wᵢ₊ₗ≤416. Applying the estimates above gives E Z²≤V_d for Z=∑wᵢ f(rᵢ) and the V column below.

## Rounding on the untilted grid

Use the degree-two projection of tworow.md, now on one row. Before Pᵀ one may charge .655 per odd site and .433 at any nonzero residue other than 16 of positive valuation, by charactercheck. Mixed valuations cost 50·.655³¹. At two odd frequencies that disagree up to sign modulo 16 use 50·.433³¹. At matching odd frequencies or matching equal valuations one and two use min(1,50·.433^D), orienting by the same rule as above. When the two even frequencies of valuation one or two disagree up to sign modulo 16, more than two centered factors are forced. Even in the matching case these terms vanish at D≥5 because at least 2a+b sites are then nonzero modulo 16 before pairing. For the sawtooth ℓ the orientation sums are bounded by 83,24,7 respectively. At equal valuation three projection requires a≤2. At most 32 lags have overlap ≥29 since 33·29>930. Pay two per such lag, and .25 at every lag for the two 16 frequencies. As in tworow.md the diagonal and the permutation of each lag give E J_column²≤K_d ∑wᵢ Vᵢ.

For the first moment of J use 6·.655³¹ on odd frequencies. At positive valuation below four at least 16 groups contain forced factors. At 16 the linear character term vanishes unless the output after Pᵀ has a single nonzero frequency. In this case the logical digit has odd response coefficient, necessarily ±1 since its magnitude is at most two. The average signed digit times its parity character has modulus 1/2. Including the sawtooth coefficient gives a contribution ≤1/4. Thus ∑ |E J_column|≤114688(6·5952·37·.655³¹+1/4)≤400000.

| d | V_d | K_d | −log probability of minimum ≤d, lower bound |
|---:|---:|---:|---:|
| 1 | 4,410,000 | 3350 | 79.02 |
| 2 | 3,600,000 | 3350 | 70.77 |
| 3 | 3,030,000 | 3350 | 63.66 |
| 4 | 2,740,000 | 3350 | 57.28 |
| 5 | 2,600,000 | 2310 | 51.45 |
| 6 | 2,540,000 | 1600 | 46.06 |
| 7 | 2,510,000 | 1160 | 41.06 |

## Truncating the exponential on the actual tilted digits

The larger lift of a residue x modulo 16, balanced in [−8,7], has square (16−|x|)². Under **untilted** digits the vector of x is uniform within each parity class conditional on parity by the even-image argument of [terminal.md](terminal.md). Thus the upper bound U=∑ wᵢ((16−|xᵢ|)²−85.5) for Z has a grid moment bounded by the product of the larger of the two parity means at each site. Write M for this product at 3β/2 with β=.0045.

If Y(θ) is the single-digit exponential generating function, the density relative to the uniform grid has third moment at most (Y(3ρ)/Y(ρ)³)^128, ρ=.065. The ratio is even and increasing on θ≥0 by convexity of log Y. Taking digits 0,…,15 leaves the ratio unchanged. Consequently for any 0<t≤.000151 and c=24500, Hölder gives

    E 1_{Z>c} exp(tZ) ≤ exp(−(β−t)c) M^(2/3) (Y(3ρ)/Y(ρ)³)^(128/3) ≤ 1/5000.

The Taylor quadratic of [aggregate.md](aggregate.md#bounding-the-large-values-of-z) is positive on the whole line and bounds exp(tZ) up through c. Therefore the log moment for the uncentered low squares is at most

    t·224 (85.5+171·.66³¹+.033/2) + V_d (exp(tc)−1−tc)/c² + 1/5000.

This is loglow with t=(1025/1024) step·10⁻⁶. The tail bound accounts for the change of digit law from the Gaussian integral. Using parity independence directly on tilted digits would omit that change.
