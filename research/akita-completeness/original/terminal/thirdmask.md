# A pairwise alternative to the signed gap

Use the setting of finnermask.md. Retain only the last of the three additional mask tests of jointquad.md, i.e. the two patterns of weighted sums for p=1,2,3. Drop the signed gap test at additional cost below 1.01 exp(−112) on the original selected subprobability. All numerical conclusions of jointquad.md, neartrace.md and diagprice.md are unchanged. This argument does not price the weighted sums themselves. Run PYTHONPATH=../l3 python3 -B thirdmask.py alongside finnermask.py.

## Weighted signed lags

Write A_ℓ for the unweighted signed autocorrelation on the eleven donor masks as in ../l3/earlier.md. Each column g_{i,i+ℓ} is the corresponding weighted sum over taps, up to a whole sign from the wrap of i+ℓ. In this sum the physical weights d_j are 1 on offsets j mod 64 in [0,16) and 2 elsewhere. Indeed PPᵀ is the diagonal matrix of these weights. In particular g vanishes at ℓ=64 because d has period 64 and opposite arcs then cancel.

Average the two weight patterns of the p=3 test. Their average δ_i takes the values 1,2,2,2 periodically. For a fixed signed lag, with i weighted by δ_i/224, the two diagonal terms n_i and n_{i+ℓ} have means 596.75. The mean of the g term after correcting the whole wrap sign is 1.75 A_ℓ. For each translated tap this follows from the two singleton intervals of length 16, since every translation has exactly one quarter of the δ mass there. The negacyclic sign of a pair of taps is unchanged when both endpoints are translated with the whole wrap corrected. Equivalently, extend the mask antiperiodically to the integers and use v_k v_{k+ℓ} of period 128.

Jensen on both exponentials in the cosh gives a lower bound for the averaged test. For any ℓ≠0,64, the lag and its reverse together with the remaining 125 lags give

    20 ≥ 112 G^1193.5 (125+2 cosh(6·1.75·A_ℓ log G)).

Thus |A_ℓ|≤82 since the value at 83 exceeds 20.

## Transfer for individual edges

Fix i and lag ℓ≠0,64. Write g with the wrap corrected, A=A_ℓ, and η=±1. On ηg>nᵢ/3 and |A|≤82 we have

    exp(3ηg−4ηA−nᵢ) ≥ exp(−4·82).

Rotate and if necessary reverse the mask support so the taps at i correspond to a binary occupancy sequence v_j on the physical positions. The relative transformation at the other endpoint is a shift by a fixed nonzero lag. Along each directed cycle, order the vertices so the edge ending at j contributes weight d_j. For one mask the term −nᵢ contributes −2·31 plus the count in the singleton intervals. The sign products on occupied edges in a broken cycle are independent fair signs. On a full cycle their product is −1 because the total number of negacyclic wraps is odd. The length is even, so multiplying all signs by η leaves this constraint unchanged. At edge j the signed exponent has coefficient 3d_j−4. Thus the full cycle moment is the product of the coshes minus the product of the sinhes. The latter is nonnegative since every cycle has an even number of singleton positions, by the period 64 and the power-of-two cycle length. Therefore the product of coshes is an upper bound for all cycles.

For an upper bound on the exponential expectation, extend the support sum to the full shell and divide by 2^98 for each of the eleven independent masks. Put u_j=exp(2−d_j) and c_j=cosh(3d_j−4). Use the coefficient of x³¹ in the product over cycles of the traces of the ordered matrix products

    [1   x u_j     ]
    [1   x u_j c_j ].

The row records occupancy of the preceding vertex and the column the current vertex. The coefficient M includes the singleton count factor but omits the constant exp(−2·31). The integer calculation bounds this coefficient after upward rounding of u_j and c_j to units of 10⁻⁹. Each degree k has denominator 10^(18k). On either edge orientation the resulting probability is at most

    exp(4·82−2·341) (M/2^98)^11 < exp(−123).

The union over signs, i and lags is below exp(−112) on the prospective law. This prices only failure intersected with the p=3 test. Retain all needed indicators, so from now on 3|gᵢⱼ|≤min(nᵢ,nⱼ) for all distinct i,j.

## Small harmonics

For r≤4 active sites and residue magnitudes h_i≥1 summing to at most nine, let Q(h) be the signed quadratic cost of jointquad.md with the chosen Fourier signs. Since h_i h_j−1≥0,

    Q(h)−Q(1) ≥ ∑ nᵢ(hᵢ²−1) − (2/3)∑_{i<j} min(nᵢ,nⱼ)(hᵢhⱼ−1).

To bound the right side, integrate over levels s≥0 the expression with nᵢ replaced by 1{nᵢ≥s}. At each level with the remaining index set I this equals

    (4−|I|)/3 ∑_{i∈I}(hᵢ²−1) + (1/3)∑_{i<j in I}(hᵢ−hⱼ)².

In particular for r≤3 the interval [0,464] alone gives at least the 120 gap of jointquad.md. This preserves all mixed estimates as a four-index term in the mixed sum has at most two sites with positive residues after the lone-low error was paid. A lone low at frequency 128 has zero residue.

For r=4 retain 464/3 times the squared differences. Use the same matching argument as jointquad.md for the Q(1) cost. The remaining sum is at most

    20² ∑_{h₁+⋯+h₄≤9, hᵢ≥1} (∏ spectrum(1)[hᵢ]) G^floor((464/3)∑_{i<j}(hᵢ−hⱼ)²)
    < 350000.

The checker enumerates ordered positive tuples. Combined with the two revised tails of finnermask.md this is below the former allowance since 350000+275616<567227+20² spectrum(1)[1]⁴. No change to the earlier numerical fourth-moment bounds is necessary.
