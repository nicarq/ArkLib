# Both low response energies by marginal comparisons alone

Use the unmodified direct experiment of Challenge.lean with any ordinary query and any one nonzero native block repeated 1024 times. More generally use the periodic hypotheses of [phase10.md](phase10.md), including P=2,4,8,16 with P generating blocks of full row rank on both big signs. Impose just the good native-reading event in phase10.md, with exceptional mass <2⁻⁶⁷⁷. For Wₖ the sum of the physical energies of the two low Z₂ planes at source cell k as in mask.md, the actual selected L2 response on the reached submeasure satisfies

    log E[1_good exp(s Σ_{k<1024}(Wₖ−9632))] ≤ L.

    10⁹s    1000  2000  3000  4000  4666  5000  5534  6000  6240
    L       1.41  2.90  4.52  6.28  7.53  8.19  9.29 10.29 10.83
    10⁹s    6500  7000  7500  8000  8500  9000
    L      11.42 12.60 13.85 15.15 16.52 17.99

Hölder covers interpolation from zero and between entries. The same estimate applies whenever the good measure admits the marginal dominations below. It includes every position and all actual quotient and suffix terms as arbitrary input to the unmodified response. It does not require any donor law at fixed translations or any retained terms on the projection. Coupling with other observables requires further work, for example Hölder. The high plane and exterior Gram shape are not priced here.

Run cohort.py beside harmony.py, cosine.py and valuation.py with ../l3 in PYTHONPATH and assertions enabled. The checked arithmetic uses integers and rational upper bounds. The assumptions on the reached submeasure and the Fourier comparison are mathematical arguments, not formalized probability theorems.

## Whole-cohort replica with an odd number of rows

Start at a fresh L2 proposal by carry/argument.md, paying 1.01. The low and middle digits are defined on all integer responses. On the eight cohorts of mask.md split the wrapping one (a=4) into two halves. Each part has a fixed assignment to mask rows for its chosen T₁ products, which are precisely all t in 66 through 108 with t≡a mod 8. These correspond to five distinct mask rows, six for a=2,3,4. The phases are distinct on this progression by phase10.md. Thus within each part all chosen rows have a joint independent grid upper comparison at density ≤(2³²/q)^(6·2048), q=2³²−99. No other row or part is held fixed. Apply Hölder **before** varying any of these marginals or the masks, with weight n/1024 per part of n cells. The corresponding tilt is t=1024s/n. The same fresh tuple may be used on every part.

On ℤ/256 put

    f(x)=((x+8) mod 16−8)²−21.5,
    g(x)=((floor((x+8)/16)+8) mod 16−8)²−21.5.

Each has mean zero, and the sum of their translates at the physical logical outputs weighted by wᵢ=1 if 4 divides i and 2 otherwise gives Wₖ−9632. Write f*,g* for the functions with Fourier coefficients the moduli of the normalized Fourier coefficients of f,g. Then f*(x)=(x mod 16−8)²−21.5 by the cyclic second-difference argument of mask.md.

Write Y_d for the sum of d independent packed logical grids each acted on by the sum of two independent prospective masks. Reuse each mask sum throughout the n cells, and put

    A_d(n,t)=E exp(t Σ_{k,i} wᵢ(f*+g*)(Y_d[k,i])).

For six chosen rows, the part integral costs at most its density times A₃(n,t). For five it costs at most its density times

    √( A₂(n,Rt) A₃(n,t/R) ),     R=17/20.

Indeed expand the exponential by powers, and each power into Fourier monomials. At one resulting frequency tuple average the fresh masks first. Conditional on the reached history the mask rows are independent. Drop all unused absolute characteristic factors at cost one. Each remaining factor is the absolute value of the same real conditional characteristic φ on its own grid, real by sign symmetry. Now use the joint marginal. If a=E_grid |φ|², then with m chosen rows their joint integral is bounded by density times (E_grid |φ|)^m ≤ density times a^(m/2). Here a^d is exactly the unconditional characteristic of Y_d on this tuple. Thus for six rows we can sum termwise using absolute Fourier coefficients. For five, split each term geometrically, assigning a² to the first factor and a³ to the second, with the corresponding power t^j replaced by (Rt)^j and (t/R)^j. Cauchy on the nonnegative series proves the bound. All series are absolutely summable on finite groups. This avoids assuming that the five rows remain free at fixed values of the low-response translations.

## Conditional cell estimate

At fixed summed masks b there is independence over cells in the auxiliary grids. Use p=3/32 for the first plane and 1−p for the middle one, by Hölder under that conditional law. For the first, valuation.md shows the per-cell moment at tilt z=t/p is at most

    Fᵣ(z) = ∏_{w=1,2} (mean_{k=0,r,…,16−r} exp(zw((k−8)²−21.5)))^n_w,

where n₁=32, n₂=96. Indeed the output is uniform on a subgroup modulo 16 and the exponential has nonnegative Fourier spectrum. Use r=2 except for mass ≤2^(−29d), r≤4 except for mass ≤2^(−118d), r≤8 except for mass ≤2^(−129d), with r≤16 always. These are the m=2 bounds of valuation.py for independent pairs of masks, using the exact opposite-mask probability in the last case. The script verifies monotonicity of these four costs for each call.

For g*, frequency 128 vanishes. Write h=min(dist(j,128ℤ),8) at every other nonconstant frequency j. The Fourier masses at h=1,…,8 are bounded, respectively, by

    (26427,6819,3169,1890,1302,988,807,27352)/1000 = (a₁,…,a₈),   B=Σaₕ.

The real variable C=Σᵢ wᵢg*(Y_d[i])/(224B) is at most one. For conditional upper bounds M≥E C and V≥√(E C²), the remaining cost for all n cells is

    (1+u M+(exp(u)−1−u)V²)^(n(1−p)),    u=224Bt/(1−p),

by monotonicity of the exponential remainder divided by the square. Multiply by Fᵣ(t/p)^(np).

## Conditional characteristic bounds

For a harmonic with h<8 use the pre-packing cost of mask.md, with G=.993612. For the pair or single-site characteristic at that harmonic, each pre-packing entry v before multiplication by the harmonic is in [−4,4]. Charge G^min(48,h²v²) at each singleton, twice the exponent elsewhere. The raw arguments after the transpose have magnitude ≤56 up to multiples of 128. The checker verifies the same cap G^min(192,x²) there for true representatives and their aliases. The two-square identity or the 192 cutoff then proves the claim as in mask.md.

For h=8 use .64 at each pre-packing entry with |v|=1 and one elsewhere, without doubling. This follows from the raw characteristic bound for a singleton and the bound .64² for the product at the sum and difference with any other argument in a packed pair, checked as in frequency.md. This applies to all true high frequencies and all aliases.

Let x be the sum of squares of all d summed masks, y their total number of entries with magnitude one. For one output and h<8, entries have |v|≤2. Each pre-packing cost exponent is at least min(12,h²)v², doubled off singletons. Averaging over i with weights wᵢ/224, a fixed tap visits a singleton with probability 1/4 by Stock.pack. Taking the chord of G to this exponent from z=min(12,h²)x to 2z gives

    M = (a₈ .64^y + Σ_{h<8} aₕ(G^z+3G^(2z))/4)/B.

For each summed mask keep its first support fixed. Extend the second to the full shell with the actual denominator. Overlap j has weight at most binom(31,j) binom(97,31−j)/2⁹⁸. With l matching signs on the overlap, having binomial law with j fair trials, this pair contributes 62−2j+4l to x and 62−2j to y. Convolve d times separately for the two lower tails. No rotational invariance of the colex draw is assumed.

Use V=Σₕ aₕ√Vₕ/B by Minkowski, where Vₕ bounds the second moment of the weighted cosine average at each single harmonic in class h. As in harmony.md take the diagonal s₀/224² and the normalized sum Oₕ over all off-diagonal ordered pairs, using the half sum of the two characteristic bounds at the sum and difference. The same Oₕ dominates all frequencies of its class. The cyclic trace calculation of mask.md and the Lᵏ triangle inequality of harmony.md bound ‖Oₕ‖ₖ. In cohort.py these are exactly the imported sequence calculations on d entries of m=2, with the marked argument 160 for h=8 selecting the kernel .64^(k·1{|v|=1}) for either singleton status. The choice of positive trial fugacity in the trace calculation need not be optimal.

## Integration

As in harmony.md align the decreasing quantiles of the costs for x,y, the eight Oₕ and the low moment. Indeed after treating the low moment as one factor the product bound is a polynomial with nonnegative coefficients in these costs and their nonnegative powers, since n(1−p) is an integer. For each monomial the layer-cake formula bounds the intersection of superlevel probabilities by their minimum. This remains true with no independence between any grades. On (2⁻ʲ,2^(1−j)] use the upper quantiles at 2⁻ʲ by the explicit discrete bounds and Markov on Oₕ. Sum j=1,…,600 with the maximum estimate for the remaining tail. This proves the upper bound used in value.

The four checked log bounds u,v,x,y there refer respectively to A₂(128,8Rs), A₃(128,8s/R), A₃(128,8s) and A₃(64,16s). Thus the total log bound adds (5(u+v)+4x+2y)/16 to the log of the selection and density factor, at most log(1.011). This includes the wrap and every part with no exceptional mask event.
