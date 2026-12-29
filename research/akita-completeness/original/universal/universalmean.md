# Signed middle-energy bound at every X₂

For **every** legal packed X₂, every physical response cell p, and the original prospective L2 masks independent of X₂,

    E Mₚ ≤ 4991.

Here Mₚ is the packed energy of the middle digits at p, summed with weights 1,2,2,2 over its 128 raw rotations. Use the periodic integer formula off admission. No native rank, activity, or prior distribution is used. This is a first moment, not a tail guarantee. The same proof works for any subset of the thirty rows with zero inputs on the others. It is essential to retain the full signed first harmonic with no arbitrary additive translation. Run universalmean.py with original/l3 on PYTHONPATH.

## One rotation, conditional on the colex cylinders

Use θ=2π/256 and y(z)=((floor((z+8)/16)+8) mod 16−8)². In the real Fourier series for its sign-symmetrization, the mean is 21.5, the first cosine coefficient is below −26, the third is negative and the Nyquist coefficient vanishes. For a fixed rotation each coefficient v multiplying a sign satisfies |v|≤16. Consequently the characteristics at 1 and 3 are nonnegative even conditional on all supports. At 1 use a lower bound.

Given each row's cylinder of StockSampler.laterMask write n for its optional population, k for its draw count, f for the forced set and p=k/n. First assume every row is in one of the first six cylinders of l3/certificate.py. At this rotation let

    T = Σ_rows (p Σ_optional L(|v|) + Σ_forced L(|v|)),

where L(a) is log_upper(a)/P in the checker, an upper bound on −log cos(θa) by the Taylor series of −log(1−x) and a geometric remainder. Jensen over supports gives first characteristic ≥exp(−T). Also L(a)≥a²/3320 by the check. If T≤3/8 use y(z)≤z²/64, since |floor((z+8)/16)|≤|z|/8 and balancing only decreases absolute value. The expected square of the integer response is the sum of the squares with the same inclusion weights defining T. Thus E y≤3320·3/512<19.46 in this range.

## Upper bounds at the remaining frequencies

For a frequency h let c_a=cos(θha). Within one row the optional-support average is the degree-k coefficient of ∏(1+c_{|v|}u), divided by binom(n,k). Group the two entries from each complete Stock.pack pair among the optional positions. In magnitudes a,b they satisfy a+b≤16 and a≡b mod 2. Bound the pair polynomial coefficientwise in modulus by

    1+βu+γu²,  β=max(3/2,|c_a+c_b|),  γ=|c_a c_b|,

with the checker using outward upper bounds. On each unpaired optional entry use 1+|c_a|u. In the degree-k upper bound we may replace each displayed pair by the factor (1+p′u)² with

    p′ ≥ max(β/2, √(1+β+γ)−1),   3/4 ≤ p′ ≤ 1.

To justify replacement, first raise all unpaired factors to have linear coefficient at least 3/4 if needed. For the rest of the product let A_j be its j-th coefficient. A monomial at degree k−2 touches at most 2(k−2) positions. Across untouched factors the total linear weight is at least 3(n−2−2(k−2))/4≥k−1. Each degree-(k−1) monomial can arise this way at most k−1 times, so A_{k−1}≥A_{k−2}. Hence the gain in the linear term offsets any loss in the quadratic term. The first six cylinder parameters pass this numerical check.

Use Maclaurin on the resulting n nonnegative entries. Taking 1−x≤exp(−x), the row yields a factor at most exp(−p Σ cost) over optional blocks. A complete pair costs 2(1−p′), an unpaired position costs 1−max(3/4,|c_a|). Each forced entry contributes at most exp(−(1−|c_a|)). Use the weaker unpaired cost also on forced entries.

Divide each cost at h by the sum of its entries' L values to obtain e_h, omitting all-zero blocks. These are exactly the types tested by exponent in the checker. The characteristic modulus is bounded by exp(−T Σ_b λ_b e_{h,b}), with λ_b the fractions of T contributed by each block including its optional or forced weight. By convexity this is at most Σ_b λ_b exp(−T e_{h,b}). Thus for T≥3/8 the expected y is bounded by the same mixture of

    21.5 − 26 exp(−T) + Σ_{2≤h≤127, h≠3} |Re ŷ(h)|·2 exp(−T e_h).

Every complete optional pair and every singleton of magnitude at most eight gives a bound 22.17. An unpaired larger magnitude gives 24.30. To check this, for each interval [j/8,(j+1)/8] use its left endpoint for the positive terms and right endpoint for the negative term. From 14 onward use its left endpoint and drop the negative term. The checker uses certificate.py upper exponentials, a reciprocal on the negative term and integer upward powers for the positive ones. The case T≤3/8 already satisfies the better bound. In particular at every rotation we obtain 22.17+2.13λ with λ the fraction of T in larger unpaired entries, zero if T=0.

## Averaging the loss from missing partners

Write W for the sum of all L values in the cell over all rows, invariant under rotation. If zero the response vanishes. Otherwise T₀=.239 W is a common reference, since p≥.239 on all retained cylinders. Let E be .239 times the L weight outside the optional positions, and B the actual contribution to T of larger unpaired entries. Then T≥T₀−E and

    λ ≤ (B+E)/T₀,

because λ≤1 and λT=B. In a row with n,k,f each fixed input position visits a nonoptional site 128−n times as the rotation varies, a forced site |f| times, and if paired, its partner visits a nonoptional site 128−n times. A singleton larger than eight must have arisen from a pair. Thus under rotation weights normalized by 224 the contribution of any one position to B+E is at most its L value times

    ((.239+p)(128−n)+|f|)/112.

Take expectation over the cylinders on the good event. For each nonnegative row contribution drop the restrictions on other rows. The weights of positions relative to W are deterministic. The resulting bound on the weighted average of λ, counted only on the good event, is <.050782. Outside these cylinders pay 64 times thirty times the single-row remaining mass. The total is <22.28 per unit of rotation weight, hence <4991 for Mₚ by the sharper checked value.
