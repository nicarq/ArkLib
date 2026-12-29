# Removing the large frequencies in the middle digit moments

Use the [eleven T₁ donors](../rank/variant.md) in the prospective L2 comparison of [earlier.md](../l3/earlier.md). In one L2 column let z be the raw response with these donors independently uniform and with all other terms arbitrary fixed translations. Put

    m(z) = d₁(z)+1/2,    d₁(z) = ((⌊(z+8)/16⌋+8) mod 16)−8.

Write fₐ for mᵃ minus its uniform mean on ℤ/256. At a list I of r distinct sites in the column consider the correlation of ∏ᵢ fₐᵢ(zᵢ), with 2≤r≤4, aᵢ≥1, Σaᵢ≤4. Bound the part of the normalized Fourier sum with Σ|kᵢ|₁₂₈>119 by Bₐ(I), taking absolute coefficients and characteristic moduli. On repeated sites define Bₐ(I)=0. Here |·|ₙ means distance to nℤ. Outside a single prospective L2 mask event of probability less than exp(−102),

    (128⁻ʳ Σ_I Bₐ(I)²)^(1/2) ≤ 10^(4r−20).

This holds simultaneously for every exponent list, every column and every translation, including fixing any additional donors. The right-hand side is 10⁻⁴ at order four. It is an average over indices for use with Cauchy, not a maximum. There is no selection or comparison density in this price. [spectrum.py](spectrum.py) checks the arithmetic using the integer trigonometric intervals from [certificate.py](../l3/certificate.py).

## Dual norm on the eleven donors

For a 16-valued uniform digit the characteristic modulus ψ at a frequency h modulo 256 is at most G raised to min(|h|₂₅₆²,228), G=.993612. For each donor compute v=Cᵀk by transpose negacyclic convolution, with k supported on I. Before packing the frequencies are Pᵀv. The singletons of P pay at least min(|v|₁₂₈²,114) in the exponent. On a pair b,c the two exponents for b+c and b−c pay at least

    min(|b|₁₂₈²,114) + min(|c|₁₂₈²,114).

If either exceeds the truncation level in squared magnitude its charge alone suffices. Otherwise take half sums and half differences of the least representatives. These are representatives of b,c modulo 128 and the sum of squares gives twice the untruncated cost. This uses the actual pair pattern of Stock.pack, with no assumption on its lag.

Put H equal to the product of the donor characteristic moduli. Fix k in the indicated large region. Its two largest distances to 128ℤ are each at least 19. Indeed the sum with at most one larger than 18 cannot exceed 64+3·18. For the following positive upper bound only, generate each mask entry independently as 0,1,−1 with probabilities 1−p,p/2,p/2 for p=8/25. Each of the eleven conditioning events restricting a row to the exact colex prefix of 31-subsets has probability b=2⁹⁸ p³¹(1−p)⁹⁷. The signs remain fair. Thus b⁻¹¹ times any upper bound on the product-space expectation also bounds the prospective expectation.

## A read-count bound

In H² the factor at one v site is bounded by G raised to twice min(|v|₁₂₈²,114). On the independent entry space each mask entry occurs at most r times over all such factors. Integrate the independent variables in succession by Hölder with exponent r on each incident factor, inserting factors of one if needed. This bounds the product expectation by the product of the individual Lʳ norms. In particular if a variable has already been integrated in a factor, raising that factor to r removes its outer r-th root. No unrelated setup input is resampled.

For a single factor condition on all contributions except the two largest frequencies, leaving translation t. Write q=(1−p)². When |t|₁₂₈≥9, both omitted entries vanish with probability q. When |t|₁₂₈≤8 and exactly one omitted entry is nonzero, the total distance is at least 11. In both cases the r-th moment is bounded by

    M = max(1−q+qG^(162r), q+p²+2p(1−p)G^(228r)).

Consequently E H² ≤ b⁻¹¹ M^(1408/r) for every fixed frequency in this region, independent of the choice of sites. The checker uses a rounded-up M and rounds down the exponent.

## Summing over the frequencies

The nonconstant Fourier mass of mᵃ for a=1,2,3,4 is below 28,58,1448,4364 respectively. At nonzero multiples of 16 the coefficients vanish by summing a complete constant block of length 16. The script combines both signs and both lifts of each absolute residue modulo 128. Cauchy with the absolute Fourier coefficients as weights bounds E Bₐ(I)² by the same b⁻¹¹ M^(1408/r) times the square of the product of the r scalar masses. Average over all I, then apply Markov at the stated squared thresholds. Permuting a list only permutes the indices in this average. The seven partitions in the script cover every required case. The sum of their costs is below exp(−102).

The other frequencies and the exponential moment still require estimates. In particular this calculation does not claim that the middle digits are independent or exactly uniform.
