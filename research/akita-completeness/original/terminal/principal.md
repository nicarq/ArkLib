# What the L4 estimate still has to control

Work on the exterior of [gramprice.md](gramprice.md). Fix the earlier cells, L2 masks, actual opening and binary comparison data. Keep exactly the same matrix G, in millions, after replacing T₂ by its mean cells. The identity here is pointwise and uses no input rank, distributional or selection hypotheses. Using it inside a probability estimate retains **all** hypotheses of that estimate.

## Centering the full Rayleigh form

Use Zⱼ from [fullray.md](fullray.md), χ from [linear4.md](linear4.md), x from [rayproof.md](rayproof.md), B=G−1.5Π, μ the largest eigenvalue of B₊, and

    C=4+4β+1.05+.53·272/512,     β=5/8,     t=3·1.75/(10⁶·7.72715),
    cⱼ=4+4β+1.05+.53·1{j<272}−2β·17/256,    λ=C/c₀,
    H=t Σ_{j=0}^511 |Zⱼ−CM₀|²,          g=μ−x*Bx.

Both H and g are nonnegative. Let ℓ_O,ℓ_I include the linear terms of [wordprice.md](wordprice.md) on **all** 240 and 192 cells respectively, without energy, clipping, exclusions or normalization. The signed coefficients on the opening logical digits are 2t c₀·1.05 Re(conj(M₀)γᵢ), on binary digits the same with .53 in place of 1.05. In each case the digit is centered by adding one half. Then

    3(μ−23.2)=c*+3χ+λ(ℓ_O+ℓ_I)+H+3g,
    c*=t |M₀|²(2C Σⱼ cⱼ−512 C²)−69.6−4.5·6β²/7.72715,
    −4.265600 < c* < −4.265599,      .97931351142763 < λ < .97931351142764.

Indeed 3x*Gx=t Σⱼ |Zⱼ|². Subtract and add CM₀ in every square. The constant in Zⱼ is cⱼM₀. Each raw position k occurs exactly once for each digit, so the other cross terms from the response sum to 3χ. The opening cross terms receive the factor λ because the center is C instead of c₀. Finally 3x*(G−B)x=4.5·6β²/7.72715. This proves the identity even if a different frequency supplies μ. [Principal.lean](../Principal.lean) proves the centering and rearrangement given the Rayleigh and cross term identities. [principal.py](principal.py) uses rational cosine intervals to bound |M₀|² by expanding the autocorrelation of the packed vector (1,…,1,2,…,2,1,…,1)/2 of block lengths 16,48,16. These checks do not formally derive the matrix identities from the stock prover.

## Two uses

For the clipped comparison of [pairphase.md](pairphase.md) the remaining statistic A+J equals

    S + c* + H + 3g + J + λ(ℓ_O+ℓ_I) − log D.

Here J is the support price of [mbudget.md](mbudget.md). In particular H and g must be measured with the same earlier histories as the opening. If only representatives are included in D, the other terms of ℓ_O remain. The nonnegative square contains the fluctuations of all three digits and the openings together. Substitution of a mean for a digit inside H needs its own proof.

For the moment in [gramprice.md](gramprice.md) substitute the identity times d/3 into the exponent. The J in that note is a **different** quantity, a squared matrix norm with an extra weight on the cross block. That route needs an upper expectation for each fixed corner. It requires no hard cutoff on g or the leading group. Both resulting expectation problems remain open. [The replay](cashreplay.md) checks these identities at floating precision separately from the probability claims.
