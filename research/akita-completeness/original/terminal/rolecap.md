# The rank-four contrast between response digits at frequency one

Use the full-substitution matrix of [leafplane.md](leafplane.md) and the scalar prices of [multirole.md](../universal/multirole.md). The part calculated here keeps the real projection of each of the three global digit means onto the packed mean at frequency one. Its contribution between the two contrast directions can be bounded using χ and τ alone. This is a decomposition of the **input amplitude** before taking its Gram. The remaining amplitudes and their cross terms still have to be controlled.

Write M for the frequency-one coefficient of the packed mean as in [linear4.md](linear4.md). Let g₀ be the scalar multiplying the real Fourier inner product in the definition of gᵢ there. Set

    a=1024 g₀ |M|²,    b=273a/256,
    L=256y/255,   N=16z/15,   H=χ−L−N.

For each digit average its frequency-one coefficients over the 1024 cells and project onto the real line through M. The three answers in order are M times

    m₀=1+L/a,     m₁=1+N/a,     m₂=−17/256+H/a.

The low and middle formulas follow by centering at −1/2. The high formula follows from the exact integer relation h=(z₂−l−16m)/256, centered at 8.5/256. In particular y,z use logical digits before packing.

On rows r=0,…,5 form the frequency-one array with entries M m_{j−r mod 3} in columns j<512. This is the digit pattern of 512r+j. Retain only this frequency and its conjugate and no other rows. Let Q project in the first frequency onto the complex space

    vᵣ=vᵣ₊₃ for r<3,    v₀+v₁+v₂=0,    vᵣ=0 for r≥6

and its conjugate. This gives real rank four, orthogonal to the moving plane of [orbitplane.md](orbitplane.md). Apply Q to the input mask argument of the indicated array. Its Gram contribution with the upper covariance weights of leafplane.md at t≤.091, before any mean, energy or shell subtraction, is bounded above by dQ, where

    d=.0404 [(b−χ+1.5(L+N))²+.75(L−N)²].

Indeed each column has weight at most W=1/(1−2·.091·21.25·3234·8/10⁶). Each residue class has at most 171 columns. Replace the actual counts by 171 and every weight by W in this positive Gram. For each triplet the three-point Fourier transform diagonalizes the cyclic array. On Q both squared singular values with the factor M removed equal

    2 |m₂+ωm₀+ω²m₁|²,     ω=exp(2πi/3),

where two counts the duplicate rows. The modulus squared equals the bracket in d divided by a². The same-frequency physical weight is 1.75. The checker uses [principal.py](principal.py) to verify

    342·1.75 W |M|²/(10⁶ a²) ≤ .0404,     7.73249≤b≤7.73250.

## Prices on a central region

On τ≤85 and |χ|≤36.25 the uniform upper bound for d is 92.62. Adding τ≤2.3χ+6 gives these smaller bounds.

| χ interval | 0–8 | 8–12 | 12–16 | 16–20 | 20–22 | 22–26 | 26–30 | 30–36.25 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| d | 7.10 | 6.52 | 5.58 | 10.48 | 13.51 | 20.73 | 29.49 | 42.52 |

Run [rolecap.py](rolecap.py). The feasible region in (χ,y,z) is the intersection of the χ slab and the linear inequalities obtained by expanding τ over all signs, using ℓ=χ−y−z. The region is bounded. A convex quadratic reaches a maximum at a vertex, and each vertex is the intersection of three linearly independent active planes. The checker solves all such triples exactly by determinants and uses the two endpoints for b. The additional central-region condition is not an exclusion. On its complement one can use the sign prices of multirole.md instead of the single χ price. This note gives no total for the joint event.
