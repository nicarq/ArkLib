# Different prices on the three L2 digits

Use the same weak lift, retained honest submeasure, earlier comparisons and scalar definitions as [maskshare.md](maskshare.md) and [sharedpoint.md](sharedpoint.md). These estimates apply at every fixed input and ordinary query and each returned root proposal satisfying the lift. With the centered low and middle digits and raw linear statistic of [linearcombo.md](linearcombo.md), put

    y=(255/256) Σ gᵢ(lₖᵢ+1/2),
    z=(15/16) Σ gᵢ(mₖᵢ+1/2),
    χ=ℓ+y+z,    τ=2|ℓ|+3.2(|y|+|z|).

For each fixed triple of signs take S=±2ℓ±3.2y±3.2z. Use L₀,L₁ of maskshare.md with λχ replaced by S. The new upper bounds, in nats, are

    L₀ ≤ 18.70,    (L₀+L₁)/2 ≤ 20.39,
    log E exp(1.3 S) ≤ 20.64,    log E exp(1.5 S) ≤ 26.47.

The second line uses sharedpoint.md with no trace tilt, also in its earlier marginal version. Consequently τ>85 costs less than 2⁻¹⁴² on that marginal by the eight signs at 1.5. This is an additional exclusion. For a positive estimate with S replaced by τ pay log 8 once, or keep only the signs needed in that estimate. These prices do not bound a whole matrix. Run [multirole.py](multirole.py) after the two preceding checks.

## Justification

In the first line use the maskshare.md proof with magnitude 2 on every raw term and 3.2 on the periodic terms. This includes the raw part on the five whole donor masks. The translations, mask compensators, grid and opening estimates involve the raw coefficient alone. The centered donor estimates and phase use the periodic coefficients. For the second line use exactly this separation in sharedpoint.md with both magnitudes scaled by 1.3 or 1.5.

The signed periodic coefficients still satisfy the harmonic bound of [renyiphase.md](renyiphase.md). At each nonconstant harmonic only one digit contributes. Its odd coefficient has the same absolute upper bound by the triangle inequality with the linear part of the energy. The even part is unchanged and remains in quadrature. All score covariance comparisons take absolute values after subtracting the product characteristic from the joint characteristic, before multiplying by score coefficients. The cap coefficient 14.51 exceeds 7.5(255+240)/256. No step in the phase sum requires a particular initial angle of a cosine. The same mass, site and cancellation bounds therefore apply. In the signed comparison keep τ≤85 until taking absolute values on nonzero modes. This implies |S|≤85<116. Drop the cutoff in upper estimates on the positive extension. As before the separate V price is unchanged.

The checker evaluates the previous proofs with the periodic coefficient passed only to scores and cov. It resets the parameter cache before and after each calculation. The paired trace uses the new trial rows at phase totals 110 or 135 with image weights 0 and .04. All activity counts are checked.
