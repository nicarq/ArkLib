# Removing the angular gradient hypothesis

Use [balanced.md](balanced.md) with **no test on MP**. In particular there is no condition on the unsigned square of this operator, its restriction to P, or an adjusted gradient operator. Keep the upper compression inequalities on P and the other conditions of balanced.md. This removes the gradient hypothesis deterministically on the original law, for either activity case, independently of the distribution of the residual matrices. It does not supply probabilities for the remaining hypotheses. Run [velocity.py](velocity.py) after the checks of balanced.md.

## Shape of the gradient

Use the notations of [orbitplane.md](orbitplane.md) for a unit b in U and the plane gradient mB b+η. Let ρ=.875. Then

    ρ² b₆ ≤ b₄²,      0 ≤ δ=⟨b,η⟩ ≤ 4βB³b₄,
    η = δb + ζ,      ‖ζ‖ ≤ 4βB³√((1−ρ²)b₆).

Indeed, writing a=(.625+χ/21.75)² and S,T,Z for the sums of powers 2,4,6 on the last six unnormalized amplitudes, the first inequality follows from

    36(6a²+T)² ≥ 40ρ²(6a+S)(6a³+Z).

The checker uses intervals of width .001 on [0,6], sufficient for the whole signed range. The δ inequalities follow from the scalar derivative bounds there. Both η and b are perpendicular to Q since all first six rows are identical.

For x=y² write H(x)=sinh(y)/y by continuity at zero and D(x)=1−p+p cosh(y). Then

    φ(x)=(g′(y)/y−p)/(4β) = 6(H(x)/D(x)−1)/(1−3p)

is 1-Lipschitz on x≥0. The coefficient of xᵏ in H′D−HD′ is

    ((1−p)(k+1)−p·2^(2k+1))/(2k+3)!.

Its absolute value is at most the corresponding coefficient of (1−3p)D²/6. The checker verifies this for k≤2. For k≥3 the numerator is negative, since the negative term already dominates at three and grows faster. Drop the positive summand, retain only p² cosh² y on the right and use 4/((2k+1)(2k+2)(2k+3))≤p(1−3p)/6. This proves the Lipschitz bound by differentiation. Consequently

    ‖ζ‖²=(4βB)² Var(φ(B² bᵢ²)) ≤ (4βB³)²(b₆−b₄²)

where the index i has mass bᵢ². This follows by writing each variance as half the mean squared difference of two independent copies.

## The inverse on the orthogonal gradient

Write L,C,W for the limits in [roleprice.md](roleprice.md), f₀ for its upper square root of L/2, s=.566t, J₀=1/(1−sf₀), and let

    G=C+sJ₀ W,       a=√(L+295),     b₀=6/(1−6s),
    K=(a/(1+sa)+b₀)/2,     N=K√(1−ρ²).

Here the grade is unmarked. Each sign has tr R²≤2(L+295), so eigenvalue pairing implies λmin(R)≥−a. Thus M=R(I−sR)⁻¹ has spectrum in [−a/(1+sa),b₀]. Subtracting the midpoint shows that for any w in Q,

    |ζᵀM((mB+δ)b+w)| ≤ K ‖ζ‖ √((mB+δ)²+‖w‖²).

This uses only orthogonality. Add the other quadratic terms using the compression bound G P+1.9Q on P and the upper spectral bound b₀ on ζ. In the term above, take the tangent in ‖w‖² at zero. As in roleprice.md the coefficient of ‖w‖² after the inverse update is nonpositive provided

    sv(1+s(G+1.9)+sN·1024√b₆/6) ≤ 1.

Indeed 4β/m≤1/6, B²≤1024 and mB+δ≥mB. At B=0 the gradient vanishes. At v=0 no inverse update is needed. The checker verifies this condition whenever the original angular trial was available.

The quadratic in δ,ζ is bounded by (b₀+K)‖η‖² since G≤b₀ and 2δ‖ζ‖≤‖η‖². The part linear in δ,ζ is bounded by 8βm B⁴(G b₄+N√b₆). Thus use the following polynomial for the angular integral,

    z + (m/2+t m²G) B²
      + (β b₄ + 8tβm(G b₄+N√b₆)) B⁴
      + 16tβ²(b₀+K)b₆ B⁶.

It has nonnegative coefficients, so the previous trapezoid and clipping arguments still apply. No new data enter the fixed rates or earlier comparisons.

## Prices

Use this polynomial in the grade-eight angular trial only. The determinant term is unchanged. The checker repeats the sums of roleprice.md with that substitution, allowing the same .001 for those sums, .15 from balanced.md and the additional 2⁻¹⁴⁴ exclusion from spectrumcap.md. The two resulting conditional joint bounds are exp(−90.84) and exp(−75.72). Doubling still suffices for the respective targets.
