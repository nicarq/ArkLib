# A test on four inner masks for the rarer L4 tier

Take the unmodified L4 attempt and any fixed physical source as in [tierprice.md](tierprice.md). Keep the energy E, the first four rows of centered Gram blocks H and the notation ξ, Z, T, h of [coherent.md](coherent.md). Write a=(1,1,1,1)/2 and A=a*H(ξ)a. Then

    p₄ < 1/200,   E ≤ 28,000,000    ⇒    E > 25,033,103 + (.357/64) A.

In particular A≥|Th|²−Z/4 when using the actual X₄. This increases the coefficient μ in the pointwise test from .1755 to .357. The later raw comparison needs its own bounds on the shift. The proof only tests the inner-mask distribution. It changes no masks or acceptance decisions and requires no property of earlier randomness. Run `python3 -B shelltilt.py` with [shellfit.py](shellfit.py) and [shellgram.py](shellgram.py). All estimates use rational upper or lower bounds.

## Reduction to a weighted expectation

Use the independent uniform inner masks of [positive.md](../quadratic/positive.md). Write E₀ for full signed-shell expectation on a single row, I for its exact inner event, θ=P₀(I)≥.7115 and Eᵢ for expectation conditional on I. Use Eᵢ also for the independent product when several rows occur. Let Y be the centered energy on all L4 rows and σ² its variance, as in [uniform.md](../uniform/uniform.md). Set D=31E−776026197. On the stated event D>.19σ. Indeed the optional extension there uses σ itself in the fourth moment argument, and the passage and range prices are those of tierprice.md. If σ=0, then D>0 by the same passage and range comparison. Also

    Pᵢ(Y≤−D) < .005/.9927 + .000265,     Eᵢ Y⁴ ≤ 16.5 σ⁴.

For any weight f between zero and W, this implies

    Eᵢ[f Y] ≥ −D Eᵢ f − .0396 W σ

by Hölder on the indicated lower tail. It suffices to take A>0. We will prove, with parameters allowed to depend on the single inner law,

    Eᵢ f ≤ M,    Eᵢ[f Y] ≤ −8p g A + (z+10⁻²⁰) σ,
    4g ≥ .357 (M+(z+10⁻²⁰+.0396 W)/.19),    p=31/128.

This proves the claim since 31·25033103≤776026197 and 64·8p/31=4.

## Fourier coordinates and variance

Index paired roots by G={1,3,…,127}, multiplying modulo 256 up to sign. For one mask put Xᵣ=c(ξʳ)/√31 and yᵣ=|Xᵣ|², with X₋ᵣ=conj Xᵣ. Then the average of yᵣ on G is one by Parseval, Eᵢ yᵣ=1 by the odd-substitution symmetry and each yᵣ≤169/31<5.452 on I. Write y=y₁ and X=X₁. With row labels i,j let hᵢ(r)=Hᵢᵢ(ξʳ), hᵢⱼ(r)=Hᵢⱼ(ξʳ) for i<j. Each hᵢ has sum zero since its block has zero trace. The terms in Y supported on the first four rows are

    2p Σᵢ,ᵣ hᵢ(r)(yᵢᵣ−1) + 4p Σᵢ<ⱼ,ᵣ Re(hᵢⱼ(r) conj Xᵢᵣ Xⱼᵣ).

All other terms have conditional mean zero given those rows. With u=p·30/127, the variance lemma of uniform.md, **retaining the denominator θ** when conditioning a diagonal block, gives

    σ² ≥ 4p² β Σᵢ ‖hᵢ‖² + 8p² Σᵢ<ⱼ ‖hᵢⱼ‖²,   β=.628 u/(θ p²).

Indeed each block Frobenius square counts both members of each pair. Likewise for any real unit vector h on G summing to zero, the unrestricted second moment of h·y is u/p² and its conditional second moment is at most 1.18². The unrestricted formula follows by using the zero-diagonal symmetric negacyclic matrix with those eigenvalues in the full-shell second moment formula.

## The weight

For k≥0 write

    Rₖ(t)=Σₙ≥₀ (−t)ⁿ/(n!(n+k)!),    Jₖ(2√t)=t^(k/2) Rₖ(t).

For the four first-frequency values set s=|Σᵢ Xᵢ₁|²≤88. Use

    f=.178 + Σₐ bₐ R₀(a s),
    (a,bₐ)=(.195,.794),(.65,.702),(1.383,.267).

It lies in [0,W], W=.178+Σ bₐ. The upper bound follows from the angular representation below. For the lower bound use the series through n=49. Beyond this point it is alternating with decreasing magnitudes. The resulting polynomial is nonnegative on [0,88] by `positive` in shellfit.py. This function converts to Bernstein coefficients on the interval by expanding each power, then subdivides at the midpoint by repeated averaging with powers of two cleared. Nonnegative coefficients suffice since the basis is nonnegative.

The uniform angular average of exp(2i√a Re(eⁱᵗ Σᵢ Xᵢ₁)) is R₀(a s). For a single value X, expanding both exponential series gives angular coefficient i^|k| J_|k|(2√(ay)) exp(ik arg X) at integer k. At zero use the continuous extension. The bound |Rₖ(t)|≤1/k! for t≥0 follows by averaging exp(2i√t u) on [−1,1] with probability density proportional to (1−u²)^(k−1/2). The 2n-th moment is (2n)! k!/(4ⁿ n!(k+n)!) by integration by parts, giving k!Rₖ(t). Truncate each angular series to |k|<128. Since √(ay)<3, the lost absolute sum is at most 3·3¹²⁸/128! per factor. Expanding the product error, even after summing the three weighted averages, gives a uniform error <10⁻²⁰. This contributes at most 10⁻²⁰ to the mass and 10⁻²⁰ σ to the mixed expectation.

Signed shifts act by Xᵣ↦ξʳ Xᵣ. Thus on a row without a cross term only harmonic zero survives, including for any insertion yᵣ−1. On a cross term exactly the harmonics r and −r survive on the corresponding rows. Their i-powers multiply to −1. Set

    mₐ=Eᵢ R₀(a y),    vₐ=Eᵢ[y R₁(a y)],
    Bᵣ=Σₐ bₐ mₐ³ Eᵢ[R₀(a y)(yᵣ−1)],
    Nᵣ=Σₐ bₐ mₐ² |Eᵢ[conj Xᵣ exp(ir arg X) Jᵣ(2√(ay))]|².

The truncated weight has mean .178+Σ bₐ mₐ⁴ and mixed expectation

    2p Σᵢ hᵢ·B − 4p Σᵢ<ⱼ Re hᵢⱼ·N.

In particular N₁=Σ bₐ mₐ² a vₐ². Write e for the first coordinate unit vector, P for projection orthogonal to constants, and O for projection onto the vectors that have first coordinate and sum both zero. By 4A=Σ hᵢ(1)+2Σ Re hᵢⱼ(1), Cauchy with the variance bound gives the desired mixed inequality with

    z² ≥ (4/β)[(64/63)(B₁+63g/64)²+‖O B‖²]
             + 12[(N₁−g)²+(Σᵣ≠₁ Nᵣ)²].

Here B sums to zero, ‖Pe‖²=63/64 and the pair count is six.

## Exact unrestricted moments

The functions in shellgram.py calculate moments before conditioning. For a list of odd labels r, expand a product of unnormalized evaluations c(ξʳ) by taking one derivative per labeled factor. With an auxiliary support variable z, the generating product is

    ∏ⱼ (1+z cosh(Σᵣ tᵣ ξʳʲ)),    0≤j<128.

In its logarithm the derivative for a block of size m is zero for odd m. For even m the sum over sites vanishes unless the block labels sum to 0 modulo 256. In that case its value at zero is

    128 Σₗ≥₁ (−1)^(l+1) (l−1)! C(m,l) (z/(1+z))ˡ,

where C counts partitions into l nonempty even blocks. This follows from log(1+t(cosh x−1)) at t=z/(1+z). `even_partitions` chooses the block containing a specified first factor. The derivative of the original product sums products of these logarithmic derivatives over block partitions and restores (1+z)¹²⁸. Consequently a power l of z/(1+z) costs binom(128−l,31−l) before division by binom(128,31). Normalize each X by √31 at the end.

In `parts` the eight multiplicities come in consecutive ± pairs at four labels. `blocks` enumerates the block containing the first remaining item, with binomial multiplicities on the others. A block's four signed count differences give its resonance test, up to simultaneous sign. The zero vector always passes. The list `variables` includes every possible nonzero test since the four pairs have each multiplicity at most 4,1,4,1 and the block has even size. `relevant` drops tests that no longer fit either orientation. Thus memoization by the surviving tests and multiplicities preserves the exact sum.

For v∈G and j=1,2,3 form

    Dᵥⱼ = (1/64) Σᵣ∈G yᵣʲ yᵥᵣ.

By symmetry E₀ Dᵥⱼ D_wk equals the average over g∈G of E₀ y₁ʲ yᵥ y_gᵏ y_wg. These are the four labels 1,v,g,wg in `gram`. `terms` puts them over the common normalization 31⁸. Averaging D_w1 over w gives one identically. The returned `means,cov` therefore give the exact first moments and covariances of all D. In particular D₁ⱼ is the empirical moment of order j+1. The second table, `harmonics`, gives the mean and covariance of

    Uⱼ = (1/128) Σᵣ odd mod 256 Xᵣ³ conj X₃ᵣ yᵣʲ,    j=0,1.

These are real by pairing. Use labels 1,3,g,3g with the displayed multiplicities and average over all odd g modulo 256 in the product. In both calculations the odd substitutions are permutations with signs of the unrestricted coefficients.

## Estimating the conditional moments

For any single-row observable take its odd-substitution average J without changing either expectation. Write V=D₁₁ and x=Eᵢ V−E₀ V, v=Var₀ V. Project 1_I/θ−1 onto V−E₀ V in unrestricted L². Then, for h=Cov₀(J,V)/v,

    |Eᵢ J−E₀ J−xh| ≤ k √(Var₀ J−vh²),
    k²=1/θ−1−x²/v ≥ 0.

The checker finds .05253<v<.05254 and |x|<.15. It covers θ by intervals of width .01 starting at .711 intersected with [.7115,1], and x by intervals of width .002 with centers (2j+1)/1000 for −75≤j<75. It skips only boxes for which the upper bound on k² is negative.

The rows of `fits` are polynomial coefficients in y in ascending order divided by 10⁹. The error caps in `errors` are divided by 10⁶. For each a the targets in order are

1. R₀(a y),
2. y R₁(a y),
3. (y−1)R₀(a y),
4. R₀(a y) again, now with a cubic,
5. R₃(a y), with the error multiplied by (a y)^(3/2).

The checker uses the series through term 18 and the first omitted term on [0,5.452], including a multiplier at most 32 for the errors. Both signs of the polynomial difference are checked by the same Bernstein method, using the squared inequality on row five. In `bounds` the first three polynomial averages are linear combinations of 1,V,D₁₂,D₁₃, since the empirical first moment is identically one. Use the projection estimate for each and add the respective errors to enclose mₐ, vₐ and Eᵢ[(y−1)R₀(a y)]. This bounds B₁,N₁ and the mass.

For the fourth row let Q be its cubic and let Jᵥ be the average of Q(yᵣ)yᵥᵣ over r. After projection by O the constant term disappears and the rest is a combination of the Dᵥⱼ. In `distant` the first coordinate is omitted and vectors are centered over the remaining 63. Bound ‖O Eᵢ J‖ by

    ‖O E₀ J‖ + .15 ‖O Cov₀(J,V)‖/v + k √‖O Cov₀(J) O‖op.

This follows by the projection estimate in every unit direction, dropping the subtracted square in its variance. The last square root is at most b from `bounds`, checked by the largest absolute row sum of the eighth matrix power against b¹⁶ after clearing denominators. The error from Q to the true function costs 1.18 times its uniform cap by the single-row second moment bound applied to a unit test orthogonal to constants. Summing these estimates with weights bₐ mₐ³ bounds ‖O B‖.

For r=3 insert the last polynomial q₀+q₁ y. The mixed coefficient in N₃ is a^(3/2) Eᵢ[q₀ U₀+q₁ U₁] up to the stated error, since Eᵢ|X₃|≤1. Conjugation preserves the law and thus the expectation is real. Use the unrestricted mean plus .637 times the unrestricted standard deviation in absolute value, since .637²>1/θ−1. For odd r≥5 the squared modulus in Nᵣ is at most

    aʳ Eᵢ yʳ/(r!)² ≤ aʳ 5.452^(r−4) E₀ D₁₃ / (.7115 (r!)²)

by Cauchy and Eᵢ yᵣ=1. Starting at r=5 the step-two ratio is below .034. These estimates give `non`, the sum bound away from r=1.

Finally let lo,hi enclose N₁. In each box use g=(lo+hi)/2+max(0,center of x)/25. Thus g−lo bounds the absolute discrepancy. Substituting the separate upper bounds in z and M proves the coefficient inequality in `certify`. This choice uses only the common inner law, with no union charge. The proof covers an arbitrary fixed source, with no probabilistic statement about its Gram blocks.
