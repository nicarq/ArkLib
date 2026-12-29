# Centered L2 response and trace at higher linear coefficients

Use the original weak-lift hypotheses, paired trace, seven T₂ lists, two branches and submeasure of [linearphase.md](linearphase.md). Use specifically its statistic X with g as in [linear4.md](../terminal/linear4.md). Thus the raw linear term Σgᵢzₖᵢ/256 is **not** included. Let Lⱼ be the upper log moment of .096(aⱼ−1090)+λX on that submeasure. Either sign of λ of the given magnitude is allowed. The table gives upper bounds on (L₀+L₁)/2. There is no additional spectral condition on X₂.

| m | λ | Log price |
|---:|---:|---:|
| 0 | 0 | 7.56 |
| 1 | 0 | 7.03 |
| 8 | 0 | 5.81 |
| 0 | 1.2 | 13.05 |
| 1 | 1.5 | 12.78 |
| 2 | 1.8 | 12.43 |
| 3 | 2 | 11.64 |
| 4 | 2.5 | 12.24 |
| 5 | 3 | 12.85 |
| 6 | 3.3 | 12.82 |
| 6 | 3.5 | 13.66 |
| 7 | 3.5 | 12.60 |
| 8 | 3.5 | 11.93 |
| 8 | 3.7 | 12.72 |

Here m=0 is automatic. For m=1 use [prioropen.md](prioropen.md), which imposes no fixed-row hypothesis. More generally choose a subset of rows 16 through 23 of X₂ as in [phasegrid.md](../terminal/phasegrid.md). Require the distinct nonzero F rows touched with T₁ indices below 65 to be jointly independent on both big signs. Each other touched early multiplier must vanish. This is a rank test before setup at a fixed returned root proposal. At each column k count the chosen rows with nonzero product law, including the grid positions at indices 65 through 68. The minimum count suffices as m, and prioropen.md permits **one more**. For instance all rows with F[4:60] independent and F[60:65] zero give minimum seven by the phasegrid.md geometry. The test may be imposed as an indicator. The larger m estimates do not bound the probability of failing it. Use a lower row of the table on the remaining histories, with the corresponding smaller allowed linear slope.

Use also the five-mask exclusions in [covtab.md](../terminal/covtab.md) at joint cost below 2⁻¹⁴⁵, and the <2⁻²⁰⁰ cost of prioropen.md only if invoked. Earlier costs remain external as in linearphase.md. The result does not price the remaining raw linear shift, the curvature or other shape conditions of the terminal estimate. Use [renyiphase.py](renyiphase.py) after linearphase.py, covtab.py and the earlier checks. Only choices of positive trial integers and initial root estimates use floating point, with every root inequality verified by integer powers.

## A joint centered score

Use exactly the five donors at rows 24 through 28 of X₂ as in fivepredict.md, with the 45-product grid of complete.md. Use wᵢ=1 or 2 for the logical weights, dᵢ=s wᵢ with s=.096·54.25/10⁶. On one site of one column the score of interest is

    Yᵢ(z)=dᵢ(l²+m'²−43)+λgᵢ f(z),
    f(z)=(255/256)(l+1/2)+(15/16)(m'+1/2),

where m' is the balanced middle digit. This f is exactly the periodic function of fivepredict.md. It and Yᵢ have Fourier constant zero on ℤ/256.

For every harmonic the magnitude of the transform of Yᵢ is bounded by bᵢ times the corresponding magnitude for f, where

    bᵢ² ≥ (|λgᵢ|+(16/15)dᵢ)² + (5.37dᵢ)².

We use the rounded positive upper values in scores(). To see the bound, for a single balanced digit j use j²−21.5=(j+.5)²−21.25−(j+.5). The even and odd parts about −1/2 have transforms in quadrature. At frequency l'≠0 on ℤ/16 the ratio of the even to the odd magnitudes is |cot(πl'/16)|, by differentiating the finite geometric sum twice, or taking its cyclic first difference. For the low digit the transform is supported on multiples of 16. For the middle digit each transform acquires the same factor from a block of 16 consecutive inputs and vanishes on these multiples. Thus on each nonzero harmonic there is at most one digit to consider, and (16/15)cot(π/16)<5.37 gives the claim.

Write A=Σ bᵢ, B=Σ bᵢ², S the largest sum on a shifted set of singleton positions. The checker evaluates these using the cosine enclosures from linearphase.py. At fixed donor masks and translations use the occupancy and overlap exclusions of covtab.md. Uniformly at a single position,

    |E Yᵢ| ≤ 2 bᵢ,     E Yᵢ² ≤ 49 bᵢ².

Indeed let a be the absolute Fourier coefficients of f. For the two bounds sum respectively a and a∗a against the single-site character bounds. These are 1 at zero, zero at 128, G^(180 j²) at true frequencies ±j for j=1,…,7, 15⁻⁵ for their aliases and .64^155 elsewhere, by fivepredict.md. The convolution here is cyclic. This is checkscore(). Use the same off-diagonal covariance bound Xᵢⱼ as in fivepredict.md multiplied by bᵢbⱼ. That argument takes the absolute value of each difference between a joint and product characteristic before summation. The subtraction for two first harmonics is a subtraction on those **characteristics**, independent of the two score coefficients. Thus it still applies for the unequal score vectors. No covariance cancellation between different terms of either score is assumed.

## Centered moment and remaining phase

At fixed masks and non-donor data the donor grids are independent over the 1024 columns. For the centered score summed across i in one column use the absolute cap

    C = Σ (14.51 |λgᵢ| + 85 dᵢ) + 2A.

At Hölder weight w use k=1024(exp(C/w)−1−C/w)/C². The series from order two gives a log charge ≤k times the preceding variance upper bound, before the external weight w. For the variance contribution of the diagonal, items 1 and 2 of fivepredict.md use

    (49+.144+.75)B + .000008 A²,

as in covtab.md. For the others use that note's uniform log bound .511·6 at tilt 6·1.265 on each ordered pair. Put z=kA²/1.265. The checker verifies z≤6. Exponential Jensen with weights bᵢbⱼ/A², unused weight at zero, and interpolation from zero thus cost at most .511z in the log. In particular no additional raw linear form on the donor masks occurs. Write L(d₀) for k times the full conditional variance upper bound, depending only on the five masks d₀. This proves the bound on log E exp L on their good submeasure used in cov().

For the conditional mean retain only the true first harmonic. Put

    K(j,u)=2048u [A G^(310j²) + (155/130) S (G^(180j²)−G^(310j²))],
    K=K(1,2.388).

Indeed the donor multiplier at i has squared norm 310−nᵢ, where nᵢ≤130 is the singleton count, and Σ bᵢnᵢ≤155S. Apply the chord. Thus across all columns the retained mean V has the form

    Σᵢ aᵢ (1/1024) Σₖ cos(θᵢ+2π z'ₖᵢ/256),

with aᵢ≥0, Σaᵢ≤K and z' the non-donor raw response. The coefficients and phases depend on d₀ and fixed input parameters only. Charge the other harmonics by

    K(2,1.224)+K(3,.827)+1024·41A (G^(16·155) + 15⁻⁵ + .64^155).

This uses the same single-site estimates and Fourier masses as fivepredict.md. The cost called err in scores() already includes the external weight w.

Apply the high and phase separation of linearphase.md. For clarity, first normalize the good d₀ law weighted by exp L(d₀), paying w times the log bound above. If this measure has mass zero the whole estimate is immediate. All remaining phase bounds hold uniformly in the d₀ values and so apply to that normalized law. This prevents any additional Hölder power on L. The Gaussian high estimate uses its own original prospective masks. It remains to bound E exp(V/r) at r≤w on the earlier phase marginal. The C-bin denominator and its power are w+h−r as in linearphase.md.

## Expansion over sites

Split the 1024 columns by floor(k/16) mod 3, using the same powers 22/64,21/64,21/64 and uniform subsets of N=336 positions as in linearphase.md. Do not take Jensen over i. For the exponent in each class put t=K/(rN). Each summand on its chosen k is t times a convex combination of cosines at distinct coordinates, with weights pᵢ≤.026. In fact aᵢ/K≤2048·2.388 bᵢ G^180/K≤.026. Distribute any missing weight up to 1 among the 128 coordinates with the same cap, splitting extra mass equally between two opposite phases at that coordinate. This adds zero and achieves the asserted form.

Expand at each k in the absolutely convergent exponential series. For multiplicity l this is tˡ/l! times the expectation of l independent site choices with probabilities pᵢ and independent fair frequency signs. The resulting integer frequency vector νₖ is their signed count; the complex constant phase has modulus one. Keep as active every k with 1≤l≤4 and νₖ≠0. The probability of cancellation for l=2 is ≤q=.013 and at l=4 it is ≤3q²<.001 by the three pairings. There is no cancellation at odd multiplicities. Columns that are not active still occur in the actual characters. The bounds below allow them to be discarded **only after** mask averaging and the squared-characteristic calculation. This is necessary since each mask is shared across columns.

At fixed earlier state and d₀, average every remaining prospective mask independently, taking the product of absolute values of its conditional characteristics and dropping unwanted factors. Keep the n₀=3,4,4 Z₁ rows of lowgrid.md according to class and the indicated additional rows. Each retained row uses independent packed digit-grid cells on its active addresses in the corresponding comparisons. To clarify the order, first integrate the late Y cells on any row having only partial extra Y coverage and arbitrary offsets, such as row 29. Integrate the row-14 comparison next if invoked, with its offsets fixed. For these partially covered rows apply the square argument below, which removes those offsets. Now apply the joint low-grid comparison keeping the setup prefix. Integrate the chosen independent early F readings on the prefix. For rows 16 through 23 that use both early and late products, leave their late grid positions independent to this last step and integrate all covered cells of that row together. Zero positions make no change. The disjointness of the used cells is immediate from the layout after the grid extensions. These comparisons require only the .07 log allowance proved in prioropen.md, or its weaker version without row 14. No row remains conditioned on an output to which it contributed.

## Bounds for a single active column

Take the absolute characteristic of one mask row on its independent grid. Cauchy bounds its expectation by the square root of its averaged squared modulus. Expand the square with two independent masks c,c' under the original signed colex law, v=c−c'. Grid cells at distinct k are independent. Unused factors and offsets may now be bounded by one in modulus. For an active ν, with 1≤‖ν‖₁≤4, the single-cell factor is at most

    G^‖Pᵀ C_vᵀ ν‖²,

where P is Stock.pack and C_v denotes negacyclic convolution by v. In fact each coordinate of C_vᵀν has magnitude ≤8 and after Pᵀ at most 16. The 16-letter uniform characteristic through magnitude 16 is bounded by G to the argument squared as checked by checkscore().

If j of the N positions are active in this monomial, use Hölder on the pair of masks with exponent j for each covered active cell in this row, padding to j by factors one. Write H₁(j) and H₂(j) for bounds on the jth moments of the displayed factor, respectively for a single occurrence and for any nonzero vector of ℓ₁ norm at most four. They may always be capped by one. Every active column has at least n=n₀+m grid contributions. Including the square roots and multiplying across rows, each single occurrence costs at most H₁(j)^(n/(2j)), and each other active occurrence H₂(j)^(n/(2j)). This step requires no independence between the k terms after summing over masks.

### Single occurrence

Put y=Gʲ. There are 32 sites with weight one and 96 with weight two in the squared norm of the shifted difference. The summed exponent before overlaps is 124 minus the number of singleton hits, counting both masks. For an overlap of weight d the mean correction over signs is (y^(2d)+y^(−2d))/2. Expand in the two supports. Each one-site factor has nonnegative multilinear coefficients. Hence the inclusion inequality with p=.246 from l3/shape.md on both independent masks gives

    H₁ ≤ y^124 [1+p²((y⁴+y⁻⁴)/2−1)]^96
            [1+2p(y⁻¹−1)+p²((y⁻⁴+1)/2−2/y+1)]^32.

A second bound extending both supports to the full shell uses any z>0. For sites of weight d the local generating factor is 1+2zyᵈ+z²(1+y^(4d))/2. Multiply over all sites and divide by 2¹⁹⁶ z⁶². The script takes the smaller bound, using a rounded-up y in the original expectation, which only increases it.

### General nonzero frequency

The map v↦C_vᵀν is injective on integer vectors. Reversal of the negacyclic coordinates is invertible and X¹²⁸+1 is irreducible over the rationals by Eisenstein after shifting by one. Thus for any 0<y<1,

    Σᵥ y^‖PᵀC_vᵀν‖² ≤ Θ(y) = θ(y)^32 θ(y²)^96,
    θ(y)=Σ_{a∈ℤ} y^(a²).

This is just extension to all integer vectors before Pᵀ using the diagonal of PPᵀ. The script sums through 12 and bounds the two remaining tails geometrically. No assumption about invertibility on a finite ring is needed.

Let π(v) be the probability of the signed difference. Its maximum is ≤2⁻¹²⁹ by fixing the first mask. For a positive integer k put Rₖ=Σπ(v)^(1+1/k). Hölder and the preceding sum give

    H₂ ≤ min( 2⁻¹²⁹ Θ(y), (Rₖᵏ Θ(y^(k+1)))^(1/(k+1)) ).

To bound Rₖ let t₀=31/128 and ρ=1/(2⁹⁸ t₀³¹(1−t₀)⁹⁷). The supported signed law is dominated by ρ times the independent signed Bernoulli law of parameter t₀. The independent difference has probabilities μ₀=(1−t₀)²+t₀²/2 at zero, μ₁=t₀(1−t₀) at each of ±1, and μ₂=t₀²/4 at each of ±2. Inside E_π π(v)^(1/k) dominate only the inside probability by ρ² times this product law. Given support overlap l the 62−2l single hits give magnitude one, and each of the l overlaps independently gives zero or magnitude two equally. Therefore

    Rₖ ≤ (ρ² μ₀⁶⁶ μ₁⁶²)^(1/k) (1+p(z−1))³¹,
    z = ((μ₀²/μ₁²)^(1/k)+(μ₀μ₂/μ₁²)^(1/k))/2.

Indeed z≥1 by the arithmetic–geometric mean and E zˡ is bounded by the inclusion inequality at the 31 positions of the first mask. This is entropy(k). The trial function chooses just one of these bounds. Every root comparison used in the proof is rechecked by integer powering.

## Final sum

For t as above put

    y₀=1+q t²/2+.001 t⁴/24+exp(t)−1−t−t²/2−t³/6−t⁴/24,
    b=(1−q)t²/2+t³/6+.999 t⁴/24.

The inactive factor is bounded using maximal cancellation probabilities, and active factors can use the complementary probabilities. Indeed replacing an active choice by an inactive one of cost one is an upper operation in the expansion. More precisely one may predesignate an extra mass of noncancelled choices as inactive until exactly the stated probability is reached. Apply the j-active bound **after** that designation. The resulting exponential moment on the class costs at most

    y₀^N + Σ_{j=1}^N binom(N,j) y₀^(N−j)
       [ t H₁(j)^(n/(2j)) + b H₂(j)^(n/(2j)) ]^j.

This is phases() before taking its log. Use the two class prices and the .07 allowance as in linearphase.md. The remaining bin, image and opening calculations are precisely those in that proof. The reference coefficients w,h,r may differ in the two branches and are those checked in the script.
