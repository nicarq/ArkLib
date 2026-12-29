# Paying the low-digit perturbation of the centered square

Use the one-donor version of shape4.md with either Full opening estimate. This replaces its centered-square test J by tests using only the array with the same low cells as in rayproof.md replaced by means. The other tests below still depend on actual low values. All claims intersect the tests and use the same original first-success law. This step does not prove the incidence of the remaining conditions.

## Statement

Use millions as in shape4.md. Write X for the real projector onto the fixed direction x and its conjugate. Use the real P=I−X, the first-six projector Π, u=x*Πx, h=1.4 and the fixed subtraction Δ=1.5Π. Denote the weighted full convolution map divided by 1000 by V+L, with V using exactly the mean replacements of rayproof.md. Then

    B=(V+L)ᵀ(V+L)−Δ,   B₀=VᵀV−Δ.

Keep the tests λ_max(PBP)≤5 and x*B₀x+‖PBx‖²/17≤23.55. Require the middle plus high packed energy of Z₂ to be at most 5070000. Require tr (I−Π)VᵀV≤300. There are no extra comparisons beyond this one-donor version.

Form three classes c=0,1,2 with paired input rows c,c+3. In class c take the columns j≡c mod 3 with j<510 and floor(j/8) different from the donor b. There are n_c≤170 of them. Only in those columns and on this pair does L vary for this class. In the following V_c denotes the restriction of the output to these columns, with its input partitioned into S (this pair), O (other first-six rows), and T (the last six). Require

    ‖[6 V_c,S, √6.5 V_c,O, √3.25 V_c,T]‖² ≤ 105.

Brackets stand for horizontal concatenation. Let D be constant on each paired input block with diagonal 21·392 n_c/10⁶ and zero on the last six rows. Form

    C=B₀+D−hΠ−23X.

Split matrix positions into three disjoint sets. Set S consists of entries within one of the three paired diagonal blocks. Set T consists of entries with both indices in the last six rows. Set O consists of all remaining entries. Require

    2.2 ‖C_S‖_F² + 2.6 ‖C_O‖_F² + ‖C_T‖_F² ≤ 712.

Then the joint estimate has log below −92.05 apart from earlier comparison exceptions. The checks are in perturb4.py after shape4.py.

## Reduction

After removing the designated conjugate plane, ‖H‖≤5. Moreover ‖H‖_F²≤‖B−23X‖_F². Indeed in each of the two frequency blocks, subtracting a rank-one positive semidefinite matrix leaves the ordered eigenvalues at least the next eigenvalues of B by interlacing. Take positive parts, square and sum. In the other blocks the positive part itself is contractive in Frobenius norm.

Let Q=LᵀL−D, N=LᵀV. The former is supported on S, and N has output rows in the first six only. Expand around hΠ and use the shape4.md trace identity. For A=1/(1−1/2.2−1/9) this gives

    ‖H‖_F² ≤ 2h(224 E/10⁶−1152)−768h²−4h·23u
               +712 + A ‖Q‖_F² + M,
    M=Σ_c (36‖L_cᵀV_c,S‖_F²+6.5‖L_cᵀV_c,O‖_F²+3.25‖L_cᵀV_c,T‖_F²).

Here E is the total Z₂ energy. Indeed the residual square is that of C+Q+N+Nᵀ. On S use weighted Cauchy with multipliers 2.2,A,9 on C,Q,N+Nᵀ. On O use 2.6 and 1.625 on C,N+Nᵀ. Symmetrizing N costs at most four on the first six rows and exactly two against the last six. The three output row pairs of N are disjoint.

## The linear term

At each class separately, conditional on the other donor positions, the selected centered low logical vectors have subgaussian proxy 22 jointly. They leave V_c fixed exactly as in rayproof.md. The raw-to-weighted-convolution linear map from a vector of logical digits to L has squared operator norm at most .000448 for the Frobenius target. In fact its squared Frobenius output is 224/10⁶ times the packed energy, at most twice the unweighted logical energy inside that factor. Thus the linear map into the three weighted blocks of M at a fixed class has covariance-proxy norm at most 22·.000448·105.

The trace proxy for one target block with multiplier k is k·.018304 tr V_c,blockᵀ V_c,block. To verify, use an identity covariance in the logical digits at a single position. After packing the covariance is diagonal of trace 224. Summing over cyclic shifts in one input row gives output covariance 224 diag(w)/10⁶, with w the output weights. The second input row doubles this. For each fixed cell of V the extra weight changes its Frobenius square by the factor 416/224, from summing the squared weights. Including 22 gives precisely the claimed coefficient. The sums of the unweighted block traces over classes for S,O,T are at most 13,1145,300 respectively. For S use 1020 packed mean cells of energy 56. For O use the middle and high test and the factor 224/10⁶.

For a slope t on M use Hölder over classes with powers three. The Gaussian determinant bound on each at 3t gives the checker linear(t), using n=3t·22·.000448·105 and the factor 1+n/(1−2n) on the trace cost. This follows from the log series after its linear term. More precisely subtract this conditional trace cost in each exponential before Hölder and use an indicator of the corresponding operator test only. Such an indicator is fixed under that variation. The total trace bound is applied on the original intersection before splitting into those three factors. Thus no independence among classes or conditioning on all the tests was used.

## The centered quadratic term

On the one-donor comparison at fixed masks the centered low logical vectors are independent across all their positions. As in column4.md split each into the vector of its conditional means given parity, with entries ±1/2, and a sum of independent sign bits scaled by 1,2,4. The former vectors have joint proxy one by the four-interval argument there. Call the convolution map from the former R. Then tr RᵀR≤12.8 by summing 1020 energies of 56 with factor 224/10⁶.

First exclude ‖L‖²>5 or ‖R‖²>.24. Each costs less than exp(−130) before selection and comparison. Indeed by the output weight bound two it suffices to control each unweighted single-frequency two-row matrix, at thresholds b=2.5,.12 for its squared norm. At any fixed complex unit vector its outputs have real covariance proxies 112v/10⁶ per real coordinate with v=22,1 respectively. There are at most 170 complex outputs. Use the Gaussian determinant comparison, then the sphere argument of colorproof.md in dimension two, paying 1/z for a squared projection exceeding 1−z. With t=134,3000 respectively and z=1/(tb), the price including three pairs and 64 roots is at most

    192 tb exp(1−tb) (1−224tv/10⁶)^(−170).

Write U=LᵀL−D−RᵀR. On the retained event ‖U‖≤5, by the two eigenvalue bounds on LᵀL and D+RᵀR. We bound its exponential square before using

    ‖Q‖_F² ≤ 1.35 ‖U‖_F² + (1+1/.35)·.24·12.8.

The following argument gives the function quad(t) for the log cost at slope t on ‖U‖_F².

### Projected Gaussian integral

Let Y be a standard real Gaussian in the space of symmetric matrices supported on S commuting with the simultaneous signed shift by four, using the real Frobenius inner product. It contains U. In a unitary Fourier basis each pair has sixteen independent Hermitian blocks of size eight and their conjugates. Each block combines four frequencies and two rows. Its real Frobenius contribution includes a factor two for the conjugate, so the Gaussian block has variance 1/2 per orthonormal Hermitian direction. The real dimension is 3·16·8²=3072.

Linearize the square with exp(√(2t) tr YU). Restrict Y to ‖Y‖≤k=11+5√(2t). Completing the square shifts the Gaussian by √(2t)U. The restricted integral retains a fraction at least 1−10⁻⁶. Indeed for the centered Gaussian, use a 1/8-net of size ≤17¹⁶ on the complex unit sphere of each block by disjoint balls. If its operator norm exceeds 11, some net Rayleigh quotient has modulus above (3/4)11 by expanding the difference of the two forms. Its real variance is 1/2, so the total probability is bounded by 96·17¹⁶ exp(−(33/4)²). The checker adds .00001 in log and rounds the radius upwards.

### Conditional sign integral

Hold the parity vectors r fixed on the R test and let D_y denote the linear map from a logical vector y to its weighted convolution matrix. For fixed Y write tr Y D_yᵀ D_y=yᵀB_Y y. This is a block diagonal quadratic over the varying positions. On each position of a given class the block has the form, up to unitary conjugation and choice of Fourier signs,

    (128/10⁶) packᵀ F* (Y_pair ∘ W) F pack.

Here F is the unitary negacyclic transform on each of two input rows. The matrix W repeats the Fourier output weight 2I−11*/4 within each quartet across row pairs. This identity follows by writing the unweighted convolution as multiplication by the unnormalized evaluations, and the output norm as their Fourier weight form. Complex conjugating the whole formula has no effect on the real map or the bounds. W is positive semidefinite of constant diagonal 7/4. The Schur product with W sends −kI≤Y_pair≤kI into the corresponding interval with k replaced by 7k/4. Since the packing norm squared is two,

    ‖B_Y‖ ≤ .000448 ‖Y‖,
    ‖B_Y‖_F² ≤ 170·.000256² [49/16 ‖Y_equal‖_F² + 1/16 ‖Y_other‖_F²].

Equal refers to equal frequencies across the two inputs, a subspace of dimension 3·16·4·2²=768. The orthogonal complement in this space of matrices has dimension 2304.

Write the centered bit part as Sε with SSᵀ=21I and independent signs ε. The conditional expectation of D_{Sε}ᵀ D_{Sε} is D, since the packing covariance is diagonal and the weighted shifted sum is 392 in every shift. In tr YU only the off-diagonal part A of SᵀB_Y S remains, together with the linear term 2εᵀSᵀ B_Y r. Its squared Frobenius norm bound is ‖A‖_F²≤21²‖B_Y‖_F². The operator norm is at most 37‖B_Y‖ since deleting the diagonal adds at most the largest squared bit weight 16 times ‖B_Y‖.

At fixed parity and test Gaussian drop the L test from the nonnegative integral. Replace each sign by an independent standard Gaussian, one at a time. The exponent is affine in that coordinate, and cosh x≤exp(x²/2). Tonelli allows the comparison even with mixed remaining variables. The resulting integral is finite because w=2√(2t)·37·.000448k<1. Its log is bounded by

    2t [ l·21²‖B_Y‖_F² + 42 ‖B_Y r‖²/(1−w) ],
    l=1+2w/(3(1−w)).

Indeed the determinant has no linear term because tr A=0. Bound the series from degree three by its absolute geometric upper bound. The inverse in the linear term is bounded by 1/(1−w).

### Integrating the remaining Gaussian

The squared norm ‖B_Y r‖² is a positive quadratic form in Y. By polarization its underlying map is the adjoint of y↦D_y applied to RY, and hence the square is ≤.000448‖RY‖_F². Its operator bound is .000448·.24. Its trace bound is .000448·4·12.8 since E Y²=4I on the first six rows. For the latter use unitary invariance of each Hermitian block and its expected trace square 8²/2. Apply the preceding two bounds to the log integrand and extend the Gaussian domain back to the whole space. This gives a positive quadratic majorant with trace and operator bounds tr,n in quad(t). The ordinary determinant estimate gives tr·(1+n/(1−2n)). This finishes the quadratic price uniformly for retained parity vectors.

## Combining the prices

Use shape4.md with f=5 and substitute the new expression for the Frobenius square. The four terms for the energy E, the quadratic price, the linear price, and the leading slope use Hölder weights .07,.09,.18,.66 respectively. The low energy price is the one-donor calculation with the new middle-plus-high cutoff. All four are on the same comparison grid with one fresh prospective L2 mask. Charge the density 1.01² once, including the separate two new spectral exceptions at their trivial price 41. Use the previous μ>33 bound, tail and common exceptions as in shape4.md. Run python3 -B perturb4.py. Both final logarithms are below −92.05.
