# The realized low plane with no prescribed early row requirement

Fix any input and ordinary query, then any passing root proposal before setup. Work on the original fresh submeasure through L1 passage and one prospective L2 proposal as in universal/blocklow.md, with just one shared setup. Assume all 1,024 native blocks are active. There is no minimum occupancy within a block, native rank, independence of T₀ products or requirement of any active prescribed row t<65.

For the actual low digit statistic P(D′−9632) in universal/spectralbase.md one may use any single line below. The failure mass includes the common pair exclusion. For the residual allowance subtract both that cost and .01155·2⁻¹³⁶ from .992·2⁻¹³⁶. At B≤.370 each listed R suffices by the radical inequality of spectralbase. This bounds the low part alone. It does not charge the remaining joint failure of the pre-mask base or the middle-plane test.

| Per-part exponent | P upper | R | Failure in units of 2⁻¹³⁶ |
|---:|---:|---:|---:|
| 146 | .397488 | 724 | <.0010 |
| 144 | .386236 | 768 | <.0040 |
| 143 | .380735 | 790 | <.0079 |
| 141 | .369978 | 833 | <.0313 |
| 140 | .364741 | 854 | <.0626 |
| 138 | .354548 | 896 | <.2503 |

Run ortholow.py with universal on PYTHONPATH and assertions enabled. The proof uses the estimates in universal/blocklow.md, spacedlow.md, centeredlow.md, dyadic.md and valuation.md. The arithmetic checker uses the existing mask, cell and subgroup routines and independently verifies its new polynomial inequalities. Decimal arithmetic proposes polynomials and thresholds only.

## Frequencies on a part

Take the 27 groups of spacedlow. Each group has n=16w cells with w=1,2,3, of which c receive weight 60 at 3p mod 512 < 240. The rest have weight 25. Put

    Y = (2Dₚ−9632)²,   A = 629408,
    W = Σₚ wₚ Yₚ,     μ = (25n+35c) A,   x = (W−μ)/μ.

Shift all scalar variables by 8 modulo 16. This only changes the phases of Fourier coefficients. Then Y is the square of the weighted sum of 2(z−8)²−43 over 128 coordinates, with 32 weights one and 96 weights two. Its uniform mean is A. In particular Y−A and x have nonnegative Fourier coefficients by centeredlow, even though the signed polynomial used below need not have that property.

At every frequency use j=max(0,416−minₚ val(ξₚ)). The proof of blocklow and spacedlow bounds the absolute integrated response characteristic, before the common factor ρ⁴⁰⁹⁶, by

    L(j) min(1, 2^(16w) max(lazy(m/2),P_m(256))
                   + P_m(128) P₄(j−256) + P₄(j−128)),

where m=48−4w, and L is the single late price for l=5 or 6 eligible late products according to the cohort. The checker rechecks the spacing and counts. This comparison can be used separately at every frequency, including with signed coefficients. More precisely the expectation of a nonnegative polynomial square on the fresh paths is at most the sum of its absolute Fourier coefficients times this price and density. In this comparison retain the common good leaves, drop the other L2 mask factors at fixed X₂, and discard L1 passage only on the nonnegative products of absolute characteristics after the arithmetic-geometric mean reduction. The L1 integer extension agrees on that passage. The resulting bound needs the joint marginal of one T₁ and one T₀ only. The common excluded mass is below 2⁻³⁰⁰⁰⁰. L2 passage or any later restriction may be dropped on the original nonnegative square. No conditional law of a selected mask is used.

## Why a signed test is possible

Take a real polynomial p of degree at most 24. At j≤32 only binary characters (labels 0 and 8) occur. Here replacing p by its coefficientwise absolute value would lose much of the cancellation. Instead bound whole sets of frequencies together by applying one matrix to each cell.

Use four nested frequency sets j≤16,24,28,32 with prices 1, 2⁻¹³, 2⁻²¹, 2⁻²⁵. Each price bounds the corresponding difference from the previous set since l≥4. Charging the entire nested set with that price is conservative. In one cell, for the first three sets the binary frequency must have even parity on every residue class of size 8,16,32, respectively. This is exactly the annihilator of the subgroup in dyadic at those cutoffs. Every class has the same scalar weight throughout. For the fourth set all binary frequencies are allowed. Each set on the part is the product of the one-cell sets.

Let Q₀,...,Q₂₄ be the orthonormal polynomials in Y on one uniform cell, with positive leading coefficients. For one of these four sets F put

    Gᵢⱼ = Σ_{ξ∈F} |Fourier(Qᵢ Qⱼ)(ξ)|.

Choose positive vᵢ=tⁱ with t=3/5 for the first three sets and t=2/5 for the last. Use dᵢ ≥ (Gv)ᵢ/vᵢ. Expand p(x) in products of the Qᵢ on separate cells, with coefficients a_I. The sum of absolute Fourier coefficients of the square on this product set is bounded by

    Σ_{I,J} |a_I a_J| ∏ₛ G_{Iₛ,Jₛ}  ≤  Σ_I a_I² ∏ₛ d_{Iₛ}.

The first step uses factorization of the Fourier transform of a tensor product on the auxiliary group. In the second, write v_I=∏ₛv_{Iₛ} and apply 2|a_I a_J|≤a_I²v_J/v_I+a_J²v_I/v_J and symmetry. There is no assumption that the real cells are independent.

The checker constructs monic orthogonal polynomials with squared norms hᵢ by the three-term recurrence and verifies all lower moments vanish. To compute G it rounds the coefficients of each normalized polynomial toward zero in units of 2⁻¹²⁸⁰, by integer square roots. Since 0≤Y≤19040²<2²⁹, the resulting uniform pointwise error is below 2⁻⁵⁷⁰. For one coefficient of a product the error is below 3·2⁻⁵⁷⁰ by Cauchy and the two unit L² norms. There are at most 2¹²⁸ binary characters, so the addition 2⁻²⁵⁶ to each entry before applying v suffices.

For a binary frequency with a single-weight and b double-weight marks, the transform of Yᵏ equals the 2k-th moment of the sum of the scalar terms using the alternating sign (−1)^z at just those marks. Compute it by binomial convolution. It vanishes when a+b>2k. A class of size l has mark enumerator Σ_{r even} binom(l,r) Zʳ, giving the multiplicities in diagonal(). The approximate polynomial transforms can therefore be summed with integer arithmetic.

## Evaluating the matrix bound

Write x=Σₛ cₛ Zₛ with Z=(Y−A)/A and cₛ=wₛ/(25n+35c). For each cell of weight w form the bivariate polynomial through degree 24 in each variable with coefficient

    H_{a,b}(w) = Σᵢ dᵢ E[Zᵃ Qᵢ] E[Zᵇ Qᵢ] (w/60)^(a+b)/(a! b!).

Take the product over all cells, truncating at the same degrees. Multiply its coefficient (a,b) by a! b! (60/(25n+35c))^(a+b). Contracting this matrix against pₐp_b gives the last bound above by the multinomial theorem. This avoids enumerating the products of basis functions. All local inner products are verified nonnegative on the degree range. Their lower and upper bounds use the exact monic polynomials and norms and integer square roots. All further matrix multiplications round down and up separately on the 2⁻²⁵⁶ grid. Use the lower matrix for a negative pₐp_b. The four matrices are added with their respective prices.

## The other frequencies

For j>32 use the triangle bound with |pₐ p_b| on the bin mass of x^(a+b). All these masses are nonnegative. Compute them exactly with the shift by μ applied before pricing as in centeredlow. Refine the cutoffs through 64 to 40,48,64 instead of the coarse subgroup at 64. Above 64 use the dyadic cutoffs of blocklow. The mask price is nonincreasing, so an upper bound on cumulative spectral mass suffices by summation by parts, provided the j≤32 boundary is exact. This accounts for any coarser subgroup substituted at later cutoffs.

For t=32+s with s=8,16,32 use the exact subgroup α^(128+s)R = 2αˢR. Its dual labels are multiples of 4 with their quotients modulo two constant in each residue class modulo s. Indeed αˢ reduces to 1+Xˢ and the subgroup contains 4R. Within each class either every label is 0 or 8, or every label is 4 or 12. By reflection the transforms of the even digit test at 4 and 12 coincide and use cos(πz/2). Summing the two cases after binomial convolution within a class and multiplying over classes gives extra_cell().

At the bin starts 41 and 49 it suffices to use only the late factors and the two-mask probabilities at r=40,48, bounded by 2⁻³⁷ and 2⁻⁴⁵. To see the binary count in verify_binary(), put d=r−32 and k=32/d. The dual of reduction modulo αʳ in the binary ring consists of period-64 words with the sum of the two 32-letter halves of each period having period d. In fact the annihilation equations are (1+X³²)(1+Xᵈ)f=0, up to invertible shifts. In one residue modulo d there are k pairs of positions in one period, whose binary sums are either all zero or all one. Thus the enumerator of weights in one period is

    ((1+Z²)^k + (2Z)^k)^d.

Double the weight for the full dual character. Use the same full-shell numerator and original colex denominator as in dyadic. The inclusion and even-moment monotonicity there allow the two-mask bound.

## Checking a threshold

For each part i take the proposed p and u. Write x₀=(4u−μ)/μ. The checker verifies p(x₀)>0 and p′(x₀)>0. Round

    x₀ − p(x₀)/(2p′(x₀))

down to a multiple of 2⁻²⁰ and verify every derivative of p there is positive, including the polynomial itself. Consequently Fᵢ(W)=p((W−μ)/μ)² is convex from this rounded point onward, by the signs of its derivatives. Before that point its tangent at W=4uᵢ is nonpositive. Thus on the entire line, with sᵢ=Fᵢ′(4uᵢ)>0,

    Fᵢ(W)/sᵢ ≥ Fᵢ(4uᵢ)/sᵢ + W−4uᵢ.

The checker verifies that the sum of the low matrix bound and the high absolute-coefficient bound, times 2^bits, is at most Fᵢ(4uᵢ). On the common good submeasure the expected sum Σᵢ Fᵢ(Wᵢ)/sᵢ is therefore bounded by ρ⁴⁰⁹⁶·2^(−bits) times Σᵢ Fᵢ(4uᵢ)/sᵢ. On Σᵢ Wᵢ>4Σᵢ uᵢ the random sum exceeds this last deterministic sum. One application of Markov bounds that event, without a factor for the number of parts. The inequalities, including the derivative signs, use exact arithmetic. This step needs no joint grid comparison.

Sum u over the 27 parts and divide by 256·10⁹ as in centeredlow, using the paired-square inequality at the actual permutation 3p mod 512. For exponents 146,144,143,141,140,138 the sums are respectively 101756739814, 98876402937, 97468148616, 94714113882, 93373695646, 90764038917. Each line costs at most 1.001·2^(−bits)+2⁻³⁰⁰⁰⁰. Take a single chosen line. It applies uniformly at a fixed passing root, so no exception on the root or additional presence hypothesis is needed.

The same tangent sum permits combining this test with orthodirect.md on different parts. For each of the nine direct parts choose its own direct bound, or the sum of the spaced bounds on its partition by residue modulo three. Choose before setup, using only the input and the fixed passing root, taking one common exponent. On the intersection of the needed good leaves the argument uses the same price. Charge both families of leaf exclusions and any necessary root exception separately. In particular an early count in one cohort imposes no condition on a different cohort using the spaced proof.
