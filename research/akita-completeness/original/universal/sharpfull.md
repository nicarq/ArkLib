# Unconditional split trace below 13.37 on a repeated block

Use the exact honest law and exterior E_X of [schurtrace.md](schurtrace.md) at T=96·10⁻⁹. For any nonzero native block repeated 1024 times, arbitrary internal packets and any ordinary query, the first line of that note improves to

    log E 1_good exp(T(54.25 E_X−1090000000)) ≤ 13.37.

This uses **no** lower bound on occupied early F rows, no additional restriction and the same total exception <2⁻¹³⁹. This is a whole exterior trace bound, including the 512 mean cells of the split. Its use for L4 still needs the other hypotheses listed in schurtrace.md. Run sharpfull.py with ../l3 on PYTHONPATH after the checks in schurtrace.md.

## The extra row in cohort one

Keep the D-mask integration in [schurtrace.md](schurtrace.md) and the four moment comparisons of [cohort.md](cohort.md). At t=65 the T₁ product occupies positions 576 through 703 of physical row 23, in D. By marginal.md this whole product has a uniform upper comparison, since there is a full active native product in that part of X₁. Its exception is already included in the earlier costs. On cohort a=1 use the five interior products at t=73,81,89,97,105 and this extra product. For any fixed Fourier monomial, split by Cauchy on the prior setup between the absolute characteristic for t=65 and the product for the other five. The two comparisons, marginal.md and phase10.md, give respectively one and five independent grids, each under a square. They need not hold jointly. This produces exactly the d=3 term used for a six-row part, including the previous common density upper bound. The count is now four parts with five rows, three full parts with six rows, and two half parts with six rows. Consequently price(t) uses (4(u+v)+6x+2y)/16 in the notation of cohort.md.

## First plane

In the generic case of valuation.md at least one of the d summed masks lies outside α³²R in the ring there. Thus the uniform output subgroup contains α¹²⁷R, which contains 2R. Its parity image contains the all-ones vector since (1+X)¹²⁷ has all coefficients odd. Conditional on any full parity the coordinates are independent uniform in their classes, and complementary parities occur equally often. For step r=2 replace the all-even factor F₂ of cohort.md with the arithmetic mean of the all-even and all-odd factors. Indeed the even factor on each coordinate is at least the odd one by the nonnegative Fourier expansion of the translated low score. For a pattern and its complement, the average product is bounded by the average of the two constant patterns, since (A−1)(B−1)≥0 for the products A,B of the individual even-to-odd ratios on the two sets of positions. The other valuation cases retain their earlier bounds.

## Middle first moment

Let x be the sum of squared entries of the d independent mask sums and y their number of entries of modulus one. Compute the exact laws of x and y separately. For each pair of colex cylinders of l3/certificate.py denote their free prefixes by n≥m, their numbers of free choices by k,l, and their forced sets by F,H. The larger prefix is taken first. For each of the g choices of the second support there are t=l+|H∩[0,n)| occupied positions below n and the forced common positions number |F∩H|. The count at overlap |F∩H|+a therefore is

    g binom(t,a) binom(n−t,k−a).

Double for n>m. The scripts verify the distinct prefix lengths and total support-pair count 2¹⁹⁶. At overlap j a binomial number L of matching signs gives contributions 62−2j+4L and 62−2j to x and y. Convolve for d pairs.

For output i write Tᵢ for the sum of the squared mask entries visiting singleton positions after shifting to that output. The singleton set is [0,16)∪[64,80), so Tᵢ has period 64. For each r<16 the four Tᵣ₊₁₆ₗ sum to x and the four output weights agree. With p=.246 and positive t,

    E exp(t Tᵢ) ≤ (1+2p(1−p)(exp(t)−1)+p²(exp(4t)−1)/2)^(32d).

Indeed, conditional on the supports the sign-averaged factor has a multilinear expansion in the two support indicators with nonnegative coefficients. The mixed coefficient is (1+exp(4t))/2−2 exp(t)+1≥0. Apply the inclusion bound of l3/shape.md independently in each mask. Take Chernoff and union over 64 i.

At quantile δ=2⁻ʲ, use lower bounds x₀,y₀ for x,y and upper bound T for all Tᵢ with failure budgets 14δ/16, δ/16 and δ/16 respectively. For the first harmonic, including aliases, the singleton estimate of cohort.md charges G^(2x−Tᵢ). Within each quartet reduce its four nonnegative Tᵢ values to have sum x₀, decreasing each by at most x−x₀. The resulting exponents at x₀ are no larger than the originals. Maximize the average of G^(2x₀−Tᵢ) by filling the four values greedily up to the common cap max(T,ceil(x₀/4)), by convexity. This gives chord(x₀,T). The weight identity proves the same bound after averaging outputs. For harmonics 2 through 7 and the remaining frequencies use the original chord and unit-count estimates with x₀,y₀. These bounds give first(d,j) after rescaling.

## High-frequency second moment

Keep the harmonic estimates of cohort.md through harmonic seven. For the remaining frequencies H, whose distance to 128ℤ is at least eight, let f have precisely the corresponding absolute Fourier coefficients of the centered middle score, and zero elsewhere. Its ℓ₁ Fourier norm is ≤27.352. By the arithmetic checks its squared ℓ₂ Fourier norm is ≤8. Every Fourier coefficient of f² is therefore ≤8 by Cauchy. At a single site the conditional expectation of f² is bounded by eight times

    2+4 Σ_{h=1}^7 G^(min(12,h²)x₀)+256·.64^y₀.

This just sums absolute character bounds for the two possible multiples of 128, at most four aliases for each small h, and all other frequencies by the unit-count bound. No assumption of uniform output is needed.

For distinct sites and arbitrary two frequencies in H, count an input position whenever exactly one of the two incident summed-mask magnitudes is one and the other is zero. At each counted position pay .64 in the conditional characteristic, by the same prepacking single and paired argument as in cohort.md. This works also with different harmonics at the two outputs. All other positions cost one. For one independent pair of masks and positive fugacity z the site weights at magnitudes 0,1,2 are respectively

    g=(1+2z²,4z,2z²).

Use the calculation of mask.md on displacement cycles. For moment order k set Kᵢⱼ=.64^k when {i,j}={0,1} and one otherwise. With Aᵢⱼ=gᵢ Kᵢⱼ and L the cycle length truncated to eight, the price per mask pair is

    min(1, tr(A^L)^(128/L)/(2²⁵⁸ z⁶²)).

The signs have disappeared from this necessary magnitude pattern. Diagonal similarity makes the transfer symmetric and decreasing even cycle length can only increase its normalized trace root. Raise to d for d independent sums. The Lᵏ triangle inequality over displacements and Markov give high2(d) as in harmony.md. Normalize f by 27.352, using the diagonal estimate above for equal sites and this bound for unequal sites. To obtain a combined upper quantile at δ, evaluate both at δ/2 and take the union bound, with the trivial bound one at the final step. The resulting square-root estimates and the seven lower harmonics enter the same L² triangle inequality as in cohort.md.

The quantiles for this bound, the first moment and the low-plane factor can now be aligned by the nonnegative series argument in cohort.md. No independence between them is used. The revised function performs that sum. The two energy-bin ranges use (w,h)=(.62,.28) through bin 20 and (.58,.38) thereafter, with the original determinant and image charges.
