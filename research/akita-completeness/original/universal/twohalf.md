# A band from two coupled visible halves

Fix a late raw X₂ row and one T₂ band, as in [halfspace.md](halfspace.md). Hold T, the whole band B of setup, and the seven middle products. On leaves where the endpoint pair still has **positive rank on each big sign**, its contribution suffices for comparison to a uniform field image on this band. The mean variation on these leaves is below **2⁻³³⁵**. This retains the observations. In particular the directions of the endpoint pair can be two lines with arbitrary slopes on their respective signs, even if the two visible halves together have only 1024 free words.

One can instead use a single middle product through the eight peers if it has positive rank on **one** sign. Fix the other sign as well. This gives the same price with its own retained observations. Neither test prices the probability of missing the rank. Use [twohalf.py](twohalf.py) and the packing proof of [onefresh.md](onefresh.md).

## The possible dual spaces

Write n=1024. For the endpoint test choose a line of variations on each sign, holding an affine complement. Projection to one visible half on each product amounts to scalar multiplication on each pure sign, because the two halves of that sign differ by a fixed factor ±ι. Thus the direction space on the 2n words is the sum of a line over the field modulo Xⁿ−ι and a line over the field modulo Xⁿ+ι, with each field viewed in scalar monomial coordinates. Translation and the remaining output summands can be arbitrary fixed functions of the observations.

Let W be the scalar orthogonal complement in 2n coordinates. If one line is a coordinate axis, a whole half is free given the other. Use the uniform-half hash of halfspace.md at a cost of at most 2q^((128−1024)/2) for both choices. Otherwise the following statements hold.

* Each projection of W to one half is injective. Any two different possible W intersect only at zero.
* For d=dim W>0 there are at most 2q^(2(n−d)+1) possible W at that dimension.

Indeed reverse the coefficient order of both halves of a dual vector and denote the resulting polynomials by a,b. Reversal implements the multiplication pairing giving the coefficient at n−1 in either factor, since reduction cannot affect that coefficient. Thus a,b satisfy one homogeneous linear equation on each sign with both coefficients nonzero. A nonzero solution determines those two projective equations uniquely. For two solutions the determinant has degree at most 2n−2 and is divisible by both factors, so vanishes. Remove the polynomial gcd from any nonzero solution. This preserves the two equations by irreducibility and degree. Every other solution is a polynomial multiple of the resulting coprime pair. If its maximum degree is r then d=n−r. Normalize one leading coefficient at degree r to one to obtain the count. For the middle-product option the two halves differ on variations by a constant ±ι. This is also a sum of the two lines of that same slope, giving a W of the listed form.

## The frequency calculation

Fix any nonzero scalar output character. On the two halves it gives a product of one-word phases of the eight logical digits. For each word i with digit coefficient vector ξᵢ write Fᵢ(a) for the normalized Fourier transform of its phase at scalar frequency a. On the affine leaf the absolute character average is at most

    Z(W)=Σ_{w∈W} f(w),      f(w)=∏ᵢ |Fᵢ(wᵢ)|.

Thus arbitrary coset offsets cost nothing here. All ensuing expectations are on the unconditioned B marginal. The spaces may depend on B or any other data. For fixed B the diagonal sum in Z² is bounded by max f times Z. Consequently

    Z² ≤ 2 max_w f(w)² + 2 Σ_{u,v∈W, u≠v} f(u) f(v).

By the onefresh.md fourth sums and Cauchy across paired word positions,

    E max_w f(w)² ≤ (2^(−4.657))^n < 2⁻⁴⁷⁶⁸.

Here allowing any w in the full space gives the upper bound by a product of square roots of fourth sums on 2n words. To bound the remaining ordered pairs sum over the possible W. We first establish a one-word estimate that also works when the character uses only one small sign.

## An independent upper estimate for products of two absolute coefficients

Put η=2³²/q and δ=99/q. With D(t)=|sin(16πt)/(16 sin(πt))|, continuously extended, the full digit grid and the triangle inequality give

    |Fᵢ(a)| ≤ η ∏_{j=0}^7 D((ξᵢⱼ−16ʲ a)/q) + δ.

Indeed the q words inject into all 2³² digit arrays and their values are the recomposed residues. The 99 omitted arrays cost δ. To separate paired coefficients replace D by a nonnegative trigonometric polynomial P majorizing it. Let z(t) be the real normalized average of the sixteen exponentials centered at half-integer frequencies −7.5,…,7.5. Take P to be the expected absolute sample mean of 3000 independent ±1 variables of mean z(t). Jensen and variance give

    D ≤ P ≤ D+1/√3000,       P² ≤ D²+1/3000.

As an even polynomial of degree at most 3000 in z this has integer frequencies of magnitude at most 22500. Let Gᵢ(a) denote the resulting positive majorant on the right.

On the unrestricted B law, the coefficients ξ are independent uniforms or paired at distance 64 in each 128-word group with multiplier ±ι. This follows from the invertible projected packing and field pairing of onefresh.md. A product involving at most two G's per word has frequencies at most 45000 in each coefficient. Since 2·45000²<q, any such pair of frequencies whose ±ι combination vanishes modulo q vanishes individually. Therefore expectations of these products are **exactly the same** as for all independent uniforms. This use of polynomials is only for a positive majorant.

Under independent coefficients set c(t)=q E[Gᵢ(0)Gᵢ(t)]. Translation invariance gives the same answer at any two frequencies differing by t. The following bounds are checked in the script.

    sup c(t) ≤ c(0) < 1.07 < 2^0.1,       Σₜ c(t) ≤ 2²¹.

For the first, use Cauchy and Minkowski with the exact discrete second moment 1/16 of D. For the second, one must account for the **same ξ** in the two G's. In particular translation invariance alone does not make the two expectations independent. The discrete sum needs a separate estimate below.

Partition [0,1) into M=65536=16⁴ intervals. The array H=height/10⁸ bounds P there. At each midpoint take the sine ratio, with arguments reduced to [0,π/2]. The fifth and seventh order Taylor truncations bound sine from above and below. Use upper and lower bounds on π of 355/113 and 333/106 respectively, using that sin is increasing up to π/2 and the fifth polynomial is increasing on the upper range. The derivative of the centered exponential sum has absolute value ≤15π<48, giving allowance 24/M for its modulus. Then take the square root after adding 1/3000 to the square, rounding up. Use symmetry for the second half of the intervals.

For each interval s the correlation E[P(x)P(x+y)] for uniform x on the q-grid and y in that interval is bounded by

    Rₛ=(⌊q/M⌋+1)/q · Σᵢ Hᵢ max(H_{i+s},H_{i+s+1})

with cyclic indices. The script multiplies integers in base 2⁸⁰ to compute all sums and checks there can be no carries. It uses a₁=(⌊q/M⌋+1)/q · Σ Hᵢ for the mean of P.

For uniform y=t/q, bound the expectation of the product of the eight R values at 16ʲ y mod 1 by a₀. Each possible string of eight initial base-16 digits has mass ≤1/q since q<16⁸. Sum over these strings. Each R uses four consecutive digits, with missing digits at the end maximized for that factor. The recurrence starts with the last digit, prepends two more, then adds the other five from right to left, summing out the digit no longer needed and retaining the first three in the current suffix. With the common scale factors restored this gives

    Σₜ c(t) ≤ q²(η² a₀+2ηδ a₁⁸+δ²) < 2²⁰.

Use the squared-correlation version of the recurrence, replacing R by R², to obtain a₂ for the average product of the eight squares. Squaring the bound for c(t) and using (x+y)²≤1.1x²+11y² gives

    Σ c(t)² ≤ q³(1.1η⁴ a₂ + 11(2ηδ a₁⁸+δ²)²) < 2¹⁰.

## Distinct frequency pairs

At fixed W and nonzero difference vector z in W, summing over the qᵈ ordered pairs of that difference costs in expectation at most

    q^(d−2n) ∏ᵢ c(zᵢ).

Sum this bound over all W at dimension d. Any fixed nonzero first half occurs in at most 2ⁿ q^(r+1) differences in this sum, with r=n−d. Indeed, reverse the coordinates and write the two polynomials as ag,bg for their primitive pair a,b of maximum degree r, normalizing a to be monic. Then a is a monic divisor of the first half, with at most 2ⁿ possibilities by unique factorization and the degree bound. This fixes g. There are at most q^(r+1) possibilities for b. The vector already specifies W, so no further multiplicity is needed. The other half has the same bound.

Cauchy on the two halves now gives an upper bound for the summed expectation at this dimension of

    q^(d−2n) 2ⁿ q^(r+1) (Σₜ c(t)²)^n  ≤  2^(11n) q^(1−n)  <  2⁻²¹⁴⁷⁰.

At d=0 there are no distinct pairs. Together with the diagonal bound this gives mean squared absolute coefficient below 2⁻⁴⁷⁶⁶ for each nontrivial character. Parseval and Cauchy, including the factor 1/2 in total variation, give below 2⁻³³⁶. Adding the free-half case proves the claim. Nothing in this estimate averages a band as uniform after imposing a dependent test. Only the positive bounds were integrated on its original marginal.

## Two through five bands

The same estimates apply with B a list of b bands, for one image on each. Use the endpoint pair test above through this B. Require d≥300,420,550,690 for b=2,3,4,5 respectively, without any further condition on the free-axis branch. The price is below **2⁻³⁹⁹** for each of these options. The effective digit coefficients for a nonzero character still have the stated distribution since different bands are independent before restrictions and the active signs give independent uniforms on their sum.

For the new diagonal estimate sum over all W. The equal pairs on any W cost at most q^(d−2n) c(0)^(2n). Multiplication by 2q^(2(n−d)+1) gives at most 2²⁰⁶ q^(1−d) per dimension. The script checks at least 800 bits of surplus over 4096b after summing the dimensions above the stated threshold. This time sum the diagonal and distinct pairs directly. The free-axis hash with 128b output words also fits the claimed price.
