# The fixed singleton on a special line

This is the auxiliary bound in [rawsix](rawsix.md). It uses one bank on one aligned low face of 64 vertices. On the independent logical digit grid every vertex supplies two independent K letters F,G with all eight coefficients uniform on [−8,7]. Let T denote the bank variable with T⁸=−1. Use the order A and basis of [star](star.md) and write P=F+T⁴G in the physical bank. The involution sends T to T⁻¹ and fixes K. Write Re for the average with the involute.

For each physical index ℓ, consider the K-linear projection Re(T^(−ℓ)P). Its constant coefficient is the ℓth physical word. Its kernel is the special line T^(ℓ+4)K. If this projection equals a fixed K value modulo some irreducible high-only divisor D at the prepoint polynomial level, the singleton on that divisor is constant. Outside a grid event of probability below 2⁻¹⁹ per bank, for **any** such divisor and any index the singleton has n-plane energy at most

    zₙ = 192,196,196,196,214,239    for n=3,…,8.

The required event is determined by the original face alone. In particular this is simultaneous over possible partner faces, even if their values depend arbitrarily on the tested face. Other than their Boolean letters being short there is no distributional assumption on those faces.

## The scalar projection

Write x=T+T⁻¹, u=x²−2. Normalize the projection by a nonzero K scalar to a letter Y, with the singleton equal to one signed basis coefficient of Y. In these formulas b is fixed, and Y=F+bG except that for ℓ=4 exchange F,G first.

    ℓ      b                  singleton index
    0,4    0                         0
    2,6    ±1                        2
    1,7    ±(u−1)                    1
    3,5    ±(u+1)                    3

Indeed at index 1 the projection is x(F+(u−1)G)/2 and at index 3 it is (x³−3x)(F+(u+1)G)/2. At index 2 it is u(F+G)/2. Reflecting changes signs. Multiplication by the indicated basis element over two extracts the named coefficient at the constant position. Changing b to its negative only reverses coefficients of G in the linear forms below. All support widths, interval masses on the uniform digit grid and bounds on signed differences are unchanged.

If D has a Boolean zero then the physical singleton there is an original integer of magnitude at most 16, sufficient by direct balanced expansion. Otherwise suppose Y−c is divisible by D. On the low face take the 64 values Yᵢ. If they are constant the exceptional event below already applies. In the other case D is multiaffine and its quotient omits all variables used by D, by addition of individual degrees. Change some of these high bits to change the nonzero value of D, possible by multilinear interpolation. This gives 64 partners Zᵢ with

    Zᵢ = λ Yᵢ + (1−λ)c,       λ∈K,  λ≠0,1.

Each Zᵢ belongs to the same normalized short alphabet as Yᵢ. It is enough to control all compatible transformations of this form.

## Integral slopes

The four integer coordinates of Y have interval widths wⱼ bounded by 60. In fact these widths are fifteen times the absolute row sums of the concatenated matrices [I,M_b] of the order, as in rawspecial.py. Except on the first two events below the differences Yᵢ−Y₀ generate all of A additively.

* Among the first sixteen samples a failure of rational span four costs at most binom(15,3)16⁻¹². Condition on Y₀ and three other samples spanning all differences. A remaining point in a fixed proper affine subspace costs at most 1/16 by fixing G and all but one coordinate of F. If the span has dimension below three pad the spanning indices arbitrarily.
* A nonzero four-column integer determinant here has magnitude ≤120⁴<2²⁸ by column lengths. There are at most 28 possible prime divisors after fixing the first sixteen samples. Modulo two the remaining 48 differences are uniform and independent, costing at most 15·2⁻⁴⁸ for failure of span. For each other prime, repeat the three-index argument on those 48 samples. The cost is at most binom(48,3)(6/16)⁴⁵ since a prescribed residue modulo an odd prime is hit by at most six of the sixteen integers. This suffices because the index of a proper full-rank sublattice has a prime divisor, detected by rank reduction.

Each conjugate of a difference has size at most 420, by the basis and widths. Thus all cross products expressing the common ratio lift to A by the norm argument of star since 2·420²<q. Divide one nonzero lifted difference to get the slope in the fraction field. This slope takes the generators of A into A by the difference identities, hence itself belongs to A. Its reduction is the original λ.

Write λ=(a,b₁,c₁,d) in the chosen basis. If any coefficient in [M_λ,M_(λb)] has magnitude at least 16, then a prescribed translate falls inside the output interval in the corresponding row with probability at most 4/16. This is an integer test because the differences lifted. At the first sixteen samples choose the first nonzero difference deterministically. Its possible transformed differences number at most 121⁴, and the initial transformed point has at most 61⁴ values. Thus the remaining 48 samples cost at most 121⁴·61⁴·(4/16)⁴⁸ after this union.

Otherwise the first row of M_λ bounds |a|≤15 and |b₁|,|c₁|,|d|≤7. Test all coordinate rows and, for b=±(u±1), also the coordinates after multiplication by b⁻¹. Here the coefficients of b⁻¹ for u+1 and u−1 correspond to u−1 and u+1 respectively. If a coefficient has magnitude r and 7r>w for its target width w, the probability of landing in any such interval is ≤7/16. The event that all 64 images fit in some interval of width w costs ≤64·(7/16)⁶³ by choosing the sample where the minimum occurs. For each slope choose the failed width test deterministically. Sum over 31·15³ slopes.

## Finite calculation

Every remaining slope has |a|≤8 and |b₁|,|c₁|,|d|≤4 by the first row and w≤60. The loop in charge covers that entire box except zero and one. For each slope use all the width tests just described. By integer convolution compute the largest mass of a translated interval of the prescribed width for each row of the transformed inputs. Only absolute coefficient values matter since the source coordinates are uniform consecutive intervals. Let p be the least such maximum. The same minimum-sample argument gives a bad-event cost at most 64p⁶³.

For some slopes, selected by the code to keep the loop small, use a deterministic bound instead. Write 1/(1−λ)=y/m in A divided by a signed integer, canceling the common gcd by the quartic norm formula. Then c=Y₀+(y/m)(Z₀−Y₀). The physical singleton is congruent up to sign to an integer over m whose numerator has magnitude at most

    16|m| + Σⱼ |(M_y)_{ℓ′,j}| wⱼ,

where ℓ′ is the normalized index in the table. The checker reduces every such rational value modulo q using the exact upper endpoint 7(2³²−1)/15 of Stock.representative, takes the balanced radix-16 squares and checks the n largest sums. The slope norm condition is merely a choice of which finite test to run. All remaining slopes use the interval price.

The sum of the costs over these alternatives and all eight physical indices is below 2⁻¹⁹ by review() in rawspecial.py. In rawsix the test is used only upon a singular high factor, and only the simultaneous failure on two distinct banks matters.
