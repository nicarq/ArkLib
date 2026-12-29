# Removing the separate cap tail at L3

In the [fresh experiment](outputlaw.md) for any fixed request and query, the joint probability of three successful draws and a violation of any subset bound of [rawface](rawface.py) on any of the 13 rows is below **2⁻¹⁴²**. This includes critical points. Consequently the separate hypothesis on C in outputlaw can be deleted. There is no native surjectivity, structural or rank condition. This is a written proof with [an arithmetic checker](critical.py). The remaining ordinary tail is open.

The argument uses the actual column numbering, field and balanced expansion of [StockSource](../StockSource.lean). Write q=2³²−99, K for the field of degree four, Q=q⁴ and η=2³²/q. Work on the 104 blocks in outputlaw. Each block is four logical K coordinates obtained by multilinear interpolation over ten independent K arguments, six low bits and four high bits. A bank here means two logical K coordinates expanded into eight physical words at strides of 16. Each block has two banks, at residue g and at g+8. Before interpolation the two K coordinates of one bank at a Boolean vertex are eight separate radix-16 digits in the basis of Stock.basis. This follows from Stock.pack and [the embedding](../../images/partial.md). After interpolation the same linear expansion into physical words is taken **before** decomposing the opening.

Let Bₙ be the size-n bound of outputlaw. If a row violates one of them, then for some block the sum of its 16 unweighted digit squares across that subset exceeds Bₙ/14. In turn at least one bank of that block has sum above Bₙ/28. Use the block test at full rank and the bank tests only on the remaining locus. No independence between blocks, banks or rows is used.

## Full rank in the six low variables

Take all fifteen four-column determinants of the Jacobian restricted to the six low variables. On the set where at least one is nonzero at the drawn point, use [star](star.md) separately on each choice. Its proof counts nonsingular roots by interpolation, with all remaining axes fixed. Summing the fifteen estimates gives at most

    15·104·255·24η¹⁶·2⁻¹⁶⁷.

As in outputlaw, charge <2⁻³¹⁹ for the earlier failure of a nonzero minor polynomial on any nonzero row. The eight disjoint stars there use only low axes. Zero rows have zero opening. Below take a nonzero minor polynomial H in each required block. Its total degree is at most 36. All the remaining points of that block are in H=0. In particular any further exceptional **prefix** only needs its probability multiplied by 104·36/Q. We use that discount twice.

## Two tests on the earlier digits

Use the [128-word comparison](marginal.md) on each of the 16 aligned faces of a block separately. Each face belongs to a single raw product of index below 109. A structural zero source needs no tests. On any other source, the 1,024 digits in the face have a comparison to the independent grid at factor η¹²⁸, up to the earlier common exception already charged. The tests are on the raw data alone, before any L1 or L2 admission decisions. For the active face used below, choose any nonzero source face in the block with a witness to the earlier star test. Take all the unions before making this choice.

### A polynomial in one low argument

Fix one low variable t. In the five-dimensional Boolean cube on the other low bits, take disjoint stars of a center and five neighbors at centers 0,7,25,30. Each star uses both endpoints of t. At a fixed center the derivative in t is the difference v of the two center values in K⁴. The other derivatives, up to fixed signs, are the linear pencils

    Pᵢ(s,t)=s Bᵢ + t Cᵢ,   1≤i≤5,

with Bᵢ,Cᵢ the differences of the corresponding neighbor and center at each endpoint. The affine argument is represented by (1−t,t). Except for probability at most 10δ per star, δ=16⁻⁴, the columns v,P₁,…,P₅ have rank four at **every** projective parameter over the algebraic closure.

Indeed, when a fresh vertex vector is tested against any proper affine subspace over the closure, one entire K entry is forced by the other three. The chance is at most δ on this grid. The same holds for a fresh pencil value at a prescribed projective parameter by fixing the endpoint other than one with nonzero coefficient. The probability v=0 is at most δ. Expose the center values, then require v,B₁,C₁ independent, costing at most 2δ. This gives rank two for v,P₁ everywhere. Add B₂ at (1,0) to reach rank three, costing δ. Choose a nonzero three-row minor of v,P₁,P₂ there. Its binary quadratic has at most two projective roots. After revealing P₂, require P₃ to give rank at least three at those roots and rank four at (1,0), costing at most 3δ. Finally the determinant of v,P₁,P₂,P₃ is a nonzero cubic. Require P₄ to give rank four at its at most three roots, costing at most 3δ. Failure of all four stars costs at most (10δ)⁴.

At a successful center v≠0, so at every parameter some four-column determinant containing v is nonzero. Thus no common irreducible factor of the low Jacobian minors can involve this t. Indeed the minors containing the t column have degree at most three in t. If a common factor has positive t degree, homogenizing these minors to degree three leaves a common homogeneous factor of positive degree. After specialization at a successful center this gives a common projective root, or every minor vanishes identically. Both are impossible. Repeat for all six low variables.

### A scalar relating two faces

On the same face write F,G for the two K coordinates of one bank. The star test ensures that at least one of them varies over that face. Suppose there is a scalar λ∈K* and constants a,b∈K such that at every vertex of the face both λF+a and λG+b have all four coordinates in [−8,7]. Except for a grid probability at most 31⁸·16²·2⁻¹²⁶, necessarily λ=1 or λ=−1.

To see this, a nonzero difference between vertices and the corresponding transformed difference determine λ. Both differences have coordinates in [−15,15], leaving at most 31⁸ candidates. If λ is different from 1 and −1, its multiplication matrix in Stock.basis has an entry outside {0,1,−1}. Indeed its first column gives the four coefficients of λ, and the constant-coordinate entries of columns one to three give twice each nonconstant coefficient. For such a matrix entry u, any affine translate of u·[−8,7] meets [−8,7] in at most eight points modulo q. Otherwise two successive arguments fall in the interval, so u has an integer representative with 2≤|u|≤15. All differences are then of magnitude at most 225 before reduction. Images in the interval must come from a span of at most seven steps.

Fix the first vertex. In the given output coordinate of each transformation the translate is determined by one of sixteen choices. Each remaining vertex must pass both interval tests, at probability ≤1/4 by independence of the two K inputs on the grid. Count 63 further vertices. The test is uniform over all possible partners, including partners determined by the face itself.

Thus the additional prefix probability to multiply by 104·36/Q is at most

    104·16·η¹²⁸ (6(10δ)⁴ + 2·31⁸·16²·2⁻¹²⁶).

## Uniform K lines in one bank

View the eight physical words of the bank as coefficients in R=𝔽_q[T]/(T⁸+1), T=X¹⁶, with the field K fixed by the involution T↦T⁻¹. A nonzero K direction gives a four-dimensional prime-field subspace W=bK of R. This works for zero divisors b as well. The ordinary coefficient orthogonal complement W⊥ is also a K line, since the transpose of multiplication is multiplication by the involute. Call a line special if it contains a coordinate vector, so W=TʲK. Its orthogonal complement is Tʲ⁺⁴K, as one sees on the basis.

For a nonspecial W the eight coordinate functionals on W split into two bases. To verify this, neither W nor W⊥ contains two independent vectors supported on any fixed three indices. Otherwise take such vectors u,v. All three two-by-two minors on those indices are nonzero, since a vanishing one gives a nonzero combination supported on just one index. But

    u·v* − v·u* = 0

because the two vectors are on one K line. Expansion expresses this as a sum of the three minors up to signs times Tᵈ−T⁻ᵈ for the cyclic distances d. These four vectors for d=1,2,3,4 are independent. One distance among three distinct indices occurs exactly once since there is no equilateral triple on the eight-cycle. This contradicts the nonzero minor.

For coordinate sets of sizes 1,3,5,7 this gives ranks at least 1,2,3,4 respectively. Use W⊥ on the first two sizes and the kernel on the complement in W on the last two. By monotonicity, each subset has size at most twice its rank, proving the split by the two-copy [matroid union formula](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Matroid/FinsetUnion.lean#L271).

For a special line, shifting by Tʲ permutes coordinates with signs. Thus on any affine translate three pairs each depend on one input coordinate up to sign and translation, one more coordinate is free and one is fixed. For a subset of n planes the fixed word contributes at most 64n. Bound the sum over each pair by twice one member via the following two tests. Choose one member of each pair for the first test, the remaining members for the second. In both tests include the singleton at weight one. The full contribution excluding the fixed word is their average when each chosen member has weight two. In either test the four chosen words are independent and uniform under uniform sampling on the affine line.

Write L and G for the following grid bounds, including η⁴. Use weights (2,2,2,1) and (2,2,2,2) respectively. For each n charge binom(8,n) times the probability that n planes of these four independently uniform 32-bit words give a weighted sum of squares greater than Bₙ/28 minus 64n in the first case, or Bₙ/28 in the second. Sum over n=1,…,8. The two tests of a special line therefore cost at most 2L. For a nonspecial line use each basis with weight two, costing at most 2G. These bounds are for **all subsets together**, for arbitrary affine translates.

## A bank given by a rational function

Suppose a bank at a uniform parameter t∈K has the form N(t)/A(t) in R, with numerator degree ≤2 and a nonzero scalar denominator of degree ≤1. Count only the domain A≠0 and assume a nonconstant rational function. Its probability of violating a bank bound is at most

    W₀ = max(4L, 4G, 32G + 16/q).

If the image lies on a K affine line, the parameter on that line takes each value at most twice. The preceding argument applies. Otherwise, by translating t and dividing, the map has one of the forms

    a + b t + c t²,      a + b t + c/t

with b,c independent over K. At some nonzero t the derivative spans a nonspecial K line. Indeed the directions of b+2ct or b−c/t² hit each of the eight special lines at most twice. Split the eight coordinates into two bases on this derivative, keeping that split fixed as the parameter varies. For each set of four coordinates the prime-field derivative determinant is nonzero at the chosen t. It is a polynomial of degree at most four in the four scalar coordinates of t in the first case and of degree at most eight in those of 1/t in the second. This is ordinary differentiation of the prime-field algebra operations. The two singular sets thus cost at most 16/q together, with the reciprocal counted only at nonzero t.

For either projection each nonsingular fiber has size at most 16. For the polynomial form there are four quadratic equations in the four prime-field variables. For the reciprocal introduce v=1/t. The four specified readings impose four independent affine constraints on (t,v), by independence of b,c. In the four remaining coordinates the equation tv=1 gives four quadratics. A tangent vector killing those equations would have dv=−dt/t² and hence lie in the kernel of the projected derivative, which is zero. Thus these roots too are nonsingular. For completeness the interpolation proof of star works on these quadratics. With interpolation polynomials of degree at most m for l nonsingular roots, the products with monomials of total order ≤s in the four equations are linearly independent by their lowest order terms at those roots. Hence l·binom(s+4,4)≤binom(m+2s+4,4). Let s grow to get l≤16. Applying this to the two bases gives the term 32G.

## Charging the remaining zero sets

Factor H over K. For each irreducible factor D of degree d that does not divide some other low minor, all points still under consideration on D=0 are common zeros with that minor. The [coprime polynomial count](divisor.md) costs at most 36d/Q². The sum of d over factors is at most 36.

Any remaining D depends only on the four high variables by the first face test. Treat the two banks separately. In each case the contribution is at most

    d (W₀ + 128/Q) / Q.

**A low derivative survives.** Suppose D does not divide one component of the derivative of the bank in a low variable. The zero set of that derivative on D costs at most 9d/Q². Fix the other variables. On D=0 outside the loss, that low variable ranges freely on a nonconstant affine K line, since the derivative is independent of the variable. This gives at most d W₀/Q more.

**All low derivatives vanish modulo D.** At least one such derivative is a nonzero polynomial, by the original four-axis minor. Hence D is multilinear, since it divides that derivative. In a high variable z it uses, write D=A z+B with A nonzero. On D=0 the case A=0 costs at most 3d/Q² by the coprime count (zero for constant A). Else substitute z=−B/A. The bank becomes a rational pair N/A in the other nine variables with total numerator degree at most 12 and degree at most two in each variable. The denominator has total degree at most three and individual degrees at most one. Each assignment with A≠0 receives mass 1/Q times the uniform mass on those nine variables.

If this pair is nonconstant, choose a variable t with nonzero formal derivative in one component. Such a choice exists since the individual degrees are below the characteristic. A nonzero coefficient in t of the derivative numerator is a polynomial of degree at most 15 in the other variables. Drop its zero set at cost at most 15/Q². After fixing those eight variables, when the denominator is not identically zero, use the rational-function bound in t. This costs at most W₀/Q more.

Finally suppose the rational pair is constant (c,e)∈K². Then D divides F−c and G−e by substitution and coprimality of A,B. If D has any Boolean zero, both constants are the corresponding original letters in each basis position. Otherwise change bits used by D starting from the successful face until the nonzero value of D changes. This is possible by multilinear interpolation on those bits. The two quotient polynomials contain no variable occurring in D, by addition of individual degrees. Thus at every one of the 64 low vertices the pair on the new face is

    (λ F + (1−λ)c, λ G + (1−λ)e),

where λ is the ratio of the two values of D. By the second face test λ=−1. Hence c,e are field halves of sums of two original letters per basis position. After expansion each physical word in either constant case is a field half of an integer in [−32,32]. The checker gives total digit energy at most 144 per such word on all eight planes. For n≥3 this suffices since 28·8·144≤B₃. For one and two planes the bounds are deterministic. No probability is lost here.

## Total and remaining hypothesis

In addition to the two prior costs and the full-rank term, charge 104·36²/Q² for the coprime tests involving another minor and 104·2·36(W₀+128/Q)/Q for the bank tests. [critical.py](critical.py) gives a total below 2⁻¹⁴² using rational arithmetic.

Consequently the passing ordinary score A of outputlaw, or A′ in [sorttile](sorttile.md), suffices for the indicated X₃ test except on fresh mass below 2⁻¹⁴² or 2⁻¹⁴²+2⁻¹⁵⁰ respectively. Both fit together by taking a union of successes and paying the opening failure just once. The remaining earlier estimate can use 0.967·2⁻¹³⁶ for either test's failure or their joint failure, since 0.967+2⁻⁶+2⁻¹⁴ < 0.98425. This implication uses `third_of_fresh_output` in [OutputLaw](../OutputLaw.lean).
