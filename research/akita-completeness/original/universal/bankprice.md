# All sixteen banks of an L2 response opening

Use the [stock challenge](../Challenge.lean), fixed input and query, and the [fresh experiment](outputlaw.md). This is a written estimate, with [mask counts](lanedensity.py), [rank counts](bankrank.py) and [endpoint prices](bankprice.py).

**Which hypothesis does this remove?** In the ordinary L3 score a response opening can use the following table in place of the deterministic cap on all eight planes, without the native lift or a comparison on the full L1 response. The estimate works with an actual test before the L2 opening. A local activity condition below pays for its rank part, including for repeated nonzero readings. The constant factors are discussed separately. Neither the activity condition nor the test is imposed on the input to the unrestricted theorem.

| Size n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Cₙ | 14,336 | 28,672 | 43,008 | 56,294 | 67,396 | 77,658 | 87,353 | 96,642 |

Use this on X₂ rows 0 through 11. At any fixed prefix before the point, a zero row has zero opening. For any other row use the table when the following two tests pass and the old bound n·14336 otherwise. These are analysis choices only. No probabilities are conditioned on passing the tests.

Write K, Q=q⁴ and η as in [critical](critical.md), with banks indexed by t<16. Each bank has two K-valued multiaffine polynomials F,G in the ten fresh K arguments, supplying eight physical words. Its physical weight is wₜ=1 for 4 dividing t and 2 otherwise. The weights sum to 28. Take ranks over the fraction field in the ten arguments.

1. Each bank has Jacobian rank two. Every eight banks together have rank at least three and every eleven together rank at least four.
2. Whenever F−a and G−b for a,b∈K have a common nonconstant irreducible factor, the eight physical words of (a,b) satisfy every n-plane unweighted subset bound Cₙ/28. One need check only factors of the finitely many determinants used below. A factor with a Boolean zero is harmless by the short letters test in critical.

The joint fresh mass of any violation of the table on rows using it is below 2⁻¹⁴⁵. For a row meeting either of the [two support criteria](bank24.md), both tests can be dropped at that same joint budget. The [common-factor check](bankconstant.md) is used by both extensions. The cap remains valid on every other row. A [different test](open8.md) can improve the table using the observed prefix.

## Paying for the ranks

Choose one column c<256 per desired row r<12 such that [48c,48c+16) lies entirely in that row, with row r occupying [1024r,1024(r+1)). Count the slots u≡c mod 256 in [16768,28032) with 8(u−16768) mod 11 ≤ 2. Require the native block of each such slot, index ⌊(u−16768)/11⌋, to be nonzero. These are the twelve slots in [anyproj](anyproj.md), for which all eight chunks are lower digit planes from one packet. This eligibility is automatic on all rows if every native block is nonzero. There is no rank requirement on those blocks.

Fix any successful root proposal before averaging the uniform setup. Each of the twelve slots, **separately**, has its 2048 letters compared to independent uniform residues modulo eight at factor η²⁰⁴⁸. This follows by [marginal](marginal.md) on a single T₀ reading and extension to the centered 32-bit grid. The lower ten balanced radix-eight letters use just 30 bits. The eight chunks select distinct letters, including when they use different planes of the same word. No other setup observation is held.

### Linear tests on a low response face

The first sixteen cells starting at 48c are the low plane of the L1 response on 2048 sites, aligned with the four low Boolean axes. Use [Stock.foldParts](../StockFold.lean) and [Stock.pack](../StockSource.lean).
All tests below are homogeneous linear equations on the logical low letters modulo eight. Extend the residues to all prospective masks by the integer L1 response mod eight and discard the passage indicator. For any such fixed test L, the fresh mass of passage and L=0 is at most 1.0001 times the probability of L=0 on the following single grid.

Take 2048 independent uniform residues modulo eight. Convolve each stride-16 class by the **same** sum B of twelve independent prospective L1 masks, in the negacyclic algebra of length 128 modulo eight. Indeed expand the equation indicator in characters, with equal positive weights on the dual group. For each character average the masks first. On each of the twelve chosen rows the characteristic at fixed setup is real by sign symmetry. Drop all other rows in absolute value and bound the product of absolute characteristics by the average of their twelfth powers. Each power is nonnegative. Use that row's grid and then realize the power with twelve independent copies of the mask. Character inversion proves the assertion, since η²⁰⁴⁸<1.0001. The actual L1 support is truncated at 2⁹⁸ and is not replaced by a uniform support on all 31-sets.

Write π=1+R for the mask variable R shifted by one. Then π¹²⁸ is twice a unit. In the binomial expansion modulo R¹²⁸+1 divide the intermediate coefficients by two and evaluate at R=1 modulo two to see this. Since π³⁸⁴=0 and reduction by π gives the binary field, every nonzero element has a valuation v<384 and generates (πᵛ). This ideal has index 2ᵛ by the successive quotients and cardinality of the ring. Set v(0)=384.

For d=1,2,3, the maximum atom of B modulo 2ᵈ is at most 2^(a_d−128d), with a=(4,17,119). Therefore

    Pr[v≥z] ≤ min(1,2^(a_d−z))   for 128(d−1)<z≤128d.

To check the atoms, use Fourier inversion, bounding the normalized atom by the sum of twelfth powers of the one-mask characteristic. Apply the triangle inequality in ℓ¹² over [colex cylinders](../l3/certificate.py). For a cylinder choosing j positions in n free sites the sum over supports of the sign characteristic is the elementary symmetric polynomial of order j in the n cosines. The fixed outside taps cost modulus at most one and have 2^((128−n)d) frequency choices. Divide the accumulated norm by 2⁹⁸.

At d=1 sum the twelfth powers by the number of minus signs. At d=2 remove the k odd frequencies, each giving cosine zero, with two such choices per site. At d=3 the k odd frequencies give cosine ±1/√2 with two choices per sign. Expand according to how many of the j selected taps lie among them. Use the triangle inequality within this class, factoring the twelfth powers into the preceding d=1 and d=2 counts and powers of 1/√2. [lanedensity.py](lanedensity.py) verifies all moment roots by raising the proposed upward integers back to power twelve.

At z=313 also use Pr[v≥313]<2⁻²⁰⁵. Dominate each mask support by independent Bernoulli(.26) taps at density 1/(2⁹⁸·.26³¹·.74⁹⁷). Under this product law let x,y be the masses of a summed tap at 0 and 4 modulo eight. All 128 taps must be in these two residues, then 57 independent binary equations apply. Pivoting gives (x+y)⁷¹ x⁵⁷ before the twelve densities, since x≥y.

### From a failed rank to equations

Lift short Boolean values to the order A=ℤ[x]/(x⁴−4x²+2) in [star](star.md). Each conjugate of each entry difference is bounded by 105. For sizes up to four all determinants used below have conjugates bounded by (2·105)⁴<q. A zero determinant over K therefore vanishes in A, by the algebraic norm. A kernel over the fraction field of A of dimension at least k admits a basis of k columns with identity on some k positions and remaining entries integral at (x). Indeed among nonzero maximal minors of an integral basis matrix choose one of least x-adic valuation and use Cramer's rule. This valuation counts factors x, since A/(x) is a field of size two and the norm of x is two. The denominators after cancellation are invertible in A/(8). There are at most binom(4,k)·2^(12k(4−k)) possible reduced charts on four positions.

For m=11 or 8 take the 2m rows from those banks on the four neighbor differences at the first vertex of the chosen low face. A failure of the stated polynomial rank implies a right kernel of dimension at least k=1 or 2 respectively. Thus some reduced chart annihilates this matrix modulo eight.

Given B of valuation v=128d+r<384, the uniform image in every stride class contains every multiple of 2^(d+1). Its bit d is uniform on the binary ideal (πʳ) and independent across classes. A projection of that ideal on any interval of length ≤128−r is onto, by the successive shifts of the generator and cyclic symmetry. The stride classes for the two lanes t,t+16 use positions h+8i and h+4+8i with h=⌊t/4⌋, at vertex i. Their four coefficients use four separate classes 4(t mod 4)+j, j=0,…,3. All positions at all banks are distinct.

For r starting at 0,57,89,105,113 until the next breakpoint, write t₀=0,1,2,3,4 respectively. The first 4−t₀ directions in bit d are free, since their positions and the center fit in the interval. Each independent row equation in A/(2) saves four binary bits. Over all bit-d gradients, ignoring the missing directions could lose at most 4t₀ of the 4k constraints per row, regardless of how those directions are determined. Indeed the available subspace has codimension at most 4t₀ per row in the full gradient space, so passing to its image can lose at most that much rank. All higher bits are free independently by the subgroup above. This gives at least

    8m[k(2−d)+max(k−t₀,0)]

bits of cost at this valuation.

For a single bank, failure of two-variable rank implies affine dependence over K. Indeed, if F varies in a variable z, write G=aF+b over the remaining rational function field. Vanishing of the mixed minors gives ∂a=∂b=0 in each other variable, and these ratios of low-degree polynomials are then constant as in [rootlanes](rootlanes.md). Thus there is a primitive relation on the two rows after subtracting the first vertex over all sixteen entries. There are at most 2·8⁴ reduced charts. Put j=max(0,⌊(123−r)/8⌋). When j>0, the first j+1 vertices including the center fit the interval since a single bank occupies offsets h,h+4 at stride eight. At bit d this gives 4j bits, and hence at least

    4[15(2−d)+j]

bits in total.

[bankrank.py](bankrank.py) sums the costs by valuation against the upper bound at the start of each bin. For the larger matrices the last bin includes B=0. It then sums over reduced charts, choices of banks and twelve rows. The entire rank failure on eligible rows costs below 2⁻¹⁵¹.

## Why the ranks suffice

Fix a row passing both tests. Write R(S) for the stacked Jacobian rank on a subset S of banks, truncated at four. It is increasing and submodular, as follows by adding one bank to two nested spans. The vector w/7 has total four. Its mass on S is at most R(S). Indeed seven banks weigh at most fourteen and ten banks at most twenty. Use rank two for nonempty subsets of size through seven, rank at least three up to ten and rank four on larger ones.

Consequently w/7 is a convex combination of at most sixteen lists of increments of R in different orders. For a direct proof, any linear functional is bounded on w/7 by its value on the increments in order of decreasing coefficients, by summation by parts on prefixes. Separation gives the convex hull claim. All lists have sum four, so Carathéodory gives sixteen. Fix a combination before the point. The positive increments uₜ in an order are 2,2 or 2,1,1 since the first rank is two. For a subset of planes let eₜ be the unweighted sum on bank t. The whole-row sum is the corresponding average of 7·Σ uₜeₜ. Thus we only need charge one violation per order, with no independence of the banks or orders.

### On a nonsingular order

Take independent K rows realizing the increments successively, then four input axes giving a nonzero minor H on them. This is a polynomial of degree at most 36, of individual degree at most four. Fix the six other inputs. At any point with H≠0 the same increments are realized on those axes. In particular a bank with increment two supplies all eight physical coordinates freely in the derivative on the kernel of the earlier banks. A bank with increment one supplies one K line in the same derivative.

For the latter use the [line split](critical.md#uniform-k-lines-in-one-bank). At a nonspecial line there are two bases of four scalar coordinates each. At a special line use the two tests with three paired and one free singleton positions and charge 64n for the remaining word. This gives at most binom(8,4)+16=86 labels per such bank, including the index of the special direction and the test side. The choices can depend on the point. On either type of line the four indicated physical coordinates are independent on the kernel of the earlier derivatives. Thus the sixteen selected scalar coordinates have invertible Jacobian on sixteen prime-field input coordinates. The actual polynomials on these inputs have degree at most four, by multilinearity in the four K arguments.

A failure of the order price implies that for some chosen labels the sixteen selected words violate the Cₙ bound after weighting. Indeed take the average of the two tests for each line. Each of at most two special lines brings one single weight and one fixed word. All other selected weights are two. Increasing to two special allowances can only increase the estimate because twice a square is at most one square plus 64. Use fourteen double weights, two single weights and 128n before multiplying by seven, designating the single weights by the labels. These weights and positions are fixed per label.

There are at most 4¹⁶ nonsingular solutions per target by the interpolation argument in critical. For uniform words each subset test costs at most η¹⁶·2⁻²²⁵ by the exact convolution. Thus the regular cost, including all orders, is at most

    12·16·86²·4¹⁶·255·η¹⁶·2⁻²²⁵.

### On H=0

Factor H over K. For an irreducible factor D of degree d consider each bank of this order separately. If an order violates Cₙ then one of these banks violates Cₙ/28 on the same subset. In the following argument ignore D without K-points. In the fraction field modulo D, F and G cannot both be constants in K giving such a violation by the second test.

Suppose first that at least one, say F, is not in K modulo D. Then for some pair of arguments s,t,

    Dₛ Fₜ − Dₜ Fₛ

is nonzero modulo D, where subscripts denote formal derivatives. To see this choose s used in D. Over the rational function field of the other nine variables, adjoining a root of D in s gives a separable extension of degree at most 36. The derivatives in each other variable extend by sₜ=−Dₜ/Dₛ. If the displayed expression always vanishes then all such derivatives kill F, and thus kill the coefficients of its characteristic polynomial in this extension. Indeed they commute with the conjugations by uniqueness of extension, or one can differentiate the minimal polynomial and use minimality. These coefficients have numerator and denominator degrees below q. For instance, F=L s+M in s, so the monic characteristic polynomial is proportional to Lᵃ D((Y−M)/L) with a=degₛ D and degrees in the other variables at most d+10a. The case L=0 simply gives (Y−M)ᵃ. A rational function of degrees below q killed by every derivative lies in K, by univariate coprimality in each variable.

This would make F algebraic over K. Its irreducible polynomial over K vanishes on F in the coordinate ring modulo D itself. Evaluation at a K-point of D then gives a K-root, so F belongs to K, a contradiction.

The [coprime count](divisor.md) now charges at most 46d/Q² on D=0 for vanishing of that expression. Fix the other eight arguments. At the remaining points the tangent kernel of dD in the two K arguments is a K line and the derivative of (F,G) maps it to a nonzero line in the physical bank. Use the same split on that line. There are at most 16 labels with a special direction and 70 otherwise. Four selected prime readings and the four coordinates of D have nonsingular derivative on the eight prime arguments. In those arguments D has degree at most min(8,d), since each of s,t occurs to degree at most four. The readings have degree at most two.

Thus per target the nonsingular root count is at most min(8,d)⁴·2⁴. For unequal positive degree bounds dᵢ the interpolation proof uses monomials in the equations of weighted degree Σdᵢaᵢ ≤ l. Their number has leading term lᵘ/(u!∏dᵢ) for u equations by comparing unit cubes to the weighted simplex. The lowest ordinary order in the vanishing equations still proves linear independence using the invertible derivative at each root. Comparing with the number of monomials in the u variables of degree ≤l plus the fixed interpolation degree gives ∏dᵢ. This also justifies the earlier use for u=16.

Let L,G₀ be the line bounds of critical using Cₙ instead of Bₙ. Counting the four specified words by the grid price leaves a factor q⁴/q⁸=1/Q. Sum over D using Σd≤36 and min(8,d)⁴≤8³d. Charge at most four banks per order, giving a total at most

    12·16·4 [36·46/Q² + 36·8³·2⁴ (16L+70G₀)/Q].

Combined with the rank and regular terms, [bankprice.py](bankprice.py) gives the stated 2⁻¹⁴⁵. This uses just the original single endpoint. No density of the image at a fixed earlier observed value is assumed.
