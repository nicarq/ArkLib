# Concentrating the carried phase terms

The argument uses the same sign comparison and grouping as pooledcost/sixth/paired.md. This note specifies the new calculations, including which conditional expectations are used. All tests below are fixed before setup. In each L2 block write w for the 128 logical inputs, P for packing, and v_a for the signed labeled sum read at shift a. For an additive response character at integer frequencies k on the grid of size 256, the absolute sign and support comparison costs
```
 F = product over a of exp((ρ_a/4)(cos(2π v_a/128)−1)).
```
Use ρ=.245 on the first 121 positions, .190 on the next five and zero on the last two. This is the original truncated colex law bound in middlecost/middle.md. The raw masks are independent across blocks. Their values are shared by every term of a given draw.

## Scalar expansion

For z the integer masked output put θ=2π(z+1/2)/256. Use the centered middle scalar g(z)=d_1(z)^2−21.5 and one of the cosine polynomials in mixed.md, also allowing the second coefficient 5.70 or 4.50 in the further calculations. Expand powers through six of the polynomial C and the remainder g−C in exp(i k θ). Both scalar functions have mean zero and are symmetric under z↦−1−z, including under periodic extension. Their powers have real Fourier coefficients in this convention, and frequency 128 vanishes by the symmetry. Use absolute coefficients for the remainder. At k and 128−k the sign envelope F is identical, so fold the paired absolute masses onto k in 1 through 64. cert/observations.py evaluates the powers of C by exact convolution. For the remainder use the order-512 directed cosine intervals of digits/spectrum.py via book.cos_bound, evaluating its symmetric transform with product intervals. The full carried scalar used in the height correction can use the original 128-point parity expansion in shifts.py.

Every coefficient of C^r at a nonnegative even frequency is nonnegative and each odd-frequency coefficient is nonpositive. This follows from the alternating signs of the coefficients of C. For a monomial with one nonconstant site remove frequencies ±1,±3. With three nonconstant sites in distinct classes modulo 32 remove the terms with magnitude one at all three. Indeed the total absolute frequency is at most three. Each sign factor in the original mask mean is then nonnegative because each packed entry has magnitude at most 16. The real part of the scalar phase shift is positive, and the product of coefficients is nonpositive. The deletions take place before bounding the remaining monomials in absolute value. For the full centered scalar use precisely the deletions of pooledcost/sixth/paired.md. Use no deletions for the remainder.

## Comparing the sources in one monomial

First consider a fixed channel and m nonconstant sites. Retain the n selected T1 block factors and all four L1 low factors, on their own disjoint mask blocks. If an E1 factor is used as in curvature.md, retain it as well. These masks are the actual L2 masks. Drop the rest by the deterministic bound one. The arithmetic-geometric mean comparison
```
 product of n nonnegative terms ≤ mean of their n-th powers
```
lets us use one T1 block to power n and one of the four low blocks to power four. Use this separately in each retained address class. Even when an upper comparison uses only two block factors the actual raw proposal still uses all thirty blocks.

The low factor G now includes power four. At integer event order s the conditional mean of G^s over the L1 masks is at most B^s+ε(U), where B^s bounds its mean on the independent 16-digit reference grid. The raw setup mean of the nonnegative error is at most ρδ with ρ=(2^32/q)^512 and the fixed-test bound of lowtest.md. There are at least 44−D active slots per column. Use δ=2^−63 for D≤31. Individual support tests use the indicated sparse bound. Both ρ and the selection factor are paid from τ. The late factor L raised to power n already depends only on setup and fixed early coins. Apply the E1 point comparison first, conditionally on the data before that point, for which it has a uniform bound. Then apply the L1 comparison, discarding late factors only on the error. On the main term use the T1 marginal. No step freezes all the T0 values during a T1 projection.

## Using the 64 cells within one half

For the principal moment use the channel weights c_i from pooledcost/separate/prices.md and for the second and fourth opening terms the same weights restricted to ordinary columns. Within a 64-position group normalize the weights u_i to sum to one. The largest is at most 1/N for N=35 and N=16 respectively, by the placement check in cert/measure.py. Empty groups do not contribute. When reclassifying block 29 use N=12 for the restricted weights. If a group has no dense E1 cell on all 64 positions it may be split into two groups of 32, with N reduced on each to at most its weight sum divided by its largest weight. The inverse address is j=3w+1 modulo 512 for the middle side, or j=3w+2 for the high correction. Each chosen T1 factor on the group sees one and the same T1 half, with a distinct logical cell at every address.

For one fixed choice of source indices, let L_i and G_i be the powered factors at position i. Put A=sum u_i L_i. Weighted convexity gives
```
 (sum u_i L_i G_i)^s ≤ A^(s−1) sum u_i L_i G_i^s.
```
At A zero the comparison is trivial. After the conditional low estimate the upper mean is at most B^s E A^s + δ, before the common density τ. This also follows with one or two dense E1 factors by conditional Hölder as explained in curvature.md. The comparison uses a nonnegative test on the late grid, and on that grid the L_i are identically distributed and independent. The upper moment of A is bounded by that of the average of N such independent terms. Indeed the polytope of normalized weights in [0,1/N] has vertices uniform on N indices, since two interior entries could be perturbed in opposite directions. The comparison follows by convexity.

Write a_j(r) for the per-site factors of an upper bound product for the r-norm of L_i on the grid. Let d be the number of terms in this factorization. For moment s partition the s draws among N indices by multiplicity shape b. With k parts and multiplicity m_r of part r the probability weight is
```
 p_b=(N)_k s! / [ N^s product_i b_i! product_r m_r! ] .
```
Independence between distinct cells and Hölder over shapes give the per-factor s-norm bounds
```
 α_j = (sum_b p_b product_{r in b} a_j(r)^(rd))^(1/(sd)).
```
For the individual low-grid factors β_j the final factor is bounded by
```
 [(α_j β_j)^(sd) + δ]^(1/(sd)).
```
Use Hölder over the two terms, as in PooledCost.MarginalProducts.correction. Multiply the factors, take the E1 factor when available, and use (τ/p)^(1/s) on an event of original mass p. This constructs an upper bound for a channel-weighted mean at fixed early coins. Keep the early choices fixed until applying the clipped fee estimate as explained in integration.md. The positive terms may minimize over s separately. Group weights in cert/measure.py reflect the actual guaranteed T1 counts and the E1 counts available on a whole group.

## Repeated positions in the shift grouping

The baseline site factors at m nonconstant sites are the distinct and repeated estimates of pooledcost/sixth/paired.md, with n and four powers as in pooledcost/priced/activity.md. The same formulas apply through degree six. In the term pairing a label with another one, the maximum in matched_all includes all potential magnitudes 1 through 64, including multiples of 16 because they may appear in powers of the remainder. Both the folded remainder and C only use absolute coefficients in that upper bound, apart from the indicated deletions. For the sharper calculation restrict frequencies to ±1,±2, and use it at m=2,4,5,6. There is no signed deletion at these m. The following counts also cover repeated scalar positions in a power, by combining the power at each position before expanding in characters.

Let d be the number of occupied residue classes modulo 32. Group the shifts into 32 quartets. Reduce the last five positive weights to 3/5 of .245. They are an average of indicators omitting two of the five positions. Hölder bounds the integral by the maximum over these omissions. The four missing shifts have distinct residues modulo 32. A shift quartet reads one input quartet per occupied residue class. It reads disjoint quartets across classes. A fixed input digit belongs to at most d groups. Independent-coordinate Hölder on the reference grid with exponent d is therefore valid, by successively integrating each independent digit and applying Hölder to the factors containing it. This is PooledCost.BoundedReads.holder, padding the list with constant one factors if needed and enlarging the set of designated readers of each digit to exactly d. All sign envelopes are strictly positive. Restrict finite probability spaces to positive atoms.

In one group expand the retained shift kernels in the nonnegative Fourier law of
```
 exp((.245 d r b /4)(cos(2πx/128)−1))
```
for b=n or four and r the power of the powered block. At an omitted shift the auxiliary frequency is zero. Use a common auxiliary quartet J for all d classes and Hölder across the class contributions with exponent d. For one class let a_0 through a_3 be the four signed labels including zeros. The four physical input frequencies are
```
 t_h = sum over i=0..3 of a_(h+i) J_i,    a_(u+4)=−a_u .
```
The possible offset due to crossing residue zero is a negacyclic rotation. A rotation or overall sign change simply permutes and reflects the independent symmetric J entries, including a possible move of the missing entry. Thus a canonical rotation and sign representative suffices when taking the worst omitted entry. The two physical geometries, in order, have logical input frequencies
```
 (t0, t2, t1+t3, t1−t3),
 (t0+t3, t0−t3, t1+t2, t1−t2)
```
up to signs and permutation, by law/prefix.hpp. Let ψ be the absolute characteristic function of a uniform balanced digit at frequency over 128. Average the product of ψ to power d on these four inputs in J. Denote the resulting upper bounds by E,O for full even and odd geometry and E',O' for the worst single omission in each. Each residue class has 16 groups of each kind. Its factor in the r-norm of the powered block is bounded by
```
 max_{j=0..4} [ E^(16−j) (E')^j O^(12+j) (O')^(4−j) ]^(1/(r d²)).
```
For a class with only one site use the corresponding single-site expression distinct(d,b r,b) in shifts.py.

quartet.cpp uses the Fourier probability and ψ upper grids from shifts.py and middlecost/book.py. It rounds up products in units of 2^−44. A missing auxiliary tail is paid by the sum of the marginal tail bounds on the three or four coordinates. Each product factor is at most one apart from grid overestimation. The accumulated numerator is below 31^4 times 2^90, within the unsigned 128-bit accumulator. cert/phases.py uses exact counts and upward roots for the outer products.

## Coefficients and combination

Use the exponential generating functions of shifts.py on the eight classes of weight one and the 24 classes of weight two. The principal coefficients are multiplied by 2^r r! at degree r. The upper calculation separates classes with at most one nonconstant site from the remaining ones. It subtracts a downward-rounded expression on the same upper factor grid in every deletion. The narrowed comparison in cert/phases.py subtracts a downward-rounded count for all terms restricted to frequency magnitudes at most two from the baseline. It adds back the refined sum on that subset. The subtraction is on the algebraic upper sum itself. It does not subtract an upper estimate on a true integral.

In each refined class, count the signed four-tuples with m' nonzero entries and b' entries of magnitude two. The scalar generating rows are the absolute complex coefficients at each site, using frequency zero, one or two as dictated by that tuple. Combine classes by convolution in the number d of occupied classes, total m of nonconstant sites, total number of magnitude-two labels, and total scalar degree. The E1 bound is attached after this count. For the remainder and for the high-address carry use the baseline estimate. The resulting carried moments, the constant low-grid moments, and the mixed errors from mixed.md are all upper bounds on the same weighted event means.
