# Joint digit law with a partial view of the setup

Use the two local hypotheses in `result.md`. Choose a target big sign K. The comparison keeps unchanged the following side information E on the same tape.

* The entire other sign of U, and both signs at every big address ≥256.
* At most h additional fixed K-linear forms on the remaining K entries and at most d further fixed F_q-linear scalar observations. These maps are fixed before reading U. Set h=0 or 1.
* Any function of this information and independent coins may be used in the test.

Let s=1 for arbitrary signed copies and s=0 for exact copies alone. Let N=128k for k live windows. Write t=3−h and ρ=2^32/q. Compare (E, selected digits) to the same E with the selected live digits obtained from fresh independent uniform **field words**. Keep structural zeros fixed. Then their joint total variation is at most
$$
 \boxed{\tfrac12 (16\cdot68)^N 64^d \rho^{512t}\,2^{-(5632-2048s)t}}.
$$
This also bounds the mean conditional TV given E. It is not a pointwise bound for every observation. Numerical upper bounds, in negative powers of two, follow. The full opposite sign and full tail are always retained.

| orientations | k | h | d | error at most |
|---|---:|---:|---:|---:|
| signed | 8 | 0 | 0 | 2^−423 |
| signed | 8 | 0 | 40 | 2^−183 |
| signed | 8 | 0 | 64 | 2^−39 |
| signed | 5 | 1 | 0 | 2^−713 |
| signed | 5 | 1 | 80 | 2^−233 |
| signed | 5 | 0 | 640 | 2^−457 |
| exact | 8 | 1 | 0 | 2^−935 |
| exact | 8 | 1 | 128 | 2^−167 |
| exact | 5 | 1 | 768 | 2^−201 |

## Average conditional field characters

For any nontrivial character of the N field words, again use only its nonzero rows. Conditional on E, further expose these rows' local T0 labels. By the triangle inequality the mean **absolute** conditional bias is bounded by the unconditional probability of the necessary pullback condition. Restricting to changes of the chosen sign on addresses 0 through 255 now costs at most m+h big dimensions, the projection of the m local label constraints plus the h fixed linear forms. The other sign and the entire tail cost nothing on these changes. There is also a fixed F_q subspace of dimension at most d. Arbitrary F-linear functionals can be represented by a nondegenerate field pairing, as in `carry/argument.md`. No event involving the exposed values is fixed during the probability count.

The rank bound m+3 in `result.md` supplies t projected pivot slots modulo the big subspace by `PooledCost.WindowPivots.extract`. For any fixed record of the earlier counting proof, their possible values now lie in an affine F_q subspace of dimension at most d, by injectivity of the pivot map modulo the big space. Each scalar coordinate of each projected slot is a pair of ordinary balanced digits combined as a ± i b, so it has at most 64 possible values. The checked `PooledCost.SliceGrid.section_bound` gives at most 64^d possibilities after identifying these t K elements with their ordinary F_q coordinates. The count with 8t omitted digit planes in at most 2t native groups therefore gives mean absolute bias at most
$$
 64^d\big(8^{22t-8t} 2^{8ts}/q^{2t}\big)^{256}
 =64^d\rho^{512t} 2^{-(5632-2048s)t}.
$$
This is averaged over the actual side information, with local labels varying by frequency. No conditional independence among those labels is asserted.

## The Fourier cost of one prescribed digit

For a function on F_q write its Fourier one-norm as the sum of absolute coefficients in the normalized character expansion. For a particular balanced digit plane, the **sum** of these one-norms over the sixteen value indicators is below 16·68. Here are details of the numerical proof.

Use the translated canonical field interval [99,2^32) of `result.md`. At plane p put B=16^p, L=16B, C=16^(7−p). On the entire interval [0,2^32), a prescribed ordinary digit gives the positions z=Lr+Bu+v for 0≤r<C, 0≤v<B and prescribed u. For D_n(x)=∑_(0≤j<n) exp(2πijx) its contribution to the one-norm is bounded by
$$
 q^{-1}\sum_{k=0}^{q-1}|D_B(k/q)D_C(Lk/q)|.
$$
The first 99 integers are subtracted separately. They occupy at most sixteen, seven, or one value(s) on planes zero, one or higher, respectively. In each value they form an arithmetic progression of length n≤99, with nonzero step modulo q. Its Fourier one-norm is at most (1+n/q)(4+(2/3)H_{⌊n/6⌋}) < 7. Indeed partition distance into bins of width 1/n as for the normalized exponential sums in `result.md`, allowing at most ⌈q/n⌉ grid points per bin per side. Count the far part by the bound two for the unnormalized sum.

For the displayed full-grid sum, partition k/q by the L half-open cells of width 1/L. For the first factor a bound on the average of the cell suprema is
$$
 A_B= 3/4 + (2/3)\log(\lfloor L/6\rfloor/5)+1/3+4/L+3/4
$$
for B>1, and use 1 when B=1. To see this, write x for distance to the nearest integer. Use min(B,1/(3x)) for x≤1/6, then 2 up to 1/4 and 3/2 on the remainder. The first six cells at each end cost at most 12B/L. The rest of the near part costs at most (2/3)∑_{j=6}^{⌊L/6⌋}1/j bounded by the integral from 5. The middle and far parts use at most L/6+2 and L/2 cells, since L is divisible by four. Adding bounds across split cells is harmless.

Within a cell the fractional parts of Lk/q form a **linear** mesh with spacing L/q>1/C and at most C samples. Bound the sum of the magnitudes of the second factor divided by C by
$$
 B_C = a_L+(2/3)(1+\log\lfloor C/6\rfloor)+1/3+11/(2C)+3/4
$$
for C>1, and use 1 when C=1. Use a_L=2 for L<4096, otherwise 1+1/(2−297/L). The first bins at distance below 1/C have at most two samples. If both exist, their distances in units of 1/C sum to at least 1−99/L by the span bound (C−1)L/q. Thus for L≥4096 the sum of the two normalized caps min(1,1/(3xC)) is at most 1+1/(2−297/L), by convexity away from the cap and maximizing at the cap boundary. The rest up to distance 1/6 costs at most (2/3)H_{⌊C/6⌋}, by the mesh spacing. The middle and far ranges have at most C/6+2 and C/2+1 samples. This proves the claimed expression.

The full-grid sum is therefore at most (LC/q) A_B B_C. Here LC/q=ρ, which is slightly greater than one. Including that factor and the average missing-integer cost gives a bound strictly below 68 in every plane, checked by `python3 -B conditional.py`. The code uses rational upper bounds on logarithms certified by positive partial sums for the exponential and exact integer comparisons in the TV estimates.

## Returning to the joint test

For any specified digit string, its indicator is a product of these one-coordinate functions on the field words. Expand it in field characters. The constant coefficient cancels, and the mean absolute discrepancy conditional on E costs at most the character bound times the product of the coordinate one-norms. Sum over strings and divide by two. The product of the sums is at most (16·68)^N. This proves the boxed bound. The original grid enlargement, stops and first-passing transfer now work as in `result.md` for bounded nonnegative tests including E, with E integrated under its original raw marginal.

The same view with h=d=0 can accompany the general strip calculation in `result.md`. In that application choose the same target sign for all subsets. Compute D as the rank of the local label matrix restricted to J, since the tail cannot serve as a compensator. The label rank used for the probabilistic sweep is still computed before conditioning on E, on the original raw marginal. In the finite interaction lemma include E alongside the subset's local label values in y and in the test. A free window on the chosen sign remains free at fixed E by the new definition of D. The same resulting bound 2^−125 holds in joint TV. In particular the rank-15 example permits the enlarged view.
