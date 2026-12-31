# E. Lower bounds from shared signs

The quadratic minorant e04 certifies **2 of 4** passes on edge and
**12 of 12** on blocked. It only needs moments through degree two from
one group of sites. The price is a pointwise constraint for every sign
assignment of the other group. On regular it certifies just 25 of 157.
Neither a positive correlation assumption nor a covariance preserving
change of signs works across this panel.

Run `python -B e.py` with NumPy and SciPy. Read each pair as the proposed
lower count and exact count in [panel order](design.md). The script tests
each rational bound before rounding up and replacing negatives by zero.
The two refuted proposals must each fail on at least one case. All data
come from the small cube. The input field states which information a
separate proof would need. Computing the whole table of either group
already costs exponentially many assignments.

Sort distinct rows lexicographically. Let F and G indicate that all even
and odd indexed sites respectively pass, starting with index zero.
Write N = 256 and P = ∑ FG. Inner products use sums, with no normalization.
Let u and v be the Walsh transforms of F and G, using +1 for a zero bit.
Thus P = u·v/N. No independence between F and G is required.

## Sign moments and conditional counts

* **e01–02** keep products through degree two. First bound the residual
  dot product below by minus the product of norms. Parseval gives each
  squared norm by subtracting known squares from N times the group count.
  Alternatively pair the two signed tail histograms in opposite sorted
  order. Swapping any concordant pair cannot increase the result.
* **e03** use the 37 constant, linear and quadratic signs as columns of B.
  The matrix Bᵀ diag(F+G−1) B is dominated by Bᵀ diag(FG) B, of rank at
  most P. Each positive elimination pivot certifies another positive
  dimension in the first matrix. Stop when no diagonal pivot is positive.
* **e04** choose a quadratic q ≤ G pointwise to maximize ∑ Fq. The LP
  proposes bounded coefficients. Round to millionths, then subtract the
  maximum excess from the constant. A general LP solver need not return
  the same proposal. Only the repaired integer inequality matters.
* **e05** in a 16 by 16 layout retain the two sets of margins of G. Give
  rows and columns integer prices proposed by the transport LP. If w is
  the sum of the two prices at each cell, ∑ wG − ∑ (w−F)₊ ≤ P since
  G ≤ 1. This works for any prices.
* **e06** greedily choose three parity queries. In each resulting cell use
  the positive part of ∑(F+G−1). Each query maximizes the new lower bound.
* **e07** reveal successive signs. At a split into two sets of size m,
  let a and b be child count differences for F and G. The increase in
  the sum of products of conditional means over all assignments in the
  node is ab/(2m). At each depth ignore positive products. The negative
  cost is at most half the smaller of total positive a and total negative
  b in magnitude, plus the reverse charge, since each magnitude is ≤ m.
* **e08** randomly rotate the eight bits. The mixed overlap is the sum
  over orbits of the two counts multiplied and divided by orbit size.
  One step changes any overlap by at most the smaller group loss under
  one rotation. Charge that loss times mean shortest rotation distance.
* **e09** compare F against reflected G at −s. Each antipodal pair
  contributes the same as before unless both groups split the pair.
  Charge one per doubly split pair. When a group is symmetric, reflected
  overlap already equals the target. That explains the exact matches
  on tied, shifted and blocked. There is no computational saving there.
* **e10** for each bit, P equals the overlap after flipping that bit in G
  plus the sum of products of F and G differences along its edges, each
  undirected edge used once. Bound opposite orientations by the smaller
  of their two counts as in e07. Average over bits. Both arguments give
  169 on sparse but use different cross information.

## Algebra, changes of measure and comparisons

* **e11** multiply the two multilinear Boolean polynomials modulo two by
  taking unions of monomial supports and cancelling repeated terms in
  pairs. If nonzero of degree k, fixing all bits outside a top monomial
  leaves odd weight on the remaining bits, giving at least 2^(8−k)
  passes. **e12** compute u·v/N modulo seven. The least nonnegative
  residue bounds P below. The exact match on edge has little meaning
  since this certificate never reaches seven and needs all frequencies.
* **e13–15** use weights w = 1 + max(0,21−floor(‖As+1‖²/80)), total W.
  The shared passing weight is at least m = max(0,∑ w(F+G−1)). Count how
  many largest weights suffice to cover m. With less information,
  Cauchy gives m²/∑w². Alternatively group relative entropy of w/W
  against uniform by success and failure. If k/N < m/W and P = k,
  binary divergence is increasing in the first argument above k/N.
  The log sum inequality therefore forces
  m^m (W−m)^(W−m) ≤ (∏ w^w) k^m (N−k)^(W−m), taking 0⁰ = 1.
  Test this with integers. The sorted bound dominates the other two.
* **e16** for every pair x,y passing F,G respectively, minorize equality
  by a function of Hamming distance. The sum over degree j characters
  of their products at x and y depends only on the distance. Summing
  this kernel over all pairs gives the level j dot product of u and v.
  Fit through degree six on all nine distances and repair as in e04.
  The resulting sum certifies seven on blocked but zero on zero, where
  the relative bit vector of two uniform points is uniform. Restricting
  it to odd parity preserves all moments through degree seven while
  excluding equality. Thus no such minorant can have positive mean.
* **e17** double the exact joint count on the even parity class. Each
  fixed bit matches the two classes bijectively. The discrepancy costs
  at most the sum of the two groups' changing edge counts for that bit.
* **e18** hide which G row belongs to which prefix within each row sum.
  Minimize overlap by assignment of the full row patterns. The true
  assignment is feasible. Integer row and column prices bounded in sum
  by cell costs certify the matching cost. Unlike e05 this keeps the
  multiset of patterns, losing little when row sums identify the rows.
* **e19** for each group subtract half the sum of singleton Walsh signs
  for bits with a decreasing edge. This makes each corrected function
  increasing in the bits. Their covariance is nonnegative by conditioning
  successively on independent bits. Expand and pay the linear terms.
  This uses the association principle of [b11](b.md) with a different
  correction that often costs more than the original group product.
* **e20** keep assignments where the quadratic Walsh projection of F+G
  reaches one. Sum F+G−1 there. On any selected region this undercounts
  by missed joint passes and selected joint failures. It needs both
  group counts inside the predictor.
* **e21** the uncorrected group product gives 224×182/256 on regular,
  exceeding 157. This tests the same premise as b12 after grouping.
  **e22** transform each block of four signs by a Hadamard matrix
  divided by two. The Gram matrix stays fixed. The new count is 179
  on regular and 64 on tied, versus 157 and 132. Neither direction holds.

The abstract on [Fourier spectra of halfspaces](https://arxiv.org/abs/1202.6680)
suggested measuring discarded spectral energy instead of assuming it
small for intersections. The [nonuniform Boolean inputs abstract](https://eprint.iacr.org/2002/021)
suggested testing a change of measure. The weights here can couple the
bits. Neither paper supplies an assumption or a bound used above.

## Next experiment

Restrict e04 to a few shared bits, where separation can be checked
by maximizing and minimizing each remaining linear row over the free
bits. A partial assignment that admits any failing completion forces
q ≤ 0 there. Measure how often this leaves room for a positive q before
trying to estimate even the low moments of F. At full size one must
still average over the actual support law at each reached input before
applying the deficit to [Stock.admission](../../Challenge.lean).
The [Retained.third_bound](../../RetainedBudget.lean) hypothesis
`firstThree f r shortfall ≤ 2.5792 / 2^136` and the later estimates for
`challenge_of_estimates` remain open. No change to the sampler or retries
enters this comparison.
