# Overlap bounds for one L3 proposal

An ordered first-hit bound using at most two earlier sites per site
certifies **8 of the 12** passing assignments on blocked and **82 of 84**
on shifted. It recovers the full count on zero, sparse, tied and regular.
It certifies zero on edge despite four passes. On dense all 256
assignments fail. Those two cases separate loss in the bound from
failure in the reduced experiment.

Run `python -B b.py` with NumPy and SciPy. Rows give lower counts in
`_panel()` order versus enumeration. For a rational upper bound U on
the number of failing assignments, the count is at least
`max(0, 256 − floor(U))`. The script checks polarity before taking this
maximum. The one refuted row deliberately tests the independence premise.
All statistics in this screen come from the reduced cube. The input
column names what an alternative proof would have to supply.

## First hits

Write Eᵢ for a site violation, cᵢ for its count and K for the number of
violations on one draw. In any site order, the new failures at i are
contained in Eᵢ minus the union of any earlier sites. For b03 let
d(i,S) be the smallest count left by subtracting up to two events
from S. Each choice costs one marginal minus two overlaps plus their
triple intersection, omitting unused terms. Subset minima give all d.
Start D(∅) at zero and minimize D(S) + d(i,S) over the last site i of
S ∪ {i}. The script uses O(m² 2^m) work and O(m 2^m) storage for m sites.
For a fixed order, the same upper bound principle takes O(m³) candidate
checks. The search chooses the bound independently of each draw.
It never reorders the sampler. This bound dominates the forest
bound since listing parents before children permits every forest edge
to supply the single predecessor of its child.

This experiment was prompted by the abstract on
[cherry graphs](https://arxiv.org/abs/1807.01762). It suggested retaining
two predecessors. The recurrence here allows every pair regardless of
edges chosen earlier. The [union bounds abstract](https://arxiv.org/abs/2505.12243)
suggested tracking the exact truncation error for b05. The arguments
below are direct and require no paper-specific theorem. Local IACR
DenseOn and Graphify hits supplied no bound used here.

## Other certificates

* **b01–02** charge K, then subtract the edges of a maximum overlap
  forest induced by the hits. A nonempty induced forest has at most K−1
  edges. Kruskal's algorithm needs only pair counts.
* **b04–05** charge K minus pairs plus triples. For K positive the
  excess is choose(K−1,3). Remove a triple if its intersection implies
  an earlier event preceding all three. At most choose(K−1,3) removed
  triples can fire, since none contains the first hit. Testing
  implications may require fourth-order data.
* **b06** connect sites with positive overlap and include self loops
  on active sites. Discount every distinct hit pair by two divided by
  its common neighborhood size. All K hits are common neighbors,
  so total discount is at most K−1.
* **b07** subtract a greedy disjoint packing of intersections with
  predecessors at each site. **b08** split the site list in half
  recursively and subtract disjoint cross-pair intersections from
  the two child bills. They lie inside the intersection of the child
  unions. Pairwise disjointness needs triples in b07 and up to four
  events in b08.
* **b09** give sites a uniform random priority order. Among hits, the
  global minimum beats every hit among its four largest-overlap
  neighbors. Count all such local minima in expectation by charging
  1/(1+d) when d neighbors hit. No random sampling enters the result.
* **b10** join sites sharing a sign. For any site set S containing i,
  write T = S ∖ {i}, R = T without neighbors of i, and pᵢ = cᵢ/256.
  Compute Q(S) = Q(T) − pᵢ Q(R) from Q(∅) = 1. This sums signed
  probability products over independent sets, so any i works. If
  all Q are positive, the no-hit ratio P(S)/P(T) is at least
  Q(S)/Q(T). Indeed independence gives P(S) ≥ P(T) − pᵢ P(R)
  and induction along R to T bounds P(R)/P(T) by Q(R)/Q(T).
  Otherwise the screen reports zero passes certified.
* **b11, b13, b22** split rows into the two violating tails. Orient
  each by coefficient signs. Compatible orientations allow the same
  increasing coordinates. Harris association follows by conditioning
  on one sign at a time, since two increasing functions of a single
  bit have nonnegative covariance. In b11 multiply avoidance
  probabilities within each compatible class and sum the resulting
  failure bounds. In b22 discount each tail by the product of its
  probability and the largest compatible earlier probability, a lower
  bound on their overlap. In b13 join conflicting orientations. Given
  avoidance of any nonneighbors, tail i has probability at most pᵢ
  by opposite monotonicity on its own signs, after fixing the other
  signs. Use xᵢ = 2pᵢ only when all xᵢ < 1 and
  pᵢ ≤ xᵢ ∏(1−xⱼ) over neighbors. Then even given arbitrary earlier
  avoidances the tail probability is at most xᵢ. Induct on the number
  conditioned upon, adding neighbors last and dividing by at least
  their avoidance product. Multiply the conditional avoidance bounds.
  A failed sufficient test gives zero.
* **b12** multiplying two-sided marginal passes overstates admission on
  regular and dense. Disjoint supports would justify that product.
  **b20** keeps each first-hit charge and multiplies only the
  avoidances of predecessors with mutually disjoint supports also
  disjoint from the charged site.
* **b14** updates the union indicator as U + E − UE and merges equal
  intersections. Equality of sets matters, equal counts do not suffice.
  **b17** merges parity checks only while no feasible nonempty hit
  pattern maps to zero. Thus at least one odd check detects the union
  exactly. Both require expensive information about the entire cube.
* **b15** charge each hit the reciprocal of the minimum K given that
  hit. The K charges sum to at least one. **b16** greedily cover all
  nonempty patterns by sites, maximizing newly covered mass per unit
  site count. Sum the selected counts. **b18** instead price hits and
  pairs with signed coefficients. A floating LP proposes prices in
  [−4,4]. Round to integer millionths and normalize by the minimum
  integer price over feasible nonempty patterns. This certifies every
  pattern costs at least one, even if the solver missed the optimum.
  The support may be exponential. Observed patterns alone cannot
  replace a proof of support.
* **b19** count starts of cyclic runs of hits and charge one more
  when all sites hit. **b21** project violations onto the first four
  signs by allowing the remaining signs to maximize or minimize each
  row separately. Charge every completion of a flagged prefix.

After rounding and truncation the equal rows are b02 and b07,
b04–06 and b08, b10 and b20, b14 and b17, and b15 and b16.
In particular the two exact controls use full incidence information.

## Stock obligation

Test b03 next on small groups of sites with certified high pair
overlap. Optimize orders within groups, then sum their bounds.
A stock proof needs upper marginals, lower pair overlaps and upper
triple intersections under the same conditional sign law. This
argument removes any independence requirement between those sites.
It leaves the actual stock slab widths, support averaging and the
distribution of reached outputs unresolved. Use the complement bound
before the shortfall at each output. The required
[Retained.third_bound](../../RetainedBudget.lean) hypothesis is still
`firstThree f r shortfall ≤ 2.5792 / 2^136`. No change to
[Stock.Challenge](../../Challenge.lean), retries or later allowances
is proposed.
