# Removing sparse sets of costly masks simultaneously

Let C be the integer charge \(J1_{V^c}\) in [(75)](../sign_carry.md), including earlier passage, coverage, q₀, price gates and the actual minimum over feasible directed graphs. Let \(M=512·511\). Define C* below on an auxiliary representation of the **same** fresh law. For every fixed request, including rank zero,

    E(C − C*) ≤ 4938 / (1000 · 2¹⁵⁰).

In particular the following single bound suffices for (75).

    E C* ≤ 4056 / 2¹⁵⁰.                                            (A)

This pays for entire successive rounds of exclusions once. Each surviving assignment at level t has both nearby and distant alternatives costing at least t, including alternatives changing just the supports. Even after fixing hundreds of arbitrary linear observations there must be other surviving assignments. This conclusion uses the earlier law only to average. There is no hypothesis about the rank of the response map.

## The original draws

Use the [colex pairing](30.md) independently in each fresh L₂ word. Sample the cylinder with its exact original probability. Randomly pair 2k of its optional sites. For each pair one fair bit chooses the occupied site and another chooses its sign. Use a fresh sign at each forced site. Every optional subset has equal probability by permutation symmetry, and all signs at occupied sites are independent. Thus every decoded word, including its original ordering of sign slots, has its prescribed probability. The other independent randomness of the original experiment is unchanged.

If the total number of optional choices is below 855, take C* zero. Otherwise fix all earlier data and pairings. Keep 855 choice bits in row and pair order, fixing any excess. Keep all 930 sign bits, indexed by occupied pairs and forced sites. This gives a uniform cube of dimension 1785. The original gates are evaluated on each decoded word, including any dependence of the earlier tests on the actual support. Each assignment decodes to a distinct tuple of masks even if the responses coincide.

## The sets that survive

For each integer t from one through M start with the assignments costing at least t. Delete an assignment when **any** of the following requirements fails on the remaining set. The rows in the table are restrictions to fibers, holding all other bits fixed.

| Bits varied | n | d | Nearby radius 2h | Minimum distant separation a |
|---|---:|---:|---:|---:|
| All | 1785 | 578 | | |
| Signs only | 930 | 240 | 54 | 240 |
| First 854 choices only | 854 | 211 | 56 | 212 |

* No binary polynomial of total degree at most d may be one here and zero on every other remaining assignment in this fiber.
* Where a radius is given, require at least eight **other** remaining assignments within that radius.
* Where a is given, require at least \(2^{n-174}\) remaining assignments in **each** of the distance classes 0 and 2 modulo four, restricted to distances between a and n−a inclusive.

Delete to exhaustion. All requirements become easier on supersets, so no deletion can touch a subset already meeting them internally. The resulting largest such subset is unique and nested in t. Let C* count the levels at which an assignment remains. This argument allows sequential or simultaneous deletion and arbitrary tie breaking.

## Accounting, including later rounds

At a fixed level, charge each deletion to one failed requirement. Fix the other bits when bounding deletions in one fiber. The bounds below hold after *all* rounds. Multiply their fractions by M to sum over levels. No independence between requirements or fibers is used.

1. **Polynomial tests.** In deletion order, the witness polynomials evaluated on assignments deleted for this reason form a triangular binary matrix with diagonal one. Each polynomial vanishes at every later such assignment. By reducing powers on bits the dimension is at most \(D(n,d)=\sum_{i=0}^d\binom ni\). Thus at most D assignments are deleted for this reason. This extends the [affine witness argument](31.md) to successive deletions and arbitrary polynomials of the indicated degree.
2. **Nearby lists.** Around each deletion for this reason put the sphere of radius h. At any sphere point the earliest of the covering centers could see all the others within distance 2h before deletion. Thus there are at most eight covers. The deleted fraction is at most \(8/\binom nh\) by [incidence counting](packing.md).
3. **Distant lists.** For one class let S consist of assignments deleted for lacking its required neighbors, and let E count its ordered pairs at those distances. Write \(K=2^{n-174}\). At deletion there were at most K−1 later neighbors, so \(E\le2(K-1)|S|\). For
   \[
     b=2^{n/2-1}+\sum_{i<a,\ i\text{ even}}\binom ni
   \]
   the [Walsh bound](12.md) gives \(|S|^2/4\le b|S|+E\). Both dimensions are 2 modulo four. Equivalently the checker verifies every unnormalized Walsh coefficient of the class indicator plus b at zero, including the constant coefficient at least \(2^n/4\). Summing characters over S twice gives squares. Thus at most \(8(b+2(K-1))\) assignments are deleted for the two classes combined.

The exact upper costs below are rounded **up** in units of \(2^{-150}/1000\).

| Source | Cylinder | Polynomial | Nearby | Distant |
|---|---:|---:|---:|---:|
| All | 647 | 954 | | |
| Signs | | 808 | 338 | 823 |
| Choices | | 336 | 119 | 913 |

The sum is 4938. The cylinder cost uses the coefficient sum below 855 of \((\sum_{(n,k)}\binom nk z^k)^{30}\) divided by \(2^{2940}\), multiplied by M. This accounting takes place before first passage. It uses no extra allowance from (33) or later stages.

## A surviving point requires many other true continuations

At any survivor in one row of the table, take its vector of evaluations on all squarefree monomials through degree d. This vector is in the binary span of the other survivors' vectors in the fiber. Otherwise a separating linear functional would give exactly the forbidden polynomial. Thus a subset containing the point sums to zero on every such monomial.

Impose any r ≤ d binary affine equations through that point. The product of their indicators has degree at most r. On the restricted subset all polynomials of degree through d−r still sum to zero modulo two. A nonempty such set has at least \(2^{d-r+1}\) points. For degree zero use even cardinality. For positive degree, split on any nonconstant coordinate. Each side is nonempty and annihilates polynomials of one lower degree by multiplying by the corresponding bit indicator. Induction proves the bound. In particular there are still at least two costly survivors after **any** 578 affine bit constraints on the full cube. This is a statement about masks. Different masks need not give different energies.

## What the result cannot do

The exclusion applies to any bounded integer cost, so we can test it on the stronger relaxation in [the packed array example](../affine_pressure.md). Charge 41664 on the joint event there and zero elsewhere. The written lower bound before deletions exceeds \(41664/2^{137}\), including at maximal energy rank. Hence even after all deletions that relaxed mean exceeds

    (41664 · 8192 − 5) / 2¹⁵⁰ > 4061 / 2¹⁵⁰.

This also holds for a fixed image realization by averaging. No payment requirement on these arrays follows. The original earlier law gives the whole constructed family mass below 2⁻³¹⁹. Thus a uniform argument over packed arrays dropping coverage and earlier information would still fail. This obstruction concerns the stronger relaxation specifically.

The remaining obligation (A) needs an **upper** bound on the mass of persistent costly sets under the true earlier law. Iterating the proposed deletions on a 1785-dimensional cube would itself be infeasible. A useful next test must link many costly continuations to an observable constraint on the earlier packed cells or offsets. The counting argument pays for exceptions to such a link only if their witnesses pass one of the stated tests.

## Checks

Run `python3 -B diagnostics/sign_core.py` from original. It checks the exact cylinder convolution, every coefficient in the two distance inequalities by the Krawtchouk recurrence, and all eight rounded costs. The reduced four-bit test checks all 65536 starting subsets. It compares every permissible first deletion to parallel deletion with a linear polynomial test and two types of distance constraints. There are 2898 distinct final sets and up to four parallel rounds. This checks the iteration on a small model. The dimension and counting proofs above are independent of this experiment.

[The private Lean scope](../SignCarryScope.lean.in) proves `sign_ordered_count` from an injective deletion order, symmetric loop-free weights, a later-neighbor upper bound and the quadratic density inequality. It proves `sign_core_budget` from the previous label and group payments, the bound on the removed mean and (A). For the latter use as core the conditional mean over auxiliary pairing choices given the original history, so both means have the same domain. The counting and Walsh instantiation above are written deductions with integer checks. The original unrestricted bound has not been proved in Lean.
