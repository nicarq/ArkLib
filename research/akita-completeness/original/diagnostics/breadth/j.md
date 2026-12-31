# Joint information for the fresh shortfall

The three adjacent pair tables give a sharp ceiling of **8362/65536**
over all couplings with those tables. The true fresh cost is **7619/65536**.
Even the six pair tables give the same computed ceiling here. A different
summary recovers the truth with 13 lower-tail counts.

Run `python3 -B j.py` with NumPy and SciPy. On the [reduced law](design.md)
each of 1,756 passing histories has fresh mass 1/2048. Earlier failures
contribute zero. Split the 256 L3 assignments by their first two signs.
Let x₀ through x₃ count passes per group, each capped at seven. Write
h(k) = (32 − 5k)₊. The cost per history is h(∑x)/32, unchanged by
capping. All methods use statistics extracted from enumeration. The script
checks the sum against the uncapped counts before printing rounded values.

## Which joint tables matter

**j08** uses a path with one layer per x. Give each edge (i,j) the
corresponding adjacent pair count as its capacity. Pay 32 per unit
of flow, less five times each visited value. Under any coupling, the
positive-loss histories form a feasible flow with profit equal to the
total loss. Conversely decompose a maximizing flow into paths. The unused
capacities also conserve flow and decompose into paths. Their union
realizes the required tables and earns at least the optimal profit
after applying the positive part. This proves sharpness. For gain g,
conservation matrix D and capacities c, any potential v gives the
ceiling c · (g − vD)₊. The script checks integer feasibility and equality
with the proposed potential.

**j09** uses all six pair tables. Sum one function per pair to dominate
h on all 4096 states. **j16** uses the same dual calculation on different
information. Set A = min(7,x₀+x₃), B = min(7,x₁+x₂). Keep their marginal
laws and E[AB]. The dual now has two one-variable functions and a multiple
of AB. Round both solvers' prices to millionths and add the largest
signed deficit to the intercept. Integer checks certify the ceilings.
The match between j08 and j09 concerns upper bounds. I did not certify
a matching primal for j09.

The [arXiv abstract on marginal constraints](https://arxiv.org/abs/1701.04167)
suggested comparing a tree with unrestricted pair data. Its risk measure
differs from this hinge. A Graphify excerpt of the [IACR event inequality example](https://eprint.iacr.org/2026/1071.pdf#page=26)
prompted the containment test in j15. No paper theorem enters the checks.

## Other four-group summaries

| Test | Reason |
| --- | --- |
| j01 | Convolving the four marginals assumes independence. It gives 0.01134310, below 0.11625671. |
| j02 | For any m costly histories, each column sum there exceeds or equals the sum of its m smallest entries. Sorting all columns together attains the worst case over m. |
| j03 | For z = 32 − 5∑x use 2z₊ = z + abs(z) and Cauchy on the absolute value. This needs the mixed second moments of clipped counts. |
| j04 | Interpolate each coordinate between 0 and 7 by convexity. Only the all-zero corner costs anything, giving 32∏(1 − xᵢ/7). |
| j05 | For d occupied groups the sum is at least the maximum plus (d−1)₊. |
| j06 | For each ∑xᵢ² tabulate the least possible ∑x on the integer grid. The energy histogram then gives 0.12092590. |
| j07 | Rounding each x down to even puts the total in an interval of width four. The chord of h uses only the mass and first moment per cell. It gives 0.12081909. |

## Two-group summaries

Write P for the distribution of (A,B) among passing histories and Q
for the product of its marginals. Convert every conditional expectation
back to fresh mass by multiplying by 1756/2048. Set H = h(A+B).

* **j10** multiplies the Q mean by the largest P/Q ratio on its support.
* **j11** subtracts both Q conditional means from H and adds its Q mean.
  The residual R has the same integral against P−Q as H. Cauchy bounds
  this integral by √(E_Q[R²] ∑(P−Q)²/Q). Roots round upward.
* **j12** subtracts (h(A)+h(B))/2 from H and adds 8. The result lies
  in [−8,8] and the subtracted terms cancel against P−Q. Charge
  8∑abs(P−Q).
* **j13** sums P−Q along each row up to each B threshold. By summation
  by parts these prefix errors have coefficients in [0,5]. Their sum
  over rows vanishes at each threshold, so charge 5/2 per absolute error.
* **j22** writes H as a sum of indicators A ≤ i and B ≤ j, weighted
  by 3 if i+j = 5 and 2 if i+j = 6. These are the mixed differences
  of H. They telescope and the code checks every pair. **j14** adds
  32 times the largest quadrant excess over Q to its mean.
  **j15** bounds each quadrant by the count at (t,t) plus the two
  marginal strips t < A ≤ i and t < B ≤ j, minimized over t.
* **j17** writes H = d − min(d,e) for d = h(A), e = 5B. Cauchy gives
  E[min(d,e)] ≥ E[de]²/E[de(d+e)] since max(d,e) ≤ d+e.
  Take zero credit for a zero denominator.
* **j18** takes q = ⌊A/2⌋ + ⌊B/2⌋ and charges h(2q).
  If q is below three, deduct five per set
  bit. At three deduct two if either bit is set. This matches j22
  exactly with different conditional statistics.
* **j19** adds the positive parts of 16−5A and 16−5B. For opposite
  signs deduct the smaller magnitude rounded down to 0, 1, 5, 10 or 15.
* **j20** within each A < 7 charges the positive part of the signed
  conditional mean plus half the mean absolute deviation. This follows
  by subadditivity since the centered deviation has mean zero.
* **j21** uses h(A)h(B)/32. When A+B ≤ 6 the extra term is 25AB/32.
  This product resembles j04 but cuts each factor at the true hinge.

## Next stock test

Split the actual L3 proposal space into two disjoint parts. At each
history let a and b be 40 times the respective **unconditional**
passing masses within that proposal space. Then

    (1 − a − b)₊ = ∫₀¹ 1{a ≤ t and b ≤ 1 − t} dt.

For each mesh interval [l,r], charge its width times the fresh mass
of a ≤ r and b ≤ 1 − l. Certified lower bounds on a and b also work.
Start with a split by one sign and test which intervals carry excess
on fixed histories. This needs joint upper bounds for the two small
admissions on the same history. The benchmark removes an independence
assumption but fixes supports and omits L0 and L1. It gives no uniform
bound on those events for arbitrary stock inputs.

[Retained.third_bound](../../RetainedBudget.lean) requires
`firstThree f r shortfall ≤ 2.5792 / 2^136` for the unchanged third
bill estimate. This test changes no sampler or selection weight.
The downstream fields of `Retained.Estimates` still need separate proofs.
