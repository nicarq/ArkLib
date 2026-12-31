# G. What the cap costs beyond exhaustion

On the [reduced law](design.md), charging only the probability of 4,096
misses gives **0.06830292** after selection. The bill is **0.18866018**.
The omitted cost comes from all 333 histories with one to six passing
L3 assignments. The 74 histories with zero passes already cost one
under either rule.

Run `python3 -B g.py` with NumPy and SciPy. Let k of N = 256 assignments
pass on one output, p = k/N, q = 1−p, x = 40p and z = 1−x. The first
pair compares a proposal to H = max(z,0), averaged with mass 1/2048
per passing L2 assignment. The second compares its selected average
plus 2⁻¹⁴⁹ to the selected bill max(H,q⁴⁰⁹⁶). For m positive L2 passes
in one setup, each gets mass (1−(1−m/N)⁴⁰⁹⁶)/(8m). Empty setups
contribute zero. Only the display uses rounded values. The script
checks the fresh inequalities as rationals and checks the bill after
scaling by N⁴⁰⁹⁶. The label `exact` applies to H.

The scalar tests use k to evaluate hypothetical statistics. For example,
integrating q⁴⁰ requires the joint miss probability of 40 independent
probes on the **same** output. Substituting a mean rejection rate before
taking the power loses this dependence. Probes are proof devices.
The original sampler stays unchanged.

## Scalar tests

* **g01, g02** use the probability that 40 probes miss. The expected
  hit count is x, so the miss probability dominates H. Independent draws
  give q⁴⁰. Distinct draws give C(N−k,40)/C(N,40). Coupling the samples
  until the first duplicate bounds their difference by 780/N.
* **g03** takes the Bernstein polynomial E H(J/128) with J binomial
  of size 128 and rate p. Convexity suffices. Only counts 0 to 3 cost
  anything. This gives 0.13754030 fresh against 0.11625671.
* **g04** subtracts 780p²q⁶² from q⁴⁰. For J hits in 40 draws,
  q⁴⁰−z = E (J−1)₊ ≥ Pr(J=2) = 780p²q³⁸. The smaller subtraction also
  preserves nonnegativity since 780p²q²² peaks below one at p = 1/12.
  Its fresh cost drops to 0.14650286. One needs a lower bound on the
  subtracted probability.
* **g05** uses q²⁴(1−8p)². Below 1/40 the factors dominate
  1−24p and 1−16p respectively. Above it the square suffices.
* **g06** squares T₅((17−32p)/15) normalized by its value at zero.
  Up to 1/40 the argument exceeds one. T₅(1+t) has positive coefficients,
  so the square is convex there. Its normalized slope at zero is
  −194131520/4912337 > −40. Beyond 1/16 the argument lies in [−1,1].
* **g07** takes the squared modulus of the mean of exp(ijθ) for
  j = 0,…,10 with cos θ = 1−2p. The inequality
  1−cos(jθ) ≤ 2j²p follows by telescoping the powers.
  Summing the pair differences gives 4∑(11−j)j²/121 = 40 for j = 1,…,10.
* **g08** adds a uniform variable in [−d,d], d = 1/8, to z before
  taking its positive part. Convexity gives the upper bound.
  Integration gives ((z+d)₊²−(z−d)₊²)/(4d). The excess is exactly
  (d−|z|)₊²/(4d). Only counts 6 and 7 contribute excess here.
* **g09** uses the reciprocal of ∑ xʲ over j = 0,…,12. Multiplying
  the sum by z gives 1−x¹³ ≤ 1. Even at p = 1 the bound exceeds
  2⁻¹³⁶, so this degree cannot handle a full unit of mass.
* **g10** divides (1+z)¹⁶ by D = ((1+z)¹⁶−(1−z)¹⁶)/z, extended
  to D(0) = 32. D is a positive even polynomial. Subtracting z leaves
  (1−z)¹⁶/D. At large negative z the bound grows, giving 5.73480007
  fresh. No clipping hides that cost.
* **g11** averages the 16 tests x < j/16 for j = 1,…,16. This rounds
  H upward to sixteenths and retains zero for x ≥ 1.
* **g12** scales q⁹⁶ so its tangent at p = 56/3800 equals z.
  Convexity gives the bound. This shares the miss statistic of g01,
  with a different proof and a multiplier above one at p = 0.
* **g13** uses Y = 1−40J/256 with J binomial of size 256 and rate p.
  H ≤ E Y₊ ≤ (z+√(z²+1600pq/256))/2 by Cauchy. The script rounds
  the root upward in units of N⁻².
* **g14** minimizes the sum of a degree 18 polynomial on all 257 nodes
  subject to dominance. Round the proposed Chebyshev coefficients to
  billionths and shift by the exact largest deficit. The solver may vary.
  The rational check covers these nodes only.
* **g15** uses H(k/N) = ∑ C(k,j) ΔʲH(0), with differences in steps
  of 1/N. Expanding differences cancels every earlier value by the
  binomial theorem. This needs factorial moments through degree N.
* **g16** drops the cap loss. The exact comparison above refutes this
  even after adding 2⁻¹⁴⁹ to the selected estimate.

## Tests using the pattern of passing signs

* **g17** chooses one sign assignment from each antipodal pair with
  independent fair choices. With b full pairs and s split pairs the
  count is b + Binomial(s,1/2). Divide by 128 and use convexity.
  This gives 0.12285911 fresh. Pair counts already require the full
  table here.
* **g18** counts empty cyclic runs of length 40 in lexicographic order.
  Each assignment occurs in 40 runs, so the same first count argument
  as g01 applies. Clustering raises the cost to 0.22669983.
* **g19** counts passes in the first 32 positions. Seven settle H.
  On zero, sample one of eight equal remaining blocks, otherwise one
  of two. Expand the chosen count by the block count and add the prefix.
  The total is conditionally unbiased for k. Average the resulting
  charges by convexity. The script integrates all block choices.
* **g20** stops at the seventh pass or the end. It agrees exactly with
  g15 using 193,056 of 449,536 possible probes in the given order.
  This counts positions inspected by that rule after the benchmark
  built the whole table. Every costly history requires a full scan.
* **g21** counts occupied groups of 16, a lower bound on k. Monotonicity
  of H suffices. Collisions within groups discard passing mass.
* **g22** multiplies (1+t) once per pass modulo 2 and t⁵.
  Since (1+t)² = 1+t² modulo 2, coefficients at 1, 2 and 4 recover
  the low three bits of k. The residue is a lower bound but multiples
  of eight pay one. Only g15 and g20 agree on every history.

## Next test on the original law

Try g08 on a certified lower bound for p. It costs 0.11651993 here
and vanishes once p ≥ 9/320. Bound the two truncated second moments
on the same fresh law, keeping a lower bound on the subtracted term.
Alternatively bound only the first term. This loses cancellation but
keeps the cutoff. The small experiment removes any independence premise
between sites. It still fixes supports and omits the first two stages.
It supplies no bound on those stock moments for arbitrary inputs.

For 0 ≤ p ≤ 1, [Retained.forty](../../PolicyLaw.lean) bounds the bill
by H + 2⁻¹⁴⁹. [Retained.third_bound](../../RetainedBudget.lean) requires
`firstThree f r shortfall ≤ 2.5792 / 2^136` and gives the unchanged
reached bill bound for any invariant A. The later estimates remain
separate obligations.

The local [Bernstein approximation abstract](https://arxiv.org/abs/1508.06933)
suggested testing g03 by retaining the low binomial counts instead of
paying a uniform error. The [birthday collision abstract](https://eprint.iacr.asia/2003/137)
prompted the coupling check for g02. Neither proof uses a paper theorem.
