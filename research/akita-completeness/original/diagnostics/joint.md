# Restrict the witnesses to equation (8)

Use the original law P from [the entropy test](entropy.md#a-single-entropy-test-after-allowing-refinement).
Fix f, r and the same coverage predicate as in equation (1).
For a history d let p(d) be zero on failure of any of the three fresh
trials or on coverage. Otherwise use the exact price (1−40U)₊, with
U the mean over the first six L3 masks of the positive part of one
minus the expected overflow count over the last six. Put B = 2.45 · 2⁻¹³⁶.

## The pointwise restriction

Equation (8) holds precisely when **no** function w satisfies

    w ≥ 0,   E_P w = 1,   B w(d) ≤ p(d) for every d.           (9)

Indeed any such w makes log(w/p) at most −log B on its support.
Conversely if J = E_P p ≥ B, the density p/J fits (9), including
at equality. If J < B, choose a positive t strictly between J and B.
The finite entropy inequality at t proves (8) even for densities
that do not satisfy the pointwise bound. The zero-price case needs
no division. Thus there is no loss in looking only for a density
with the pointwise bound when testing failure of (8).

In particular, every event R of prior probability at most ε carries
at most ε/B of *any* such witness. This holds even if further
observations make R certain. It is stronger than a bound using
relative entropy alone. A law mixing 99% of P conditioned on an
event of mass 2⁻¹³⁶ with 1% of P costs at most 134.64 bits by
convexity, but its mass there exceeds the permitted 1/2.45.

Use ε = 2⁻¹⁶⁰. It now suffices to exclude

    w ≥ 0,   E_P w = 1,   (B−ε) w ≤ p 1{outside R}.            (10)

In fact if (9) holds, restrict w to the complement and divide by its
remaining mass, at least (B−ε)/B. This costs a relative reserve below
2.44 · 10⁻⁸. One must use the reduced budget in (10). The converse
with this fixed reserve is not asserted.

[Scoped Lean check](EntropyScope.lean.in) under the finite History law

* `equation_eight_iff` proves the exact equivalence with exclusion of (9).
* `equation_eight_of_core` proves (8) from the prior bound on R and
  exclusion of (10). Neither conditional rank nor a conditional
  exception allowance is a hypothesis.
* `equation_four_of_eight` produces eligible credits on the identity
  refinement and the original earlier budget from (8), using
  `equation_four_of_exact_lt`. The downstream transfer still uses
  `equation_two_of_entropy` with `equation_four_iff_entropy`,
  `equation_one_remainder`, `response_of_exact` and `challenge_of_response`
  with their existing coverage and later-stage hypotheses.

These reductions eliminate unrestricted searches over tilts and
separate tests on every child of an arbitrary refinement. A proof
still needs a prior estimate for the chosen R and exclusion of (10).
No field of Retained.Estimates has been discharged.
