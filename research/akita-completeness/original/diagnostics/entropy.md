# Relative entropy on uncovered L3 histories

Fix the request before the shared tape. Keep the original earlier
partition, fresh trials and [equation (4)](profile.md#replace-mean-credit-by-counting-qualifying-tables).
Let P be the uniform law of History in [OverflowLaw](../OverflowLaw.lean).
On d in part h define

    p(d) = S(d) 1{uncovered d} (1−40u(h))₊,   B = 2.45 · 2⁻¹³⁶.

A failed trial contributes zero. The proposal mask at level two and
its endpoint are part of the earlier observation. Changing measure
below is a proof device only. In particular there is no extra draw
of the setup or change to the coefficient experiment.

## The exact cost of biasing the earlier history

Equation (4) is equivalent to the following bound for **every**
law Q supported on p > 0, with natural logarithms,

    KL(Q ‖ P) + E_Q log(1/p) ≥ log(1/B).                     (5)

Write Z = E_P p. If Z > 0 the difference from log(1/Z) on the left
is exactly KL(Q ‖ pP/Z). Its minimum is attained at density p/Z.
If Z = 0 no such Q exists. The second term matters even when every
passing, uncovered history has the same positive deficit. At deficit
1/8 it costs three bits, allowing eight times the mass of a unit
deficit. Counting every positive deficit at unit cost can lose the
entire margin.

[Overflow.deficit_entropy and equation_four_iff_entropy](../OverflowLaw.lean)
verify both directions on finite distributions, including the zero
case. Overflow.equation_two_of_entropy applies the bound to the
original equation (2), conditional on eligibility and (5). This
eliminates the need to estimate the mean by an unweighted tail.
It does not supply a lower bound on (5) for every request.

In bits the available cost is about 134.707218. A violating law
would live entirely on uncovered fresh passes. Split its relative
entropy by the chain rule in the actual observation order. For each
transcript a new affine readout with conditional rank r has cost

    r log₂ q − H_Q(readout | transcript).

This follows by dividing by the true conditional mass q⁻ʳ on the
affine image. A law assigning positive mass to an inconsistent
reading has infinite cost. The conditional contributions are averaged
under Q. A constant reading contributes zero. The same rule uses the
actual number of uniform bits for a fresh mask. No lower bound on a
rank is needed. Paying this cost on each readout separately against
its unconditional law can count the same random variable many times.

Since p is constant on a passing uncovered part, the minimizing
density leaves all unrevealed setup readings uniform on the original
fiber. One can refine the part by the pass and coverage flags before
using this observation. Thus paying for the later setup exception is
a separate conditional question. Combining the two entropy budgets
without keeping their conditioning can give a false obstruction.
