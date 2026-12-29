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

## Eliminate the table counts at arbitrary rank

Let δ = 2⁻¹⁴⁸. For h and 0 < u < 1 write

    Fₕ(u) = Pr[passing, uncovered and Uₓ ≤ u | h],
    Uₓ = E_a (1−Mₓ(a))₊.

Only the conditional probability on h divides by the mass of h.
No conditional probability here divides by the passing mass.
The exact [original eligibility definition](../OverflowLaw.lean)
satisfies the following implications on every positive-mass part.

    Fₕ(u) ≤ δ    implies    eligible(h,u)    implies    Fₕ(u) ≤ 2δ.

Thus a population estimate on fixed-size tables can be dropped
entirely. The original definition allows arbitrary finite table
lengths. The replacement concerns the true mask average. It leaves
a one-bit gap in the conditional probability, including at rank zero.
The option u = 0 remains available independently of eligibility.

For sufficiency, average the true bounded benefit vₓ(a) on a uniform
table. Pair each entry with itself, a permitted permutation. There
are only finitely many completed histories, so the minimum s of all
Uₓ strictly above u, together with 1, satisfies u < s ≤ 1. Put

    b = (s−u)/4,    r = (s+u)/2,    m = floor(nr).

Then log(1+bu) < r log(1+b) and br < bs/(1+b). Choose n so large
that 4(1+bu)ⁿ ≤ (1+b)ᵐ and the number of histories times
exp(bm−nbs/(1+b)) is at most 1/2. For Uₓ ≥ s the probability a
uniform table has sum below m is at most that exponential. Indeed
exp(−by) ≤ 1−by/(1+b) for 0 ≤ y ≤ 1, by exp(by) ≥ 1+by. Multiply
over independent entries and use Markov's inequality. A union bound
over all completions now leaves at least half the tables simultaneously
good. Keep that set at uniform conditional density at most two.
For each such table only the histories counted in Fₕ(u) require loss.
The density is chosen before any of those completions is revealed.

For necessity, take any certificate in the existing definition.
For x with Uₓ ≤ u the [product bound](profile.md#replace-mean-credit-by-counting-qualifying-tables)
gives table success mass at most 1/2 after multiplying by the
certificate density cap. The mean table loss at x must therefore
be at least 1/2. Integrating the loss on h proves the claim. Neither
argument assumes independent setup readings. The weak inequality at
the atom Uₓ = u is intentional.

[Entropy.common_tables and tables_of_quantile](../EntropyLaw.lean)
prove the uniform construction. The [scope check](EntropyScope.lean.in)
uses the unchanged private definitions to prove both directions
as Overflow.eligible_of_quantile and Overflow.quantile_of_eligible.
Overflow.equation_two_of_quantiles takes the sufficient side and (5)
to the uncovered bill. The [standard check](../check.py) elaborates
that linkage in one temporary Lean source so the research helpers
remain private. All these are theorems about the comparison. None
assumes or proves a concrete conditional tail for every request.

## A pair of entropy bounds that locates the obstruction

Split earlier parts by the fresh pass and uncovered flags. For an
active part let qₖ(h) be the smallest value of U on the part with
Pr[U ≤ qₖ(h) | h] > 2⁻ᵏ. A finite conditional law has such a value.
Define Zₖ as the original unnormalized mean of (1−40qₖ(h))₊ on
active parts. Then

    Z₁₄₈ < B    suffices for (4) with eligibility,
    Z₁₄₇ ≤ B    is necessary for (4) with eligibility.

For the first claim choose u just below each positive q₁₄₈,
capping at 1/40, and zero when the quantile is zero. A uniform
decrement η raises the cost by at most 40η, which fits by strictness.
For the second, a positive eligible u must be strictly below q₁₄₇.
A zero assignment never decreases the price below the quantile price.
This does not settle equality at the sufficient boundary.

Equivalently, qₖ is the minimum over conditional laws R on the actual
setup completions with KL(R ‖ P(·|h)) < k log 2 of the **largest** U
in their support. A distribution supported on an event of mass z
costs at least −log z, attained by conditioning on that event. Apply
this fact to the sublevel sets. This characterization and the last
display are written deductions. The strict entropy inequality handles
atoms at exactly 2⁻ᵏ.

Use (5) at p = (1−40qₖ)₊ to evaluate Zₖ. In particular a violation
of the sufficient test yields a tilt of the earlier parts with at
most 134.708 bits of relative entropy and, on each part of positive
tilted mass, a conditional law costing less than 148 bits supported
entirely on small true savings. The earlier log deficit penalty is
still due. This is the remaining unrestricted comparison. It keeps
the full dependence of the observations on the request.
