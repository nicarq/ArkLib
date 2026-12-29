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
to the uncovered bill. Overflow.event_entropy and
Overflow.equation_two_of_two_entropy_bounds give the same transfer
using support-restricted entropy inside each part. Their inner bound
is written against P with threshold −log(P(h)δ), equivalent to
−log δ against the conditional law. Use zero credit on empty parts.
The [standard check](../check.py) elaborates
that linkage in one temporary Lean source so the research helpers
remain private. All these are theorems about the comparison. None
assumes or proves a concrete conditional tail for every request.

## How much can optimizing the certificates buy?

There is a stronger necessary bound for each u > 0. Let A be the
event of an uncovered fresh pass, and write x = U for its true
saving. On every part with positive eligible credit,

    E[1_A 1{x ≤ u} (1 − x/(2u)) | h] ≤ δ.                  (7)

In particular **the mass at zero can be at most δ**. To see this,
subtract one from the table product used for concentration. Write
C for the density cap, L for the mean table loss at this completion
and T = (1+b)ᵐ. The cap is at least one and T ≥ 2C(1+bu)ⁿ.
The centered product is nonnegative everywhere and at least T−1
on success. Hence, for x ≤ u,

    (T−1)(1−L) ≤ C((1+bx)ⁿ−1)
                ≤ C(x/u)((1+bu)ⁿ−1) ≤ (T−1)x/(2u).

The middle step follows by convexity or induction. Integrate over
the part using the original per-table loss budget. This proves (7)
without changing a parameter. The scoped Lean proof uses
Overflow.power_chord, weighted_loss and quantile_of_eligible.

The factor two at x = u cannot in general be replaced by a smaller
uniform constant using only bounded scores. Take k ≥ 2, one mask
draw from 40(k−1) letters, n = m = 1, u = 1/40 and b = 78k−79.
Give the first 2k−1 letters uniform conditional density, zero
elsewhere. The calibration holds with equality. Among k·2¹⁴⁸
equally likely completions take 2k−1 low ones. On low completion d,
score one on k−1 consecutive selected letters starting at d cyclically,
zero elsewhere. Every other completion scores one everywhere.
Each selected letter misses k completions. Pay its density on these
misses, exactly meeting the reserve. Each low mean equals u, giving
mass (2−1/k)δ. This is a reduced construction for the general lemma,
without a claim that stock masks realize it.

### Comparing (4) to the true grouped price

Set J = E_P[1_A (1−40U)₊], with the same coverage predicate
throughout. The following tests bracket feasibility when further
exposure is allowed. The first also applies to every fixed partition.

* **Necessary.** Equation (4) and eligibility imply J ≤ B + δ.
  If u > 0, the increase in price from u to x is at most
  1{x ≤ u}(1−x/(2u)). For x ≤ u ≤ 1/40 use 40(u−x) ≤ 1−x/u.
  For u ≥ 1/40 use (1−40x)₊ ≤ 1−x/u on x ≤ u. A credit at or
  below zero already pays at least one. Integrate (7).
* **Sufficient with refinement.** If J < B, reveal the completed
  history for the analysis and use u = max(0,min(1/40,U)−ε) with
  ε = (B−J)/40. Every positive credit is strictly below the true
  saving, so its lower-tail exception is empty. The price increases
  by at most 40ε. The calculation keeps the original fresh-trial law
  and only refines the partition used in the proof.

The difference δ/B is less than one ten-thousandth. This limits the
gain available from optimizing certificates. It gives no numerical
upper bound on J itself. Full exposure can be computationally much
harder than retaining the earlier affine part. These implications
do not require the prover to see future masks. Only the expectation
over those masks is used.

Overflow.equation_four_of_exact_lt proves the sufficient implication
for any positive slack at any B. Overflow.exact_of_equation_four
proves the necessary one at the original B. Both are in the
[scoped check](EntropyScope.lean.in). Only the sufficient
implication uses the freedom to refine. It does not prove that a
coarser choice made before T₂ is eligible.

## A single entropy test after allowing refinement

Put K = log₂(1/B). For a law Q supported on A and U < 1/40 let
k be its relative entropy in bits from the original joint P.
No extra conditional budget is needed if one can show

    k + E_Q[−log₂(1−40U)] > K                              (8)

for every such Q. This is **equivalent** to J < B by the same
attainment argument as (5), applied to the exact grouped price.
Conversely a single such law strictly below K − log₂(1+δ/B)
would preclude (4) with eligibility on every partition. The gap
in these tests is below .00015 bit. Indeed ln(1+t) ≤ t and
ln 2 ≥ 2/3. This comparison concerns the grouped proof only.

For example, any witness to J ≥ B must have k ≤ K. By convexity
of −log₂, the minimizing law must also satisfy

    E_Q U ≤ (1−2^(k−K))/40.

At k = K−1 the right side is .0125. At k = K−5 it is .02421875.
This last mean test is only necessary for a witness. It retains
the support restriction U < 1/40. The rank-five mixture below
explains why dropping a support restriction is costly.

A concrete next comparison is to expose affine readings up to X₂
in the original order and keep each path's entropy cost. On the
remaining affine image bound U below by
max(0, Eₐ w(a)(1−Mₓ(a))) with the [profile test](profile.md)
or any 0 ≤ w ≤ 1. Substitute that lower bound into the log penalty,
taking the best available prediction at each completed history.
A weighted sum of conditional entropy costs and these penalties
above K for all supported Q would prove (8). The missing step is
a uniform estimate on this **sum**, in particular on paths where
the joint rank is low and affine offsets are favorable to overflow.
Charging 148 bits on each such path separately is unnecessary.

## Retaining a coarser earlier partition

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
still due. This is the remaining comparison for that fixed partition. It keeps
the full dependence of the observations on the request.

## What a change of mask law can prove

Fix a bounded score z(a) in [0,1]. Given a table of n entries sampled
independently from the true first-half mask law Pₐ, let W be any
alternative law on the entire table. Entries under W may be dependent.
Write K = KL(W ‖ Pₐⁿ). A comparison used to infer E z > u is

    log(1+b) E_W ∑ᵢ z(aᵢ) − K > n log(1+bu)                 (6)

for some b > 0. [Entropy.mask_entropy_bound and mask_entropy_iff](../EntropyLaw.lean)
prove that some n, W and b meet (6) **if and only if E z > u**,
for u ≥ 0. If E z ≤ u, the product of (1+bz)/(1+bu) has expectation
at most one under the true law. Apply the finite log inequality under
W and use (1+b)^z ≤ 1+bz. Conversely, take n = 1, the original law
and sufficiently small b. This removes any need to optimize over
correlated table laws to decide feasibility at a fixed score. A tilt
can still make an estimate easier to prove.

For example take the [paired maximum obstruction](fractional.md).
Group by that statistic, and let zᵢ be the positive part of the
class-average linear saving before revealing the remaining images.
The upper bound .023239 for arbitrary weights on these classes with
eleven groups omitted is an upper bound on E z. Even allowing a
loss of 65,536 on a setup exception of mass 2⁻¹⁴⁸ adds less than the
gap to .025. Apply (6) to the adjusted score min(1,zᵢ+65536·2⁻¹⁴⁸)
when that exception cap holds **within each class**. This precludes
rescuing the same class scores by changing their frequencies. It
leaves tests that use variation within classes open. In particular
a conditional exception cap averaged only over classes cannot be
carried through an arbitrary reweighting.

### Tilt comparisons on the response tables

On a finite table with selected fraction g and certified saving s,
bias the selected fraction to a, keeping both conditional empirical
laws fixed. The empirical saving is at least a·s/g outside the same setup
exception, since the unselected entries have weight zero. This calculation compares changes **from the
empirical law**. It does not compare the seeded law to the original
uniform law. The latter step requires information about unsampled
masks.

For u = .025 and y = a·s/g > u, maximizing
y log(1+b) − log(1+bu) gives b = (y−u)/(u(1−y)) when y < 1.
Subtract the binary divergence of a from g. Thus the net allowance in
bits per entry is d₂(y ‖ u) − d₂(a ‖ g). The entries below are rounded
down in millionths. They use seed 7142, with N = 2¹⁸ except for the
.02525 row at 2²⁰. The last row uses the seeded point.

| s | a = g | 1.25g | 1.5g | a = 1 |
| ---: | ---: | ---: | ---: | ---: |
| .037 | 3721 | 4353 | −3571 | −2261577 |
| .030 | 696 | −2356 | −14516 | −2461344 |
| .0255 | 7 | −2968 | −11561 | −2792864 |
| .02525 | 1 | −3086 | −11823 | −2802898 |
| .050 | 14399 | 23199 | 24499 | −1837907 |

[The integer and rational check](entropy_measure.py) brackets log x
by extracting a power of two, using the first 16 odd powers of
z = (x−1)/(x+1) on [1,2] and bounding the remainder by
2 z³³/(33(1−z²)). Conditioning on selection alone fails this
comparison at the listed credits. A mild tilt can improve the
margin when s is already high. These signs say nothing about
nonexistence of better tests.

The reduced check exhausts 19,683 mask products. It also enumerates
all 307 affine supports on four binary readings. In 242 of 612
nonempty-support cost comparisons, conditioning uniformly on positive
deficit is strictly more expensive than tilting by the deficit itself.
All 921 conditional quantile tests agree with minimizing the support
maximum. In 294 tests the lower tail has an atom exactly at the budget.

## Rank deficiency on a stock affine slice

Start on the [54-block prefix](dense.md), with the proposal of
dense.fixture and zero endpoint. The first three trials pass.
The linear right inverse there leaves 38,400 independent uniform
field words. On the unrefined slice the mean overflow count exceeds
6/5, so the earlier test using weight one and marginal overflow
cannot cover this whole part. A stronger test may still cover it.

Use the [forced event](forced.md) E on 7,680 of those words. These
are precisely the 60 products for five rows of columns 272 to 367,
omitting plane 2. Each word must be in W, the 15 allowed values
spaced by 256 that give digit −8 outside plane 2. This forces 420
packed cells. The integer convolution lower bound gives, for every a,

    Mₓ(a) ≥ 70758844982301 / 70368744177664 > 1.

Thus Uₓ = 0 on E regardless of all remaining words. No converse
is claimed. In particular this is an event forcing a unit *grouped
price*, without any conclusion about true admission.

For the following four refinements order the 7,680 words by physical
address. Require word i to equal z_{i mod 5} + cᵢ, numbering from zero.
Only the last five offsets can be nonzero. This imposes 7,675 affine
constraints, leaving five uniform field variables and all other
30,720 words free. Every subset has identical rank across refinements
and each one-word marginal stays uniform. For q = 2³²−99 the exact
probability of E is the product of the five intersection counts
|W ∩ (W−cᵢ)| divided by q⁵.

| Last five offsets | Numerator | Consequence of E alone |
| --- | ---: | --- |
| 0, 0, 0, 0, 0 | 759375 | Above 2⁻¹⁴⁷, below B |
| 1792, 1792, 1792, 1792, 3584 | 4096 | Just above 2⁻¹⁴⁸ |
| 1792, 1792, 1792, 2816, 3584 | 2048 | Between 2⁻¹⁴⁹ and 2⁻¹⁴⁸ |
| 0, 0, 0, 0, 1 | 0 | Impossible |

If kept as single active, uncovered parts, the first two refinements
cannot earn any positive eligible u. For the second, the ratio to
the exception budget is (2³²/q)⁵, strictly between 1 and 1.000000116.
The count bound of 2δ does not decide this case. Equation (7) does.

The third gives a useful distinction.
Mix 99% of its law conditioned on E with 1% of its original law.
Convexity in the law bounds relative entropy by .99 · 149 = 147.51
bits. The mean U is at most .01 even if U = 1 everywhere off E.
Using the worst mean under a 148-bit tilt would therefore charge
at least .60. Yet E alone fits the exception budget. Whether the
*entire* low-saving event on this third part fits is unknown.
The last refinement excludes E, with no bound on other causes of
low saving. Ranks and marginals alone cannot distinguish the costs
of this common event.

[The replay](entropy_rank.py) lifts one point of each law and checks
the actual folds. The counts of matched cells are 420, 420, 420 and 419.
The distributional calculation uses the affine right inverse. Each exact refinement has prior probability
q⁻⁷⁶⁷⁵ < 2⁻²⁴⁵⁵⁹⁹ **conditional on the free slice**. These examples
do not provide a lower bound of concern for (4).

### What survives arbitrary further observations

On any preceding affine part, let r be the rank on these specified
readings. Choose r independent readings. Then P(E) ≤ (15/q)ʳ on
that part, valid also when r = 0. Rank six suffices to put this
event alone below δ. At rank five the first refinement attains the
upper bound. After any further adaptive partition the fraction of
children by original mass with conditional P(E) > δ is at most
(15/q)ʳ / δ by averaging. For r ≥ 11 that is below 2⁻¹⁶¹.
At r = 10 this estimate exceeds B. This calculation is for a fixed
event chosen before the further observations. It cannot be applied
to a data-dependent choice among many patterns for free.

## Remaining estimate

I recommend (8) when refinements are permitted. It avoids the
separate conditional tail requirement and brackets the best possible
certificate cost within .00015 bit. For a fixed earlier partition
the conditional quantile test remains available. The rank examples
explain why a uniform conditional claim on every refinement fails.
An affordable tilt on one specially conditioned leaf does not
decide either comparison under the original law.

The variational identities, table construction and transfers above
are checked in Lean. The physical estimates are written deductions
with integer checks. The seeded mask comparisons are empirical.
Neither an unrestricted field of Retained.Estimates nor any failure
of the original protocol follows. The retained L4 history, first
passing nonce weights and later estimates are unchanged.
