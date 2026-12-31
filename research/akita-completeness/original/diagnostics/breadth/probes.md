# A sharp limit on admission tests that see only pass and fail

This resolves a choice between g01, g03, g12 and more complex tests
with the same access to the experiment. It applies at any rank.
It does **not** bound the actual probability of a low-admission history.

## Fixed output, at most n independent observations

For a fixed output let p be the probability of admission, including
the original support law. Consider a single nonnegative price, using
only independent pass bits at rate p and auxiliary independent coins.
It must work for all p and have expectation G(p) ≥ H(p) = (1−40p)₊.
It cannot inspect the masks or responses or use a different rule for
each p. Pad early stopping with unused bits and average out auxiliary
coins conditionally on the whole bit string. For some nonnegative w,

    G(p) = ∑ₛ w(s) p^j(s) (1−p)^(n−j(s)),

where j counts passes. No symmetry is needed. If 0≤u≤p≤1 then
u(1−p)≤p(1−u). Multiply termwise by the nonnegative common factors.

    (1−40u)(1−p)^n ≤ G(u)(1−p)^n ≤ G(p)(1−u)^n.

The private [probeFloor](Probes.lean) theorem checks this implication
for any finite weighted expansion with j≤n and the single coverage
hypothesis at u. It does not assume full rank, independence between
sites, or a normalized distribution of reached histories.

For p≥1/40, optimize over 0≤u≤1/40. The derivative of
(1−40u)/(1−u)^n has the sign of n−40−40(n−1)u. For positive n the
maximizer u is zero through n=40 and (n−40)/(40(n−1)) afterwards.
Calling the maximum C gives **G(p) ≥ C(1−p)^n**. The price paying C
only on all misses covers H everywhere by definition of C. It attains
this lower bound simultaneously at every p≥1/40. This optimality permits
prices above one and optimizes only on that side. A larger n can make
the all-miss rule expensive at low p. There is no claim of optimality for
the average over unknown histories.

## What this forces on the original histories

[probes.py](probes.py) computes the [table](probes.tsv) with fractions.
An exponent d means 2⁻ᵈ ≤ floor < 2¹⁻ᵈ. For n=4096, at p=1/40 the
floor lies between .00350 and .00351, whereas the true retry cost is
less than 2⁻¹⁴⁹ and H=0.

Even if the rule need only cover the entire grid of probabilities
with denominator 2^(12·129), use u=51929/2097152 on that grid.
For any 1/40≤t<1 and any grid p≤t, the lower bound is at least

    L(t) = (1−40u) ((1−t)/(1−u))^4096.

For p<u use H(p)≥H(u), and otherwise apply probeFloor. This remains
true when t is off the grid. The same holds for fewer observations
by padding to 4096. At t=1/40 the value still exceeds .00350.

Integrate on the actual [firstThree](../../OutputLaw.lean)
subprobability, keeping zero mass on failed early proposals. If this
rule alone is to meet [Retained.third_bound](../../RetainedBudget.lean)
at B=2.5792/2¹³⁶, the earlier mass of p≤t must be at most B/L(t).
Exact checks give these **necessary conditions for that proof method**.

| t | Required earlier mass |
| --- | ---: |
| 1/40 | < 2⁻¹²⁶ |
| 3/100 | < 2⁻⁹⁶ |

The 3% condition charges histories outside the shortfall region.
Whether the actual earlier mass is small enough remains unknown.
The grid contains all possible admission probabilities by
[bits, drawCount, masks](../../StockSampler.lean) and
[three](../../StockSource.lean). It may contain many others. A test
covering only realizable rates would require evidence on realizability
before applying this limitation at u.

This comparison removes any need to hunt for a better nonnegative
binary test at or above the cutoff under the stated access model.
Signed estimators, without-replacement sampling, response-aware
information, longer proof-side probes and joint continuation bounds
are outside the claim. No sampling or selection rule is changed and no
field of Retained.Estimates is discharged. The formula, optimization
and integration are written deductions. Only the finite sum inequality
is Lean-checked. Run `python3 -B probes.py` to reproduce the numbers.
