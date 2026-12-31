# How much downstream success does a direct L3 bound preserve?

A uniform bound **E ≤ 2⁻²⁷⁵** on [actual L3 exhaustion](../../Challenge.lean)
suffices in place of the third hypothesis to prove the seven original
[allowances](../../RetainedBudget.lean), given the unchanged fourth,
fifth and terminal hypotheses. At 2⁻²⁷⁴ those scalar data alone no
longer imply the individual allowances for arbitrary bounded continuations.
The calculation uses the probability of failure after a retained L3 pass.
It needs no mixed moment with admission and keeps the cap at 40.

For a first estimate such as **E ≤ .99**, the same three hypotheses
give an all-stage success probability above .01 − 2⁻¹²² on every
request. If the .99 bound also covers the cap-40 bill, use
[Retained.once](../../SurvivalLaw.lean) directly to lose less than
2⁻¹²⁹ instead. This distinction applies to the [image estimate](b.md)
if the remaining response charge can be bounded. None of these
hypotheses has been established here. In particular later successes
cannot reduce the probability of already having stopped at L3.

## Which continuation is paid?

Fix a request. Integrate over the reached L3 subprobability μ,
including tape and points. Write p for its one-trial admission and set

    N = 4096,    R = (1−p)ᴺ,    S = 1−R,    k = min(S,40p).

Let T be the probability of exhaustion at a specified later stage
conditional on one fresh L3 pass at this state, or zero if p = 0.
Use the actual [trial](../../StockSampler.lean) at each later stage,
including the pool order, range, norm and terminal Rice checks.
The same argument works for T equal to the probability of any later
exhaustion. By [first-pass selection](../../OutputLaw.lean) and
[Retained.density_mul](../../RetainedLaw.lean), the relevant integrals are

    E = ∫ R dμ,     Y = ∫ S T dμ,     Z = ∫ k T dμ.

Y is the actual later probability. Z truncates the selection weight
only at L3 and then follows the full process. The [retained law](../../LedgerLaw.lean)
also truncates at L4. To bound Z for L5 or L6, use
`Retained.deviation` at L4 on the conditional probability of the
specified failure, then integrate. The L4 loss enters once. The L5
weight is full, so there is no loss there. For the union, add the
L4 failure to its loss and apply the same comparison to the disjoint
union of L5 and L6 failures. Their sum conditional on reaching L5
is at most one. This follows by first success or the telescoping
argument of [Seven.failure_eq](../../SevenLaw.lean).

Put u = 2⁻¹³⁶, ε = u/8192 and c = 72.5u + ε. The three later
hypotheses thus give the following upper bounds C on Z, in order.

| L4 | L5 | L6 | Any later exhaustion on one request |
| ---: | ---: | ---: | ---: |
| c | c + 8u | c + 20u + ε | c + 28u + ε |

The last column bounds one joint event. [Challenge](../../Challenge.lean)
requires separate uniform bounds since different requests may maximize
different stages.

## Tangent bound

For any 0 ≤ t ≤ (N−40)/(40(N−1)) define

    d = 1+(N−1)t,    α = N/(40d),    β = (1−t)^(1−N)/d − 1.

The range of t gives α ≥ 1. Convexity of (1−t)^(1−N) gives
(1−t)^(1−N) ≥ d and hence β ≥ 0. Convexity of R gives
(1+β)R ≥ 1−Np/d by taking the tangent at t. In particular
S ≤ α·40p + βR. Since S ≤ αS as well, multiply the smaller
bound by 0 ≤ T ≤ 1 and integrate to obtain

    Y ≤ α C + β E.

At t = 0 this gives 102.4 C. With the last column and the three
[early bounds](../../RetainedBudget.lean), 102.4 C + 3ε < 2⁻¹²².
Even E ≤ .01 permits a ratio above 102.4 − 2⁻¹¹⁰ in this comparison.
Place mass C/(40p) at p = 2⁻¹²⁸ with T = 1. This mass is below .01.
Take p = 1 and T = 0 elsewhere. The first two inclusion-exclusion
terms give S ≥ Np − binom(N,2)p², which proves the ratio.

For small E use a positive t. The [checker](f.py) prints upper bounds
in thousandths of u, rounded up. Here b = 2.6u + ε is the original L3
allowance. All later columns use the same C values as above.

| Upper bound on E | L4 / u | L5 / u | L6 / u | Any later / u |
| ---: | ---: | ---: | ---: | ---: |
| b | 1206.948 | 1321.011 | 1489.634 | 1600.603 |
| 2⁻¹⁶⁰ | 331.747 | 366.720 | 418.921 | 453.566 |
| 2⁻¹⁹² | 169.824 | 188.127 | 215.510 | 233.722 |
| 2⁻²²⁴ | 113.853 | 126.220 | 144.737 | 157.061 |
| 2⁻²⁵⁶ | 85.632 | 94.970 | 108.958 | 118.273 |
| 2⁻²⁷⁴ | 75.170 | 83.379 | 95.678 | 103.869 |
| 2⁻²⁷⁵ | 74.663 | 82.818 | 95.035 | 103.172 |

At E ≤ b the first three columns, b and the three early charges
sum to less than 2⁻¹²⁴. At E ≤ 2⁻²⁷⁵ each individual column fits
C + b, as required by the original allocation. For comparison,
covering the whole cap-40 bill by a constant times R uses the
[all-miss price](../breadth/probes.md) at t = (N−40)/(40(N−1)).
That direct test needs 2⁻²⁷⁷ among powers of two to fit b.
The gain comes from using the small paid integral Z as well as E.

## Sharpness of the scalar comparison

For each table entry with upper bound e on E, choose t just above
the root of
C(1−t)ᴺ = 40te. A law with mass C/(40t) at p = t and T = 1,
and the rest at p = 1 and T = 0, has Z = C and E ≤ e. At the exact
root the tangent bound is attained whenever this mass is at most
one and 40t ≤ S(t). Run `python3 -I -B f.py` with assertions enabled.
It uses a dyadic grid of step 2⁻⁴⁴ and checks both inequalities,
the E constraint and a gap below .00001u between this example and
the upper bound for every table entry. At 2⁻²⁷⁴ it checks that the
examples exceed each respective C + b.

These are separate examples for the two scalar constraints E and Z.
Their admissions lie on the L3 proposal grid. Neither their earlier
masses nor their continuations are claimed to arise in the stock
experiment. The [two actual setups](c.md) illustrate why a pointwise
credit from the L3 source alone needs care. The bounds above hold
at any residual rank and assume no independence of T and p.

The [conditional event abstract](https://arxiv.org/abs/2008.03588)
suggested bounding the conditional probability before averaging.
The local IACR search returned different sampling experiments.
No paper estimate enters this written calculation.
