# What a response-only test cannot remove

At the [original grouped target](../OverflowLaw.lean) the following
distinction matters. A test on the first six masks can remove the
marginal obstruction on [one physical output](balance.md). It cannot
remove arbitrary dependence on the earlier setup.

## Exact test and necessary mass

Write M(x,a) for the mean overflow count given the first six masks a.
For every subset A of a, [Overflow.saving_le](../OverflowLaw.lean)
bounds the test's probability minus its **sum of scalar joint tails**
by 1−Q. [Overflow.optimal_saving](../OverflowLaw.lean) attains equality
with the choice M(x,a) ≤ 1. [Overflow.zero_of_saving](../OverflowLaw.lean)
checks the 1/40 criterion. [Overflow.response_iff_gate](../OverflowLaw.lean)
proves equivalence of the original grouped estimate to existence of a
test, allowed to depend on x, whose capped price meets the same estimate.
Only the cost at X₃ changes representation. No proposal is discarded.
Use [Overflow.challenge_of_response](../OverflowLaw.lean) with the
unchanged retained L4, L5 and L6 hypotheses.

Conversely, if every M(x,a) is at least one, then the grouped price
equals one. [Overflow.response_forced and forced_mass](../OverflowLaw.lean)
show that the unnormalized mass of such outputs must be at most
2.5792 × 2⁻¹³⁶ for every request. If this happens at every passing L2
proposal after the earlier history is fixed, [Overflow.forced_prefix](../OverflowLaw.lean)
identifies the local cost with the entire L2 admission probability.

Here is a general way to detect such a history. Select any subset of
the image rows in each physical column. For each coordinate i let Yᵢ
be its contribution from the selected rows alone and put

    Lᵢ = 1 − max_{k ∈ ℤ} Pr[k ≤ Yᵢ < k+1024].

Every other row gives a shift independent of these masks at that
coordinate, even conditional on a. Thus M(x,a) ≥ ∑ᵢ Lᵢ for every a.
No independence between coordinates is used. A sum at least one forces
unit grouped price, independent of **all** six response rows. It says
nothing comparable about true rejection, which counts a proposal once.

## A partial setup observation suffices

Use the [same 54-block request and affine observations](dense.md) with
all 300 images initially uniform. The maximum L2 coefficient in absolute
value is bounded by 323 for every choice of L2 masks. All proposals pass.
Among columns j = 272,…,367 omit j ≡ 2 modulo 8. The remaining 84 columns
use five T₂ image cells each, at rows 6,…,10. These are 12 groups of
five products. In each of their 7,680 scalar field words require that
all digits except plane 2 equal −8. This leaves 15 legal values for the
remaining digit. The lowest eight-digit string lies 99 below the first
representative and an increment of 256 suffices. All other 240 products
remain jointly uniform. No opening, bit cell or response value needs
to be prescribed.

Each of the 420 selected cells now equals pack(−8,…,−8). For a fixed
rotation the five scalar laws coincide and use independent masks.
[The checker](forced.py) constructs a subdistribution from the first
three complete colex intervals using [the signed tap recurrence](dense_law.py).
It rounds down to units of 2⁻⁴⁸, convolves five copies, rounding down
after each multiplication, and subtracts the largest sliding window
of 1,024 integers from the total remaining mass. This bounds Lᵢ below
because the mass outside every fixed window is monotone in every
coefficient. Summing over 128 rotations gives the following lower
bounds per column. The last column describes this calculation only.

| Number of identical rows | Sum in units of 2⁻⁴⁸ | Columns to reach one |
| ---: | ---: | ---: |
| 3 | 12,138,912,450 | 23,188 |
| 4 | 422,059,971,877 | 667 |
| 5 | 3,369,468,808,681 | 84 |

The 84 columns give at least 70758844982301 / 70368744177664 > 1.005.
Thus the conditional grouped price equals one even averaged over the
remaining setup, all L2 attempts and endpoints. This rules out proving
the grouped estimate uniformly after these partial observations. It
does not rule out proving it conditional on earlier observations only.

Run `python3 -B diagnostics/forced.py`. Besides the exact arithmetic,
the checker uses the right inverse to realize one such history,
rechecks both prior digests, reads back all image words and compares
the 420 cells. The X₃ digest is
`37d4e73adc3658de86552e3b892b7be914672028f39a318ba8b1b2fdea085d1a`.
The geometry and arithmetic are written proofs with finite checks.
The Lean results are the general implications, without this instantiation.

On the earlier affine slice the specified observation has probability
(15/q)⁷⁶⁸⁰ < 2⁻²¹⁵⁰⁴⁰. It is far too small to contradict the budget.
The obstruction concerns conditioning. Bounding the mass of all
histories with large grouped shortfall under the original setup still
requires an argument uniform in the request.
