# Original Akita response completeness

**Open for arbitrary inputs.** The target is [`Stock.Challenge`](Challenge.lean)
for the 73,231-byte fp32 row. Fix the input and query before drawing one shared
setup. Each of seven stages gets up to 4,096 attempts and uses its first passing
nonce. The bound concerns response exhaustion. The five source files and schedule
in [the comparison manifest](comparator.json) fix the experiment.

## What Lean proves

* [`Seven.failure_eq`](SevenLaw.lean) adds the seven reached exhaustion masses
  exactly. The target requires a single vector of upper bounds valid for every
  request. A different vector for each request would give a weaker claim.
* [`Retained.backward_eq`](LedgerLaw.lean) transports any later cost back to
  the reached witness with the original setup and points. A fresh passing
  proposal receives weight `W = ∑_{j<4096} (1-p)^j` at admission probability
  `p`. This includes the case `p = 0`.
* [`Retained.minimal`](RetainedLaw.lean) identifies the smallest additive loss
  for uniformly bounding continuations after capping the weight at `K`.
  Writing `R = (1-p)^4096`, the loss is `max(0, 1-R-Kp)`. Immediate exhaustion
  plus that loss costs `max(R, 1-Kp)`. A hard minimum admission threshold is
  unnecessary. [The survival proof](SurvivalLaw.lean) charges losses once for
  a fixed request. [The uniform budget](RetainedBudget.lean) also accounts
  for the losses in each later stage bound.

## Four estimates still needed

[`Retained.challenge_of_estimates`](RetainedBudget.lean) is **conditional**.
For every input and query it needs one predicate on the L4 history and all
four fields of `Retained.Estimates`. Put `u = 2^-136` and `e = 2^-149`.

| Field | Unnormalized expectation | Upper bound |
| --- | --- | --- |
| `third` | Three fresh passes, then `max(0, 1-40p₃)` | 2.5792 u |
| `fourth` | Reached through the capped L3 law, then `max(R₄, 1-K₄p₄)` | 72.5 u + e |
| `fifth` | Retained through L4, then `R₅` | 8 u |
| `terminal` | Retained through L5, then `R₆` | 20 u + e |

The L3 cap is 40. The L4 cap is 200 where the predicate holds and zero
elsewhere. Other stages keep their full weights. Removing histories with
`p₃ < 1/40` from the last three estimates would leave a gap. The retained
part of those histories still contributes to downstream exhaustion.

## Reproduce the checks

From this directory, choose a new output path for the Lean build. The full
check fetches pinned sources and audits transitive dependencies. It does
not require a proposed solution of the open statement.

```sh
python3 -I -B check.py /tmp/akita-original-check --all --jobs 6
python3 -I -B diagnostics/retained.py
```

The second command enumerates a reduced shared-setup experiment and checks
the arithmetic of the budget. It gives no estimate of the rare-event tail
in the full experiment.

## Where the L3 bound loses information

[One seven-block request](diagnostics/shared.md) rules out estimating L3
uniformly after fixing the entire tape by summing even the **exact**
single-coordinate overflow probabilities. At some reached L2 prefix
that clipped estimate costs more than 2⁻¹⁷ after averaging the fresh
L2 proposal with its pass indicator. The true shortfall is at most
this estimate. No lower bound on the true shortfall follows.

[Overflow.price_upper and Overflow.obstruction](OverflowLaw.lean) check
the comparison and the implication from a first-moment hypothesis. The
setup directions, coverage and scalar tails are written proofs with
[finite checks](diagnostics/shared.py). Run
`python3 -B diagnostics/shared.py --samples 2048` to include the
separate sampling experiment. A route using marginal tail bounds must
still average over the setup or exploit overlap between violations.

## What changes when all 300 images are uniform

[The 54-block example](diagnostics/dense.md) rules out one more shortcut.
Fixing certain linear observations through X₂ leaves **all 38,400 image
words jointly uniform**. Every L2 proposal passes. On this conditional
slice, even after averaging the remaining setup and all L2 masks, the
price from summing exact coordinate tails exceeds five times 2⁻¹²⁸.
This is a written proof with finite checks. The slice can be extremely
rare. It gives no lower bound on the true shortfall. In Lean,
[Overflow.uniform_obstruction](OverflowLaw.lean) checks the transfer
given the two set sizes and the selected overflow moment hypothesis.

**Recommendation.** Keep the [backward accounting](reachability.md).
For a fresh L3 mask, condition on the six response rows a. Before
averaging over a, cap the mean overflow count over the remaining rows
at one. [Overflow.grouped_price_bounds](OverflowLaw.lean) proves that
the resulting price lies between the true shortfall and the older
marginal price for every input. It handles repeated overflows on the
same proposal. The replay recorded 24,581 overflows on 2,269 rejected
proposals out of 4,096. The measured advantage of the response-first
order is experimental.

[Overflow.challenge_of_response](OverflowLaw.lean) checks the conditional
implication to the original statement. The missing L3 hypothesis is the
uniform fresh bound for this grouped price, or directly for the smaller
shortfall. No bound on the distribution of costly prefixes has been
proved. The L4–L6 hypotheses are unchanged.

```sh
python3 -B replay.py /tmp/akita-images --section uniform_images
python3 -B diagnostics/dense.py --samples 4096 --groups 512
```

## What the rank-one inputs rule out

* [Block 1022](universal/thirdfloor.md) gives a probability above 2⁻¹¹⁰
  for three exceedances. This disproves the proposed count budget. It
  leaves the admission probability open.
* [Block 315](universal/productfloor.md) defeats all eleven short-product
  estimates and the four-draw estimate, even after clipping. The same
  input forces the proposed capped joint moment above 2⁻⁶⁶. Its required
  upper bound is .739 · 2⁻¹³⁶. These lower bounds concern proof estimates.
* [The same input](universal/singlefloor.md) puts probability above 2⁻⁹⁹ on
  a specified column exceeding 72,000. It rules out the maximum test even
  in isolation, plus the weighted order-statistic and degree-40 estimates.
* [Three physical replays](diagnostics/physical.md) exhibit the distinction.
  Each has three exceedances and certified admission above .95. The actual
  shortfall is zero at each of these witnesses.

The counterexamples are written proofs with exact numerical checks.
[ThirdFloorLaw](ThirdFloorLaw.lean), [ProductFloorLaw](ProductFloorLaw.lean)
and [CoupledFloorLaw](CoupledFloorLaw.lean) verify the indicated transfers
in Lean under the stated event, moment and price hypotheses. They do not
yet derive the hypotheses from the input geometry. None of the four
estimates above is discharged by ruling out these sufficient conditions.

Reproduce these checks with the following commands. The physical replay
also needs a C++17 compiler with 128-bit integers.

```sh
python3 -B universal/thirdfloor.py
python3 -B universal/productfloor.py
python3 -B universal/singlefloor.py
python3 -B diagnostics/physical.py
```

[The comparison of all three approaches](reachability.md) explains why
the next calculation has to use the rejection contribution of the rest
of the columns before charging a sparse group.
