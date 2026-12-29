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
