# Weighted work toward arbitrary honest witnesses

**Current estimate 66/100. My uncertainty range is 60–72.** The reference is the [direct 73,231-byte fp32 schedule](../refs/schedule-catalog.tsv#L94) with fresh ideal draws at distinct addresses and actual reuse of shared setup words. The goal is a rigorous completeness budget for **every** admitted root and ordinary query fixed before setup. The schedule is unchanged. We still lack that proof.

I kept the [six weights](../frequency/progress.md) and re-evaluated how much each result discharges for a single arbitrary request. The [earlier 89/100 assessment](../freeimage/README.md#reproduction-and-limits) awarded nearly full credit for covering many input families, including nearly all assignments under particular counting measures. An honest fixed witness can be exceptional under all those measures. Three missing probability estimates carry much more weight than that assessment allowed. No previous proof was removed in this reassessment.

| Obligation | Weight | Earlier assessment | Before this pass, rescored | Now | Left | Reason |
|---|---:|---:|---:|---:|---:|---|
| Target and schedule | 10 | 8 | 8 | 8 | 2 | [Corrected radices](../reference/README.md#correction-to-the-root-response) and [reached loss](../reach/README.md#the-target) are explicit. Reconcile the remaining stage budgets with this profile. |
| One fold at a fixed input | 15 | 14 | 14 | 14 | 1 | Strong [fixed-input L4 bounds](orbit.md) and existing early-stage estimates. Check all remaining admission branches. |
| Shared setup and compression | 30 | 29 | 21 | 21 | 9 | [126 designated T2 images](../foldlaw/README.md) for arbitrary requests, and [stronger special cases](../sidelaw/README.md). A general bound on the remaining weighted setup cost is missing. |
| Recursive witness distribution after selection | 25 | 23 | 14 | 15 | 10 | [First-success transfer](selection.md) and [simultaneous setup control](adaptive.md) account for more dependence. Bound the raw high-cost event across arbitrary honest histories, including later folds. |
| Total honest abort | 15 | 13 | 5 | 6 | 9 | [Joint L3 and L4 bounds](prefix.md) with explicit input tests. Need the general residual probabilities and the L5, terminal, tensor, proof-of-work and other applicable charges on a single schedule. |
| End-to-end verification | 5 | 2 | 2 | 2 | 3 | [35 more Lean lemmas](axioms.log) plus exact checks. The connection from the complete prover law to the inequalities still needs verification. |
| **Total** | **100** | **89** | **64** | **66** | **34** | **28 of the remaining 34 points concern setup, recursion and the overall failure budget.** |

These points express a judgment about the mathematical obligations. They cannot be read as an acceptance probability, a completion forecast or a number of weeks. The difficulty is very high. Even the next decisive estimate may need a new argument.

## Next decisive checks

1. Bound the [unpaid L3 term](../slices/README.md#what-this-establishes) for a fixed arbitrary root, including deficient setup rank. A large set of good roots under counting measure still leaves this question open.
2. At the same histories, bound the [raw L3 draw cost](selection.md#what-to-measure) using the physical digit energy, actual partials and shared matrix images. The [cut bound](cut.md) permits high-energy inputs with useful correlations. The observed success event must stay inside the integral.
3. Apply the resulting selected distribution through L5 and the terminal checks, add all remaining honest abort terms and verify the full comparison. The [exceptional ideal prefix](../independent/README.md) is a reason to pursue the averaged theorem. Its conditional failure does not by itself determine the overall cost.
