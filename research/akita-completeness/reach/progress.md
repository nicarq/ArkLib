# How much of the fixed-size completeness argument is in place?

I estimate **about one third** of the work needed for a rigorous completeness argument at the [current parameters](../refs/schedule-catalog.tsv#L94). The weights below reflect which missing proofs could invalidate the approach. The point estimates are judgments. They measure neither acceptance probability nor time remaining.

| Question the final argument has to answer | Weight | Credit | What supports the credit | What still matters |
|---|---:|---:|---|---|
| What needs to hold for each honest request? | 10 | 8 | [Theorem 10.9](../refs/akita.txt#L4526) and the [ideal-prefix check](../independent/README.md) separate average exhaustion from uniform one-shot admission. | Finish checking the correspondence between the exact public admission rule, schedule and ideal experiment. |
| Can we control a given fold once its input law is known? | 15 | 11 | [Sampler and covariance calculation](../proof.md), [L4 retry estimate](../fullrank/retries.md), [integrated opening bound](Average.lean). | Prove the numerical inputs for every required response and sampler, including tails beyond the tested cases. |
| Does enough randomness survive compression and setup reuse for arbitrary inputs? | 30 | 6 | [Retained images](Retained.lean) and [packing](Packing.lean) turn specific rank and correction certificates into distribution statements. | Give a uniform-in-root upper bound on the mass of histories with too few usable directions, or cover them by a separate argument. |
| Can we propagate energy and the selected witness law through the hard folds? | 25 | 5 | [Exact first hit](../integrated/FirstSuccess.lean), [adaptive comparison](Selection.lean), [conditional moments](Quadratic.lean). | Bound the actual conditional digit tails or the accumulated comparison error for arbitrary dense and rank-deficient witnesses. |
| Can we bound the total abort probability, including the terminal step? | 15 | 2 | [Reach accounting](Reach.lean) and conditional L3/L4 bounds isolate the missing terms. | Sum proved costs at every response level, bound the terminal payload, and include the tensor and proof-of-work contributions in [equation (155)](../refs/akita.txt#L4541). |
| Is the proof checked against the entire chosen schedule? | 5 | 1 | [Machine-checked implications](axioms.log) and reproducible numerical checks cover individual steps. | Connect the actual schedule and witness laws to the hypotheses end to end. |
| **Total** | **100** | **33** | | |

The largest unresolved risk has 55 points across two rows. A sharper conditional constant by itself earns little credit there. For each fixed honest root, the next useful result is an upper bound on the joint probability of reaching the level and falling outside all covered observation classes. A small set of failing examples would not bound that mass, and neither would many passing examples.

This assessment uses the averaged target of Theorem 10.9. For the stronger uniform interpretation, the [exceptional L4 construction](../reachability/prefix.md) is a reason to revisit the target. The experiment allows a full-support ideal setup and uses a particular 1/40 benchmark. It does not demonstrate a failure rate in a concrete deployed system.
