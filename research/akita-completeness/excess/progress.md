# How much of Quang’s completeness question is resolved?

**About half.** The central estimate is **49 of 100 weighted points**, up from [33 on the earlier assessment](../reach/progress.md). A plausible judgment range is 45–55 points. The estimate measures how much of the proof is in place. It says nothing about prover success probability or time remaining.

The target is a rigorous completeness bound for **every admitted root and opening point fixed independently of setup**, averaging over the setup and honest history for that request as in [Akita, Theorem 10.9, equations (154)–(155)](../refs/akita.txt#L4526). We use the direct [30-variable fp32 profile](../refs/schedule-catalog.tsv#L94) at 73,231 bytes. No additional message, challenge or retry is allowed. The stronger assertion in [Appendix K, equation (340)](../refs/akita.txt#L10568) asks about every reachable transcript separately. This estimate is for the averaged route. Other schedules would need their own checks.

## Same weights as the earlier assessment

| Proof obligation | Weight | Earlier credit | Now | Evidence and remaining work |
|---|---:|---:|---:|---|
| Target and exact schedule | 10 | 8 | 8 | The [response radix correction](../reference/README.md#correction-to-the-root-response) matters. Earlier examples using base 128 for the first response remain excluded unless recomputed. Check all admission and terminal rules against the chosen schedule. |
| Bound one fold given the input | 15 | 11 | 13 | The [signed tail calculation](../columns/argument.md) gives a useful bound for uneven columns and the actual support sampler. Some later estimates still have hypotheses about the input law. |
| Randomness after setup reuse and compression | 30 | 6 | 13 | The [general estimate](../exterior/README.md) covers 90 of 300 T2 images and a separate root condition covers 240. The [shared-point argument](argument.md#the-shared-point) works on rank-deficient inputs. The general calculation still retains 210 images, with unknown joint tails. |
| Recursive witness distribution after selection | 25 | 5 | 10 | [Low and middle digit bounds](../digits/README.md) include carries under coverage tests. The [new reduction](separation.md) separates two L3 obligations. Uncovered low cells, middle and high energy, dependent coordinates and the actual L4 law after selection remain unresolved. |
| Total honest abort probability | 15 | 2 | 3 | A bound on L3 exhaustion now has a concrete residual event. There is still no numerical bound for that event on arbitrary roots or a complete L4, terminal, tensor and proof-of-work sum. |
| End-to-end verification | 5 | 1 | 2 | [Recomputed cases](../reference/recheck.tsv), [Lean checks](axioms.log) and [exact calculations](replay.log) validate components. The implication from actual protocol executions to all their hypotheses is unfinished. |
| **Total** | **100** | **33** | **49** | **51 weighted points remain.** |

The two central questions about retained randomness and recursive distributions account for **32 of the 51 remaining points**. Lowering a conditional error term further would earn little credit before those probabilities are controlled. Passing eleven histories is useful as a check on the calculation, with no credit as a distributional theorem.

## What would change the estimate?

For each honest request, bound the probability of reaching L3 with either the image or response score above its [separate limit](separation.md). Integrate over the original setup, preserve repeated addresses, and account for the actual first-passing nonce. If the separate estimates are too expensive, a sharper joint estimate can use the original column score directly. Next, show that the distribution selected at L3 satisfies the L4 and terminal requirements, and assemble the total in equation (155). These are the results needed before claiming the heuristic can be dropped at this size.
