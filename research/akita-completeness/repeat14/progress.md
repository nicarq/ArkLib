# Weighted roadmap for the fixed-size completeness proof

**Estimate 72/100. Plausible range 65–78.** This measures coverage of the mathematical obligations, with the six weights from the [last written assessment](../admissionlaw/progress.md). No score is a time estimate or a probability that honest proofs succeed. The target is the averaged honest law for each admitted request fixed independently of setup. The proof stays at 73,231 bytes.

| Obligation | Weight | Earlier | Now | Remaining | Evidence and gap |
|---|---:|---:|---:|---:|---|
| Exact target and size | 10 | 8 | 9 | 1 | [Terminal payload](../sharedtail/review.md) fits under stated input assumptions. Reconcile all remaining admission rules against the same profile. |
| One fold given the input | 15 | 14 | 14 | 1 | [Fixed-input L4 bound](../admissionlaw/orbit.md) and early retry estimates. Some legal-input branches remain. |
| Shared setup and compression | 30 | 21 | 23 | 7 | [140 designated images](../halfrows/README.md) for arbitrary requests, up from 126. The [repeated-image argument](README.md) extends one score comparison, with no extra points for individual input families. |
| Recursive witness distribution after selection | 25 | 15 | 17 | 8 | [Raw-law transport](../halfrows/transport.md) and [eight L4 images](../historymass/images.md) work under reuse. The remaining high-cost mass and the later selected distributions are open. |
| Total honest failure | 15 | 6 | 7 | 8 | [The shared trial estimate](../sharedtail/README.md) gives explicit costs, with an unpaid expectation. The L3–L4 joint law and the other stages still lack a summed budget. |
| End-to-end verification | 5 | 2 | 2 | 3 | Local Lean comparisons and replay checks cover parts of the argument. No full derivation from the sampler is checked. |
| **Total** | **100** | **66** | **72** | **28** | **23 of 28 points remain in setup, recursion and failure accounting.** |

## What would move this estimate

The priority is a bound uniform over the choice of honest input. [One sufficient target](../sharedtail/README.md#charging-the-average-instead) for the 0.004 L3 diagnostic is
$$
 \mathbb E[1_{R_2}(W-998772)_+]\le2995197.
$$
Here $W$ is the trial charge after the signed contributions of the 140 designated images. Keep the nonlinear prices and source costs and count the original mass of reaching L2. The block-14 upper tail cannot simply be subtracted from this expectation. A tail comparison at one threshold leaves the magnitude of the remaining charge unknown. The [70 conditional trials](../middlebound/README.md) also give no sampling law for this quantity.

For the [joint 1% L3–L4 diagnostic](../halfrows/transport.md#application-to-l3-and-l4), a separate sufficient target is $D_{\rm init}+X_{\rm init}\le0.003493047$. It includes the raw L3 success leading to an expensive L4 input. A result on L3 alone leaves selection bias in that successor. The final theorem also needs the subsequent folds and other abort contributions on the same schedule.
