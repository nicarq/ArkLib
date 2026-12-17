# Weighted progress on the original proof size

My estimate is **60 of 100 weighted points**, with a judgment range of 55–65. This rates how much of the mathematical argument we have. It gives no probability of prover success and no estimate of time remaining. The target is an average over honest setup and draws for **every** admitted root and ordinary query fixed independently of setup on the [73,231-byte schedule](../refs/schedule-catalog.tsv#L94). The stronger claim conditional on every reached transcript would need a separate argument.

| Obligation | Weight | [Previous written assessment](../excess/progress.md) | Before this calculation | Now | Evidence and missing step |
|---|---:|---:|---:|---:|---|
| Target and exact schedule | 10 | 8 | 8 | 8 | [Corrected radices](../reference/README.md#correction-to-the-root-response) and the direct profile. Check the remaining admission and terminal rules against that profile. |
| One fold given its input | 15 | 13 | 14 | 14 | [Conditional digit and retry estimates](../harmonics/argument.md). Later estimates still need hypotheses on incoming witnesses. |
| Randomness after setup reuse and compression | 30 | 13 | 17 | 19 | [All images on three observations](../families/setup.md). The [new universal argument](argument.md) covers 108 of 300 images, including six additional blocks with three usable outputs apiece. The remaining 192 and the group laws need control. |
| Recursive witness distribution after selection | 25 | 10 | 13 | 13 | [Carry and middle-digit bounds](../digits/README.md) and [moment reduction](../families/argument.md) allow dependence. The two L3 scores and distribution after the first accepted L3 draw remain open. |
| Total honest abort probability | 15 | 3 | 4 | 4 | [Conditional retry estimates](../families/README.md) and a joint additive term. The frequency of the remaining large scores, L4 and terminal, tensor and proof-of-work contributions still prevent an overall number. |
| End-to-end verification | 5 | 2 | 2 | 2 | Local Lean proofs and reproducible checks cover parts of the argument. The full execution-to-bound proof remains open. |
| **Total** | **100** | **49** | **58** | **60** | **40 points remain.** |

This round earns two points for an arbitrary-input result where only a root-dependent test was available. The evidence for the other obligations is unchanged. The 108-image result and the gain of 18 images receive credit once, in the setup category.

**Largest remaining obligations.** Distribution after selection and randomness under setup reuse account for 23 of the 40 outstanding points. The next test is whether a similar count can work for the eight suffix-free Z1 blocks. Their source uses rounded responses, so the injective decoding of the nine T1 slices used here will need a replacement. The goal is to bound the chance that both L3 scores are high, then control the distribution reaching L4. The 1% L3 diagnostic alone cannot settle overall completeness.
