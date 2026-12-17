# Keeping the earlier compression products without forcing their inputs to zero

[Exact setup constraints](setup.md) · [Image rank](rank.md) · [Energy and selection](energy.md) · [Checks and limitations](review.md)

Private research record. The goal is to justify honest folding at the existing [73,231-byte fp32 dense profile for 30 variables](../refs.md). All tests below are analytical. No extra proof material, public randomness, rejection step or verifier check is proposed.

## What changed

The [previous construction](../law/rank.md) deliberately cleared groups of T1 coefficients at 41 setup slots so four formal B1 products would ignore variations there. It also solved for zero reduced B1 products. Here the initial setup is generated in full from an unedited test stream. Both F0 and F1 compression inputs are nonzero, the four reduced B1 products are nonzero and their full high halves are retained. Under sampled challenge masks the correction respects all 4,095 coefficients of the additional ordinary response product. It also handles both layers of binary compression.

The useful fact is that the earlier products can be preserved by changing several setup positions together. The [constructed example](construct.log) changes 14,717 field values on a single shared tape. It preserves S2, all 300 T2 images, the D2 opening images and the earlier compression products while changing B2. A [second implementation](verify.log) confirmed the same facts using integer polynomial products. The construction witnesses an available direction. It is never performed by the protocol.

## Conditional results

Use the one-group direct ideal experiment of the [source model](setup.md), with the fixed 56-entry root and zero earlier opening selectors. Condition on the listed earlier observations. Leave the five high A2 rows random off the earlier reads, and the lower tape uniform subject to the earlier observations. Do not condition on either the subsequent B2 results or a particular public seed. The rank check and conditional energy tests use the revealed data only.

* On every passing rank certificate the joint probability of losing the two B2 directions or full rank of the 96 A3 images is below $2^{-505}$. The 96 images contain 12,288 base-field outputs. The estimate includes the use of the **actual** B2 pair to assemble S3. No division by the probability of a selected response is used.
* With the [conditional energy calculation](energy.md), the following are lower bounds in the three development cases. The first two retain earlier challenge choices to compare the repeated and distinct rows. The third takes the L0, L1 and L2 masks from the unfiltered challenge stream. All use the same initial setup draw.

| Case | L3 selection, full image rank and $W\le 1.3$ billion | Same event and L4 nonce success |
|---|---:|---:|
| S2 rows 1 and 4 equal | 99.7196% | 99.5602% |
| One L1 sign changed | 99.7239% | 99.5645% |
| Sampled L0–L2 masks | 99.7125% | 99.5531% |

Here $W$ is the weighted energy of the unwrapped L3 response before splitting. The 1.3 billion threshold is used only to bound an event. The old comparison threshold of 1,122,345,803 also appears in the [score table](results.json). The new estimate at 1.3 billion uses a separate [combined calculation](next.json) for the low and high planes and the 96 images. No protocol cap was relaxed.

## Evidence outside the development examples

All eight [predeclared additional setup and mask draws](plan.md) passed the rank certificate on the first three proposals, one at each early level. For those eight sets of earlier observations, an [additional conditional calculation](additional.jsonl) gives lower bounds of 99.5183% to 99.5757% for the two nonce tests together with full rank and the raw cutoff. These numbers come from inequalities on the randomness left after each observation. They are not empirical success rates from eight L4 executions.

Eight successes in eight independent trials give only a 68.76% one-sided lower confidence limit at 95% confidence for the chance of passing the **rank test** in the fixed-root sampling experiment. The supplemental energy calculation was not the predeclared statistical endpoint. No bound for arbitrary witnesses follows from the sample.

## What remains

This removes the deliberately imposed coefficient zeros from the rank argument. Sparse support still matters. The six active root blocks avoid some setup intervals, and E0 and E1 vanish at the chosen selectors. We have no theorem that a general honest input, especially a dense or low-rank one, leaves the same correction spaces. We also lack a negligible averaged failure estimate, coverage of paths outside the sufficient test, and a proof covering all later levels.

A useful next calculation is to keep the root placement and randomize the earlier opening points. This activates D0, D1 and their H products while retaining the B0 separation. It isolates the next source of dependence before changing the root geometry.
