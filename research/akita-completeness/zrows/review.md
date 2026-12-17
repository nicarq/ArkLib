# Verification and scope

Run from the private research folder

    bash zrows/replay.sh

The [replay](replay.log) regenerated the prior certificates and three local outputs byte for byte, including the [address count](rank.json), [corrected six-row result](repaired.json) and [eight-row estimates](bounds.json). It ran 182 earlier tests and [twelve new checks](test_edges.py). The latter include an independent enumeration of compatible low vertices for all single degeneracies, the sum and difference map modulo 16, small-field determinant tests, a negative control for interpolation cancellation and the earlier seed bound, and a second calculation of all 380 uniform exponents with 64-digit decimals. That calculation shares the earlier response moment inputs. The [search](search.py) used floating point to explore choices, while the reported bounds use outward rational arithmetic. In particular the search predates the seed correction.

[Edges.lean](Edges.lean) verifies the determinant identity on a common kernel, even shifts of a pair, a finite two-sample counting inequality, Cauchy–Schwarz with a density, summing a class bound and the deterministic budget implication. The Lean 4.36.0 checks report only subsets of propext, Classical.choice and Quot.sound. The rank and distribution proofs, all protocol correspondences and the final probability inequality remain written mathematics. They are subject to further review.

## Sources

The [IACR Graphify result](graph.json) points to [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983) with [snapshot evidence for challenge draws on page 33](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=33). The downloaded snapshot and the [saved PDF](../refs/akita.pdf) matched SHA-256 f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5. See [packing on page 23](../refs/akita.pdf#page=23), [the shared setup on page 32](../refs/akita.pdf#page=32), [response and partial construction on pages 41–44](../refs/akita.pdf#page=41), and [the planner model in Appendix K](../refs/akita.pdf#page=169). The [public text](https://opencryptology.org/2026/1983/text) and [pinned implementation sources](../refs.md) complete the source record. The eight-row calculation is a proposed extension to the analysis.

## Consultation and checks on conditioning

Three private prompts invited Claude Opus to use its own IACR skill with Graphify. The consultations are suggestions and challenges, without evidentiary weight.

* The [first response](mix-reply.txt) highlighted the per-frequency error floor. Its claim of invertibility of packing modulo 16 fails. The two-to-one pair map leaves 464 bits, sufficient for the argument.
* The [second](dual-reply.txt) identified the need to sum tile failures, use extension-field endpoints and address correlated pairs. We pay for all 2,048 tests on regular endpoints and use Hölder even with arbitrary pair dependence.
* The [third](check-reply.txt) highlighted that old moment estimates must be uniform in remaining factors. This led to the [row-8 correction](energy.md#a-correction-to-the-six-row-proof). The warning about using an endpoint selected from the same tape would be decisive in a different model. Here fresh ideal label draws enter before the changes of measure. The suggestion to charge the bottom failure at the amplified tilt would apply if the split happened inside the pair bound. We split before Hölder and charge the deterministic two-row maximum at the original tilt.

The work uses the existing setup and schedule. There were no changes to a prover, verifier, public repository or proof format.
