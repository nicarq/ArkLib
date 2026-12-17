# Checks and research inputs

Run from the private research folder

    bash nine/replay.sh

The [replay](replay.log) includes the 152 earlier tests and corresponding Lean checks, the earlier pinned Rust packing replay, exact regeneration of [the four-row certificate](bounds.json) and [reference tail](reference.json), [16 further tests](test_four.py) and [six Lean lemmas](Suffix.lean). Lean 4.36.0 reports only subsets of propext, Classical.choice and Quot.sound. The finite lemmas prove a centered collision identity, the finite absolute-sum bound and its fiber form given a collision bound, stability for bounded integrands, a ratio inverse over a field and arithmetic for the separate budget.

The decimal recomputation of 209 band exponents uses 64 digits and the earlier certified challenge moments. It checks the ring moments and assembly without rederiving those challenge moments. Small examples check leakage, collisions with nonlinear shifts, overlap, shared ratios and missing coordinate placement. The complete joint argument, the ideal randomness model and its relation to an implementation are not formalized in Lean. Passing this replay does not establish completeness.

The [IACR Graphify query](graph.json) located [Akita](https://eprint.iacr.org/2026/1983). The [local paper](../refs/akita.pdf) matches its recorded SHA-256. The proof uses the trace embedding on page 23, shared setup on page 32, binary maps on pages 35–36, partials on page 42 and the heuristic in Appendix K. The other search hits provide no claimed proof of this result. The pinned implementation paths are linked in the [main argument](argument.md).

Both private [first](suffix.txt) and [second](dependence.txt) questions invited Claude Opus to use its own IACR skill with Graphify. Both replies reported that it did not run the search. The [first answer](suffix-reply.txt) flagged a possible entropy loss if conditioning on the compressed output. The three face ratios only become jointly uniform after enlarging to all nonzero ratios, as the small example shows. The [second answer](dependence-reply.txt) emphasized fresh endpoints, seed leakage and shifts. For a linear hash, collision universality alone need not give uniform differences. Here one unit coefficient makes the difference map surjective. The numerical suggestions in the replies concerned all 256 inputs. The weaker 240-coordinate argument uses separate, recomputed constants.

No public implementation, proof artifact or protocol parameter changed. The research stays in the ignored directory.
