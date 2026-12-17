# Reproduction and limits

The [ten-row argument](argument.md) is private mathematical research on a restricted family. No tracked implementation, setup, proof format, nonce parameters or verifier changed.

Run the full chain from the private research directory with

    bash row4/replay.sh

The saved run consists of the [prior chain](prior.log) followed by [local replay](local.log). The latter is also available with the flag --local. It regenerates the [address table](layout.json), [cyclic counts](windows.json) and [rational certificate](bounds.json) for exact comparison. Earlier exploratory scans in the exploration directory used different bounds. They are superseded by ten.py and are excluded from the result.

The prior 207 tests and the [14 additional tests](test_ten.py) passed. They check the scheduled subring stride, 24 lost-bit choices, small-field scale recovery, clipped triples, late and early sources, tile selection, cyclic counts against brute force at small size, a triangular affine example, projected packing, the uneven group weights and small-score inequalities. The [decimal calculation](decimal_bound.py) reproduces the uniform and charged bit floors in all 760 main band entries at 64-digit working precision. It shares some earlier input estimates and uses the same model. Agreement checks arithmetic, not the protocol interpretation.

Lean 4.36.0 checked [six finite statements](Four.lean) with warnings as errors. They concern recovery from two weights with nonzero scale, a fourth-power inequality under a normalized nonnegative finite mass, the small-score polynomial for $0\le x\le1$, a large-score price for $D\ge1$, an algebraic step in the exponential cap assuming the pointwise remainder inequality, and addition of four deterministic upper bounds. Only subsets of propext, Classical.choice and Quot.sound were reported. The full shared-tape proof, the probability comparisons and the Akita completeness goal have no end-to-end Lean verification here.

## Details needing independent scrutiny

1. The incoming L1 ordinary point must have independent uniform position and packing coordinates before applying acceptance gates. The direct ideal model supplies this in the argument. A fixed public seed or an adversarial choice of the request after seeing setup is outside scope.
2. The rank argument uses two different orders. In a lower pair, apply the rank test to actual tape leaves first. In an upper pair, first pass to independent reduced products. Projecting the big slots alone is insufficient. The unknown small components still contribute up to 256 dimensions through the pivots.
3. The common failure test for bottom axes must use translations that the earlier integrations fix. Removing the five varying contributions before defining its reference law is necessary. Early nonce selection is charged separately. Neither conditioning the challenge distribution on acceptance nor conditioning the setup on every answer would justify the same comparison.
4. The old statement that each physical lane pair has two weight-one entries does not apply to the residue layout here. Products over a complete row or half have the same totals. The new per-group error estimate always allows the largest weight. Earlier preliminary estimates with balanced groups are superseded.
5. The row-11 improvement uses all 256 fresh coordinates, so these numerical results do not extend automatically to the optional 240-coordinate generalization. The new argument also assumes the same 56-entry family as the preceding result. It does not resolve arbitrary or dense roots.

## Sources and consultation

The [IACR Graphify query](graph.json) identified [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983). Relevant evidence includes [the compression design on page 19](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=19) and [the shared setup on page 32](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=32). The snapshot and [saved PDF](../refs/akita.pdf) have SHA-256 f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5. Equations (43)–(46), (57) and (65)–(70) specify the products and partial layout. See the [public paper text](https://opencryptology.org/2026/1983/text) and the [pinned sources](../refs.md). The numerical improvements are private derivations.

All three [consultation](projections.txt) [requests](tilt.txt) [to Claude](fibers.txt) explicitly mentioned that its own IACR skill and Graphify were available. Claude proposed [separating the uniform contribution and the error](projections-reply.txt) and [checked two moment inequalities](tilt-reply.txt). The calculation uses the first idea, a separate split by the average score, and a recursive smaller-group estimate. Claude's service [declined the separate rank question](fibers-reply.txt). There is no claim of an independent review of the rank proof or of a separate Graphify run by Claude.
