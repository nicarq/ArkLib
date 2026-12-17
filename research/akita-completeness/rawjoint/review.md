# Verification and scope

[Results](argument.md) · [distribution](raw.md) · [conditional example](selected.md) · [two-plane argument](joint.md)

## Research sources

The [first IACR Graphify search](graph.json) and [second search](tail-graph.json) use a common frozen snapshot. The three local PDF digests are checked against the returned metadata.

* [Akita, page 20](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=20) states the later-fold modeling issue. [Page 114](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=114) specifies a joint admission condition at each reachable history. [Public paper](https://eprint.iacr.org/2026/1983.pdf#page=114) and [frozen PDF](../refs/akita.pdf). The main estimates here average over histories for fixed inputs. Even a small average failure estimate would need a matching theorem statement or an additional argument to recover the stated pointwise premise.
* [LEASH, page 6](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=6) gives a folding norm result for independent uniform challenges from a different set. We keep Akita's truncated support distribution and shared masks. [Public paper](https://eprint.iacr.org/2026/2898.pdf#page=6) and [frozen PDF](2898.pdf).
* [Tensor Train Random Projections, page 12](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=12) motivates using a variance calculation. Its projection law differs, so all inclusion probabilities and variances are computed here. [Public paper](https://eprint.iacr.org/2026/2146.pdf#page=12) and [frozen PDF](2146.pdf).
* [DeVos on Kneser's addition theorem](https://arxiv.org/abs/1303.3539) supplies the sumset inequality for the signed shifts. [Veraar on lower bounds for centered random variables](https://arxiv.org/abs/0803.0727) covers the fourth-moment method for sign quadratics. The rational polynomial and its application are explicit in [the distribution note](raw.md#probabilities-and-first-success).

The [first request for Claude's input](question.txt) and [second request](inequality.txt) both pointed to the IACR skill with Graphify. Claude Fable 5.2 declined both, reporting its cryptanalysis safeguard in the [first reply](reply.txt) and [second reply](inequality-reply.txt). It supplied no mathematical feedback. The research notes and calculations are independent of those replies.

## Reproduction

From the ignored research folder run

    bash rawjoint/replay.sh

The recorded run has two parts, [the earlier replay](prior.log) and [the new calculation](local.log). To repeat the latter run

    bash rawjoint/replay.sh --local

This rebuilds and diffs seven JSON files. Nineteen new tests supplement 234 earlier tests. The numerical work uses exact integer counts, directed rational bounds and separate high-precision decimal comparisons.

* [Trace tests](test_trace.py) check hashes, support cylinders, doubled-frequency character bounds, the digit carry, packing groups, setup addresses, sums of squared deviations, small fourth moments and the probability conversion.
* [Fixed-prefix tests](test_realized.py) compare the full common-mask variance calculation with exhaustive enumeration on small rings and verify the identities and absence of rejection on three inputs from the existing packing replay.
* [Selected-tail tests](test_selected.py) check the packed integer recurrence against small enumeration, the projection inequality, the spectral estimates on reproducible examples, the six probability intervals and simultaneous digit implications. Example checks are diagnostics. The bounds use the integer counts.
* [Concentration tests](test_planes.py) check all 38 signed lines, the two-sided probability and the 11,850,000 boundary. They test the rotation chord at every possible count through gap 31 and recalculate 190 ten-row and 190 conditional cases with 66-digit decimal arithmetic. The decimal calculation shares some earlier inputs, including the Fourier error bounds. It independently recomputes the combination and transfer. The chord correction allows the sites in mixed pairs to vary with each rotation.
* [Lean 4.36](Raw.lean) checks 14 elementary implications, including the fourth-moment polynomial, the probability conversion, the digit identity, the derivative factor for the penalty and the conditional budget. The printed axiom lists are contained in propext, Classical.choice and Quot.sound. The setup distribution, concentration proof, admission model and executable counts remain written arguments with software checks. They have no end-to-end Lean proof.

The files in exploration are preliminary investigations. The replay uses none of them. The [pinned profile](../refs.md) gives the proof byte count. No new proof was serialized, and no protocol code, verifier, repository branch or remote was changed.
