# Verification record

[Result](argument.md) · [derivation](rounding.md) · [controls](controls.md)

## Sources and scope

The [IACR Graphify result](graph.json) located the discussion of model-derived completeness on [page 114 of this Akita snapshot](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=114) and [public PDF](https://eprint.iacr.org/2026/1983.pdf#page=114). Its PDF digest matches the [saved paper](../refs/akita.pdf). The paper distinguishes proposed later-fold response bounds from proof of the actual distribution. The 850,000 split belongs to our analysis. The [source record](../refs.md) identifies the pinned implementation and the 73,231-byte profile. The sampler, setup, proof encoding and protocol parameters are untouched. No production execution, proof serialization or claim about an implementation's deterministic seed is included.

The two math consultations with Claude are retained as [rounding question](rounding.txt), [reply](rounding-reply.txt), [penalty question](penalty.txt) and [reply](penalty-reply.txt). Both prompts mentioned the IACR skill with Graphify. The first reported that its own graph lookup was blocked. This investigation used the recorded Graphify result directly. The sawtooth split and caution about dense inputs were useful. The unrestricted array suggestion was replaced with a packing-checked synthetic control and a separate honest-prefix construction. The suggested extra penalty refinement was unnecessary. The saved replies and the exploratory script in exploration are not proof inputs.

## Reproduction

From the private research directory run

    bash high/replay.sh

For only the current step, run

    bash high/replay.sh --local

The saved run consists of [the previous chain](prior.log) and [the local part](local.log). All four JSON outputs are recomputed and diffed. The saved prefix generator uses the original public packing code via the earlier Rust harness. The 13 current tests supplement 221 previous tests. They check the hash, all frequency pairs for one packing block, the grouped projection bound on small examples, numerical bounds with high-precision decimal comparisons, both directions of the high threshold and the ten-row risk addition. They also check an independent Python reconstruction, packing on Walsh inputs, exact marginal counts against a second implementation and brute enumeration of small sign paths. No random trials enter the results.

[High.lean](High.lean) checks eight finite implications including the penalty derivative identity, two cutoff implications, the sign excess bound and the combined budget. Lean 4.36 runs with warnings as errors. The printed dependencies are subsets of propext, Classical.choice and Quot.sound. The Fourier projection proof, the moment argument, the protocol-to-model comparison, the rank reductions and the interpretation of the replay are written mathematics and software checks. The end-to-end probability statement has not been formalized in Lean.

## Outstanding work

Estimate the joint distribution of raw and digit energy under the earlier shared setup, especially in the interval from 752.5 to 996 million. On the large-raw-energy part, retain the dependence of the two response planes and account for the space left by other terms. The two omitted row moments, L4 correlation condition on the 24.95-million route, coverage of general honest inputs and remaining folds are still open. A small average mass and a statement for every history answer different questions.
