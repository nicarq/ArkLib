# Research sources and verification

[Summary](argument.md) · [Nonce law](joint.md) · [Rows 1 and 2](rows.md)

## Research sources

The local IACR skill with Graphify returned [results on admission](graph.json) and [results on projections](rowgraph.json) from snapshot f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b. The paper hashes match the saved metadata. The local evidence links require access to the private index.

* [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983). [Page 171, equation (340)](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=171) and [page 114](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=114) are the reference points for history-dependent admission. See the [frozen copy](../refs/akita.pdf#page=171). Bounding a joint mass averaged across setup and earlier coins on a restricted family leaves the general per-history requirement open.
* [Hachi, ePrint 2026/156](https://eprint.iacr.org/2026/156). [Page 23](http://192.168.1.112:8765/v1/papers/2026/156/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=23) and the [frozen copy](hachi.pdf#page=23) were checked for the extension-field comparison. The calculations use the Akita layout, sign law and nonce rule. No Hachi bound is transferred.

## Independent suggestions

The two mathematical questions [on shared signs](question.txt) and [on the endpoint](rowquestion.txt) invited use of the IACR skill with Graphify. The [first reply](opus.json) and [second reply](opusrows.json) used Claude Opus 5.5 with the command-line effort set to xhigh. One earlier Fable request preceding the model change yielded no mathematical answer. The second Opus session reported that its shell was unavailable. The paper checks above were performed separately.

The first suggestion was to account for rejected quadratic energy directly. The second proposed a smooth upper envelope whose Fourier coefficients have small absolute sum. The explicit six frequencies, approximating polynomials, rational error checks, sign pairing and prefix counts are worked out here. No model reply certifies the paper claims or the bounds. In particular a proposed worst-case vector outside the short-input constraints was not used.

## Reproduction

From the ignored research directory, run the complete chain or just this stage with the prior artifacts in place.

    bash coupling/replay.sh
    bash coupling/replay.sh --local

The [prior run](prior.log) checks the earlier pipeline through the raw two-plane calculation. The [new run](local.log) regenerates seven numerical records in memory and compares them with the saved JSON, then runs two test suites and the Lean checker. These runs cover 253 earlier tests plus 18 new tests. The directory named exploration contains preliminary logs and superseded estimates. The replay does not consume those files.

* [Ten joint checks](test_joint.py) include hashes, a separate Python packing replay against the Rust-based calculation, all 96 exceptional masks, the exact moment identities, independent small enumerations of shared signs, spectral calculations and the L4 arithmetic. The direct enumeration examples are diagnostics. The large projection counts use integer generating functions. The energy data for rejected masks include a formal digit split that is never used as a passing response.
* [Eight row checks](test_rows.py) cover layout indices, the span recurrence, affine intersections, all digit inequalities, Fourier constants, upper moment rounding, weighted coordinate selection, and 190 cases for each of the two integrated estimates. Decimal recomputation at 66 digits uses earlier response inputs and evaluates the new moment factors independently. In early testing the expected numerical agreement was tighter than the existing exponential helper's $2^{-72}$ rounding. The final check requires every sampled rational bound to be above its decimal value with a relative gap below $256/2^{72}$. The rational calculation itself was unchanged.
* [Lean 4.36](Coupling.lean) checks 14 supporting results. In particular AkitaCoupling.commonSigns proves the sum identity for a finite type, a bijection preserving the score and any Boolean pass predicate. AkitaCoupling.bothRejected characterizes simultaneous failure assuming the stated extrema. AkitaCoupling.sixBlock assumes the earlier trace, sign and reverse probability bounds. AkitaCoupling.highDespiteAdmission assumes the raw energy and triangle estimates. AkitaCoupling.rankBudget assumes the new affine energy bound and the weighted rank condition. The printed axiom sets are subsets of propext, Classical.choice and Quot.sound.

The executable counts, setup law, observation comparisons, Fourier estimates and filtered admission analysis remain written arguments supported by computational checks. The investigation does not deliver an end-to-end Lean completeness theorem. It does not construct a deterministic deployed seed, run a production prover or serialize a new proof. The byte count comes from the [unchanged profile](../refs.md). No tracked implementation, Git branch, remote or pull request was changed.
