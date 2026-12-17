# Reproduction, evidence and scope

[Main result](argument.md) · [Placement count](activation.md) · [Rank argument](rank.md) · [Energy](energy.md)

## Reproduction

From the private research directory, use the following shell commands. Each creates a temporary directory here, writes there, and removes only its own scratch files on exit.

~~~sh
bash moving/replay.sh --local
bash moving/replay.sh --moments
bash moving/replay.sh --full
bash moving/replay.sh --original
~~~

* [Local replay](replay-local.log) verifies the frozen sources, two combinatorial calculations, seven automated tests, independently reconstructed early prefix, explicit perturbation, scalar corrections and 14 Lean lemmas. [Moment replay](replay-moments.log) regenerates the roots, masks, selectors and setup tapes from all 16 seeds, compares each numerical file by digest, checks all six fixed rows for affine relations and recomputes the L3–L4 bounds. Both commands ran successfully.
* The longer full command reruns the final solver on all 16 positive cases and both deliberately difficult cases. The original command applies the [saved reverse patch](initial.patch) in temporary storage and reruns the initial solver on the eight predeclared inputs. These two aggregate commands were provided for future checks. In this investigation those solver runs were executed in stages. The [intermediate patch](v2src.patch) and original patch were checked against their development sources.
* The [initial test](plan.md) passed fresh2, fresh4, fresh6 and fresh7. On the same seeds the second test also passed fresh0 and fresh5 after accounting for scalar support and allowing low B0 corrections. The last two placements needed the extra row mechanism. [fresh1](additional/fresh1.log) uses row 109 in group 6. [fresh3](additional/fresh3.log) preserves 2,048 more equations for row 74 in group 5. None of the original seed digests changed. The [four holdout cases](holdout.jsonl) used [frozen sources](freeze.sha256). The [two controls](controls.jsonl) reused the development label 0 setup and points.
* [Reconstruction](rebuild.log) directly evaluates the claim and its three partials with a second field implementation. A [constructed direction](construction.log) changes 2,177 field words while preserving earlier products, all 300 T2 images, the fixed Z2 rows and D2. It moves B2. The [direct scalar tests](correction_test.cpp) compare four shifts against ordinary polynomial arithmetic on real multipliers, including the released B0 slice, D1 support of size 510, reduced row 74 and ordinary A1 response.
* The setup count is independently checked against all 523,776 unordered two-block draws on each high row and a small exhaustive within-block model. The row activation calculation checks 791 choices, the full compatible pair histogram and the compatible triple count independently of the C++ histogram. The [probability tests](tests.py) use 85-digit decimal exponentials to check the rational upper bounds per example. The [moment log](moments.log) lists case, fresh images, raw mean and variance bounds, rejection in thousandths and success in millionths.
* [Lean 4.36.0](lean.log) checked finite statements on address bands, simple magnitude bounds, an inclusion-exclusion identity, unit multipliers, bit counts and final arithmetic. It used only standard axioms. The general combinatorial enumeration, conditional distribution proof, probability estimates and full protocol have no end-to-end Lean verification here. The degree and digit arguments are written proofs. No full prover run, certificate generation or upstream change was made.

## Sources and consultation

The [IACR record](paper.json) and two Graphify searches covered [Akita's placement and shared prefix](placements.json) and [rank on constrained columns](matrices.json). The local [paper](../refs/akita.pdf) matched the downloaded PDF with SHA-256 f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5. See [Akita, IACR 2026/1983](https://eprint.iacr.org/2026/1983), [public text](https://opencryptology.org/2026/1983/text), [shared setup, page 32](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=32) and [fold layout, equation (44), page 36](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=36). The analysis uses the earlier [opening conventions and implementation references](../selectors/openings.md). The new estimates are research calculations.

The [consultation request](question.txt) explicitly invited Claude Opus 5.5 at xhigh to use its IACR skill with Graphify. Its [reply](consult.json) reported using Graphify and suggested counting dual functionals through a projection, with a possible dimension penalty. The implementation here uses surjective projection and extends the count to disjoint binary planes and duplicated compression addresses. This consultation did not verify the resulting rank or probability claims.
