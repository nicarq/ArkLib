# Evidence and replay

[Results](argument.md) · [Mathematical argument](projection.md) · [High projection](project.hpp) · [Low solver](rank.cpp)

## What ran

The initial [design](design.md) held the early inputs fixed except for the block labels. The new [sampling plan](fresh.md) fixed the solver, drew eight more inputs and kept every outcome. The [source hashes](frozen.sha256) cover both runs of the fresh cases.

| Record | Contents |
|---|---|
| [Baseline](baseline.log) and [original input hashes](input.sha256) | The old failure reproduced byte for byte |
| [Original series](results.jsonl) and [rank traces](cases/) | All eight offsets of the same signed root and early coins |
| [First four](first.jsonl), [last four](last.jsonl) and [fresh traces](fresh/) | One independent new seed per offset |
| [Compressed witnesses](certificates/) and [verification](checked.log) | Eight original right inverses and kernel vectors, direct polynomial checks and scalar ranks |
| [Full prefix check](independent.log) and [negative controls](negative.log) | A one-unit perturbation in the first original case and eight uncorrected comparisons |
| [Independent score replay](regenerated.jsonl) | Byte-identical JSON records on regeneration from the seeds |
| [Projection lemmas](lean.log) and [numerical lemmas](budget.log) | Eleven results, standard Lean axioms only |

From the private research directory run the following commands.

~~~sh
bash consecutive/replay.sh --local
bash consecutive/replay.sh --numbers
bash consecutive/replay.sh --verify
bash consecutive/replay.sh --full
~~~

The [local run](local.log) and [numbers run](numbers.log) completed successfully. The verification and full commands combine the separate verification and rank runs used during the investigation. The former checks the eight original high projections independently. The latter recomputes all sixteen high and low systems including the two fresh batches. These two longer entry points were not timed or rerun as standalone scripts. The first draft of the numerical replay named a directory after the fixed-table output file. Renaming that scratch directory resolved the write conflict. The rank runs were unaffected.

The [Python checker](witness.py) uses 96-bit coefficient spacing and integer polynomial multiplication in place of CRT elimination for every high witness in the original series. For the first original case it reconstructs the prefix twice with the [earlier independent reconstruction](../moving/rebuild.py), once on the unchanged tape and once after a constructed perturbation. The alternate tape is only a mathematical check of a direction in a conditional sample space. It does not appear in the statistical sample. Eight [automated tests](tests.py) cover address enumeration, the two seed series, certificates, low outputs, the analytical envelope, profile size, numerical replay and 85-digit decimal recomputation. The two arithmetic checks use the same input moment tables.

Lean verifies the address characterization, an abstract projection criterion, the adaptive cardinality identity, elementary group corrections and the rounded final inequalities. Connecting every concrete matrix and sampler to those statements remains a written argument with computational evidence. No full Akita prover proof was emitted and no public setup, proof field, verifier or protocol code changed. The proof size comes from the [existing catalog entry](../refs/schedule-catalog.tsv#L94).

## References and independent consultation

The IACR skill with Graphify returned [the shared-setup claim](shared.json) and a [broader search](projection.json). The [IACR download](paper.json) matched the local [PDF](../refs/akita.pdf) with SHA-256 f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5. I checked the matrix interpretation on [frozen page 32](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=32). See [Akita, IACR 2026/1983](https://eprint.iacr.org/2026/1983) and [public text](https://opencryptology.org/2026/1983/text). The correction and the numerical results are new work in these notes.

The [question](question.txt) explicitly invited Claude Opus 5.5 at xhigh to use its IACR skill with Graphify. Its [reply](consult.json) reported that the query found Akita but it could not inspect the claims or the local workflow instructions. It independently suggested the exact condition involving the image of the earlier map and emphasized the need to handle the whole view at a fixed observed value. I used this distinction in the Lean proof. The earlier reduced T1 constraint has width 2,048 here. The 128-word slots in the response concern a different map. Claude did not check the code or the numerical results.
