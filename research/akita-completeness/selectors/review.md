# Replaying the nonzero-selector calculation

[Statement and scope](argument.md) · [Opening laws](openings.md) · [Rank](rank.md) · [Energy](energy.md)

## Reproduce the record

Run the following in the private research directory.

~~~sh
bash selectors/replay.sh --local
bash selectors/replay.sh --draws
~~~

The [script](replay.sh) with no option runs both stages. It requires the surrounding research records, Python 3.11 or newer, little-endian 32-bit and 64-bit integers, C++17 with 128-bit integers, and the [existing Lean and Mathlib environment](../lean-check.sh). The script builds in a temporary directory, checks output and cleans up. The [local log](replay-local.log) and [fresh-draw log](replay-draws.log) record the separate runs.

1. The [layout](history.hpp) and [independent reconstruction](reconstruct.py) use the same input data and different field and polynomial arithmetic. The first uses the symmetric basis and negacyclic operations. The second uses a quartic polynomial basis, scalar integer polynomial products with 96-bit spacing and independent unpacking. The [development record](reconstruction.log) includes the nonzero root value and tensor factor. The zero-point control reproduces the [old sampled moments](../denseb/refined2.json) byte for byte.
2. The [draw script](draws.py) expands the eight [saved seeds](draws.bin) in the [predeclared experiment](plan.md). It verifies the factor, rank, support and coefficient-table conditions. Its full outputs include [hashes and outcomes](samples/trials.jsonl), rank logs and moments. The setup and mask generators reuse the [prior tape](../denseb/tape.py) and [challenge sampler](../denseb/masks.py). The coordinates have a separate [domain](point.py). The energy bounds were exploratory. The nine histories do not estimate a universal success rate.
3. The [nine tests](tests.py) check setup addresses, the tensor product against explicit Boolean sums and vanishing factors, draw integrity, rank logs, the exact digit distribution, exponential rounding, schedule and size, the per-case arithmetic with 85-digit decimals and the common conditional budget. The direct catalog [row 94](../refs/schedule-catalog.tsv#L94) lists 73,231 bytes. This is a schedule check. There was no new serialized proof or production seed search.
4. The [eleven Lean lemmas](Opening.lean) cover the support indices, translation by a unit, the four-row union arithmetic, a rounding step, the positive-part inequality, the conditional square expansion and final budgets. The [axiom report](lean.log) lists only standard Lean axioms. The conditional expectation identity assumes a normalized finite law and a centered term. The final inequalities take their component bounds as hypotheses. The full protocol, early polynomial zero estimates, matrix computations and probabilistic argument are not fully formalized in Lean. There has been no independent human verification.

## Sources and consultation

I used the IACR skill with Graphify for [direct packing and tensor reduction](graph.json) and [partial openings](points.json). I downloaded the [IACR record](paper.json) PDF and compared its bytes with the [local copy](../refs/akita.pdf). Its SHA-256 is f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5. See [Akita, IACR 2026/1983](https://eprint.iacr.org/2026/1983) and the [public text](https://opencryptology.org/2026/1983/text). Graphify's frozen evidence includes [setup prefix reuse, page 32](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=32) and [the tensor factor, page 40](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=40). I checked the actual formulas on pages 40 to 43. The extra-row and joint energy estimates here are new arguments.

Both [requests](question.txt) to Claude Opus 5.5 at xhigh explicitly allowed the IACR skill with Graphify. Claude [declined the first algebra request](opus.json). On the [separate literature question](literature.txt) it [reported using Graphify](answer.json) and found the honest-abort reference in Theorem 10.9. Its distinction between joint and conditional failure was useful. Its statement that the tensor point alone determines the factor was too strong. Equation (54) also uses the row batch. The checks here use both points, with a zero-factor control for each. Claude did not verify the new rank proof or energy bound.
