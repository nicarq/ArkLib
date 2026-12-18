# L3 with repeated early responses

The [older four-product test](../partialrank/rows.md#what-is-needed-of-the-early-rows) asked for 32 independent early rows. The [low-digit alternative](../freerows/rank.md#common-hypotheses) needed 384 singleton columns and special local independence. Here we use **16 independent early rows for the compression estimate** and small groups for the response moments. The other early rows can repeat or satisfy linear relations. In one [rank-1,003 example](family.md) every column has 1,024 distinct nonzero entries and every root image is determined by the other 1,023. Only 16 of the 32 rows in the old test are distinct. Its joint L3 bound is **0.6149%**.

Fix an admitted input and an ordinary query before drawing the [ideal shared setup and proposals](../overlap/argument.md#statement-and-scope). Write $J$ for reaching L3 and $H$ for exhausting all 4,096 coefficient attempts there. We keep the direct fp32 [schedule of 73,231 bytes](../refs/schedule-catalog.tsv#L94). Every test below is for the probability argument. The prover and verifier perform no additional work and transmit no additional data.

## Which inputs are covered

Use the [activity, span and rank assumptions](../partialrank/rows.md#inputs-and-events) on the $1024\times2560$ root digit matrix $M$. Every row is active, at least one column from 43 through 169 is active, the last 1,152 columns span the column image in both CRT fields, and the sum of the two rank deficits is at most 42. Scalar repair means the same column identities hold coefficientwise with base-field scalars.

Use one prospective L0 mask tuple. On a response pass let $E$ be the first 60 rows of the next witness, each of length 256. All indices start at zero. The [three tests](rank.md#early-tests) ask about 16 specified rows, five layouts of 14 rows each, and four correction regions. Choose a row of this table in advance. The number in the last two columns is the bound $B$ for the indicated layout test.

| Repair available | Projection used | Maximum residual directions per region | All 14 independent | Independent within groups of 6, 6 and 2 |
|---|---|---:|---:|---:|
| Scalar | Halves | 16 | **0.6149%** | **0.6845%** |
| Scalar | Windows | 18 | **0.6514%** | **0.7233%** |
| CRT | Halves | 14 | **0.6149%** | **0.6845%** |
| CRT | Windows | 16 | **0.6514%** | **0.7233%** |

Independence within a group means full row rank in each CRT field. Dependencies between groups are allowed. A residual direction means one coordinate over a degree-1,024 field. The [correction calculation](rank.md#what-the-correction-costs) determines the count from $M$ and $E$ alone.

For the [panel construction](family.md) the table bounds $\Pr[J\land H]$ directly. More generally let $p$ be the probability that a **single** L0 proposal passes its response test and misses any required early test, before nonce selection. The same argument gives
$$
 \Pr[J\land H]\ \le\ B+1.009\,p .
$$
The first-passing comparison charges the missed event once. The contribution on good prefixes uses unnormalized restrictions throughout. If $p\le 2^{-45}$ the [exception allowance](rank.md#probability-calculation) already covers this term, so the displayed percentages apply unchanged.

## What the change buys

* For scalar repair, if every correction preserves the early rank, **any early rank up to 60** fits the window estimate. The other two tests still matter. With 42 or fewer independent early rows, even the half estimate fits.
* For general CRT repair, 42 early rows fit the window estimate at the maximum root deficit. Counting the top digit as one of five possibilities changes the margin from **−1,550 to +7,823 bits**. At 43 rows the same two-loss count still fails. A smaller local deficit or a different comparison can help.
* [Sixteen physical checks](history.log) reconstruct the L0 response and verify the required leading minors in both fields. They include five reordered cases with 45 to 57 independent early rows that miss the older criterion on every mask draw.
* The [actual correction reads](family.md#a-smaller-deficit-for-every-constructed-input) suffice for a stronger bound on all 440 generated inputs. Every one fits the half comparison, giving **0.6149%** or **0.6845%** according to the layout. The larger bounds remain useful when only the global deficit is available.

This is one joint probability in an ideal experiment. It leaves open arbitrary honest inputs, the distribution after successful L3 selection, L4, total completeness and the concrete seeded implementation. The earlier results still cover inputs with other structures, including the [identity example](../zerorows/README.md).

## Verification

Run `bash earlyspan/replay.sh` from the research archive. The script builds [20 supporting Lean declarations](EarlySpan.lean) with warnings as errors and checks [axioms](axioms.log). It compares [panel enumerations](family.log), [rank counts](rankcost.log), [probability bounds](prices.log) and [physical examples](history.log) with the recorded results, then replays the previous work through the 11,122,725 scalar price inequalities. Set `MATHLIB_PACKAGES` to an existing package directory built for Lean 4.36 if needed.

Lean proves the linear repair identity, mask recovery, invertibility of the scaled column map under its stated nonzero hypotheses, and several digit and counting facts. The link to the physical layout, the probability argument and the application to the protocol remain written proofs backed by checks.

## IACR Graphify

The [search record](graph.json) preserves six matches with their queries, identifiers, indexed snapshot, source pages and PDF hashes. Three ideas guided the proof.

* [Lattice Bingo](https://eprint.iacr.org/2026/2432) checks rank on the row sets required for decoding, as described on [page 15](http://192.168.1.112:8765/v1/papers/2026/2432/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15). Here we isolate the three different row tests used by the L3 calculation. Our rows share masks and setup.
* [Multilinear Schwartz-Zippel mod N](https://eprint.iacr.org/2022/458) highlights the role of a single affine variable in a uniqueness step on [page 33](http://192.168.1.112:8765/v1/papers/2022/458/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=33). Here only one low slot remains free in a leading minor. This avoids any degree assumption on carry digits as functions of the masks.
* [Hensel lifting for black-box algorithms](https://eprint.iacr.org/2026/137), [Proposition 2.3](http://192.168.1.112:8765/v1/papers/2026/137/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4), uses a rank test modulo a prime to lift to higher precision. For our single multiplier an explicit inverse modulo eight suffices.

These papers suggested proof strategies. The estimates here follow from the Akita-specific calculations and the cited earlier arguments in this archive.
