# When the early Akita response has enough independent rows

The [fixed-table argument](fixed.md) gives a **0.6058%** upper bound on reaching L3 and exhausting all 4,096 coefficient attempts for a new class of inputs with scalar repair. In a [specific example](fixed.md#a-fixed-table-where-every-column-separates-all-rows), every one of the 2,560 columns has 1,024 distinct nonzero entries. The previous proof needed two entries to agree throughout a part of the matrix.

A [separate count](counting.md) gives **0.6149%** for nearly all tables even with 1,073,473,766 entries fixed arbitrarily. This leaves the worst case open. The [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) still has **73,231 bytes**. All tests here are analytical. The prover, verifier, setup, witness, attempt count and transcript are unchanged.

## What the probability measures

Fix an admitted root and ordinary query before the [ideal shared setup and independent proposals](../overlap/argument.md#statement-and-scope). Let $J$ mean that the prover reaches L3 and $H$ that all 4,096 L3 coefficient attempts fail. The bounds are on $\Pr[J\land H]$. They give neither the conditional probability at L3 nor total rejection. L4, propagation through the selected L3 attempt and the concrete seeded implementation remain outside the result.

The [previous proof](../partialrank/README.md#statement) needed activity, sufficient rank, a tail span and an event $G$ concerning the first 60 rows of the next witness. The new arguments bound the cost of a passing L0 proposal that misses $G$, before any selection. The [existing allowance](../partialrank/bounds.py#L15) covers a cost up to $2^{-45}$. The [numerical replay](../partialrank/estimate.log) uses the same first-passing comparison and keeps the original constants.

| Input guarantee | Exception among coefficient tables | Upper bound on $\Pr[J\land H]$ for each covered input |
|---|---:|---:|
| [Five-mask test](fixed.md) with the old static assumptions and scalar repair | Applies to every input meeting the stated test | 0.6058% |
| Same test with the weaker CRT repair | Applies to every input meeting the stated test | 0.6149% |
| [268,058 free coordinates](counting.md#experiment-and-sets-of-coordinates) with any fixed exterior | $2^{-486}$ | 0.6149% |
| All $2^{30}$ coordinates free | $2^{-305000}$ | 0.6149% |
| All coordinates free, requiring full early rank on **every** passing L0 mask tuple | $2^{-174000}$ | 0.6149% |

The first two lines use a [34-by-5 binary matrix](fixed.md#a-small-binary-test) and two sums of five masks. The resulting early failure probability is below $2^{-93}$. The last three lines count exceptions in finite sets of inputs. The last line makes only the early rank guarantee simultaneous over the masks. These fractions say nothing about the frequency with which an application chooses an exceptional table.

## A full-rank input missed by the test

Put one entry equal to one in each position $(i,1410+i)$ and one more in $(0,45)$. All other digits are zero. A digit at plane $d$ is realized by the raw constant $128^d$. The two entries of row zero belong to different positions. The tail contains an identity matrix. All rows are active and column 45 is active. Every response column is zero or one mask, so the L0 response always passes.

Only response slots 270–275 and slots at or after 8,460 can be nonzero. In particular rows 11 through 26 vanish on every draw, contradicting the rank-32 requirement in [the early test](../partialrank/rows.md#what-is-needed-of-the-early-rows). Thus even full rank and scalar repair cannot force this proof condition. This example gives no lower bound on actual rejection. For inputs like this, the next calculation should charge the zero early products at their deterministic values and count only the remaining random products.

## Reproduction and scope of verification

Run `bash maskrank/replay.sh` from the archive root. It compiles [25 supporting Lean declarations](MaskRank.lean) with warnings as errors, compares [their axioms](axioms.log), repeats both [integer counts](count.log) and [controls](controls.log), reconstructs [three inputs on the fixed tape](history.log) and runs the previous L3 replay including 11,122,725 price inequalities. Set `MATHLIB_PACKAGES` to a built package directory for Lean 4.36 if needed.

Lean proves the finite-group concentration inequality, the lifting step for mask measurements, the two counts over mask tuples and selected arithmetic steps. The digit and projection arguments, identification of the protocol law and integration with the L3 proof are written arguments backed by executable checks. The tape tests check the geometry. They do not estimate rare probabilities.

## IACR Graphify

The [search record](graph.json) contains the queries, claim identifiers, snapshot, page links and matching PDF hashes for nine papers. Four ideas guided this calculation.

* [eVer, Section 1.1](https://eprint.iacr.org/2026/208), [indexed page 2](http://192.168.1.112:8765/v1/papers/2026/208/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=2). Its simultaneous substitution rule suggested testing the five variables together. Here the summaries need only identify a bad tuple after the diagonal is known.
* [Tight Constants in Talagrand's Boolean Convolution Inequality, Lemma 5.3](https://eprint.iacr.org/2026/2032), [indexed page 39](http://192.168.1.112:8765/v1/papers/2026/2032/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=39). Concentration of sums via a largest atom suggested pricing a prescribed response. The finite additive group argument here permits a different automorphism on every summand.
* [Fast Linear Codes over Large Fields, Theorem 3.3](https://eprint.iacr.org/2026/2316), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/2316/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). Its simultaneous estimate for several fields prompted the separate count over all masks and both factors.
* [Multi-Splitting Forking, Lemma 3.4](https://eprint.iacr.org/2025/2014), [indexed page 15](http://192.168.1.112:8765/v1/papers/2025/2014/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15). Keeping a shared input fixed suggested bounding exceptions separately for each fixed exterior.

The Akita bounds are derived in [the fixed-table proof](fixed.md) and [the counting proof](counting.md). These papers supply ideas only.
