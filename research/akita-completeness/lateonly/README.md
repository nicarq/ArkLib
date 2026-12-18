# L3 with two late compression products

This calculation removes the requirement for a specified band of 16 independent early rows. There are two ways to do it, depending on how much of the opening can be preserved. For the [constructed inputs](panels.md) the **joint probability of reaching L3 and exhausting all 4,096 coefficient proposals is at most 0.7329%**, for every fixed ordinary query. Both previously tested sets of 16 rows have rank at most 13 on every passing L0 proposal in this family.

The proof stays at [73,231 bytes](../refs/schedule-catalog.tsv#L94). We use the original prover, setup addresses, retry rule, transcript and verifier. All rank tests and groupings are part of the analysis.

## Where the randomness comes from

* **Two late products alone.** The first five complete opening rows are known before observing any root images. Include them with the early response when determining the cost of correcting the shared setup. When the combined rank changes little across the target columns, just the last two compression products suffice. This route has no minimum rank requirement on either early compression band.
* **An additional product for costly openings.** If an output relation involves a late product, count it after fixing the early images. For a relation supported only on the chosen early product, count it before fixing those images. That second count can use the whole band. A combined rank of 17 over the two factors suffices with scalar repair, or 21 with general CRT repair. Neither test specifies which rows have to be independent.
* **Paired cells for the response moments.** The weakest layout test asks only that each of 35 specified pairs has rank two in both fields. Different pairs can be linearly dependent. Literal copies of independent rows admit a tighter calculation.

The two-product route has stronger requirements on the correction. The other route tolerates five extra unconstrained opening rows on the examples. Both use one shared tape.

## Scope and numbers

Fix an admitted input and an ordinary query independently of the [ideal shared setup and proposals](../overlap/argument.md#statement-and-scope). Assume [activity, tail span and total rank deficit at most 42](../partialrank/rows.md#inputs-and-events). Select a projection width and a moment test from the table before drawing coins. The [rank argument](argument.md) gives the other tests. Write $p$ for the probability on a single prospective L0 draw of a passing response that misses any required test. For arrival $J$ and exhaustion $H$, the bound is
$$
 \Pr[J\land H]\le B+1.009p.
$$
If $p\le 2^{-46}$, the numerical allowance already covers that exception, so $B$ alone applies. This holds on the constructed family.

| Moment test | $B$ for halves | $B$ for windows |
|---|---:|---:|
| 14 independent rows per layout | 0.6149% | 0.6514% |
| Independent representatives, at most two uses each | 0.6453% | 0.6828% |
| Independent representatives, at most three uses each | 0.6845% | 0.7233% |
| Independent representatives, at most four uses each | 0.7329% | 0.7732% |
| Rank two within each of the seven pairs | 0.9389% | 0.9859% |

For the representative tests, the two entries of each pair must have distinct labels. See [the exact calculation](costs.log). The earlier [grouped test](../earlyspan/rank.md#early-tests) also gives the third line when its hypotheses hold.

The [panel construction](panels.md) has 103,219,200 orders at each of 22 ranks. An exhaustive C++ enumeration and a Python assignment count agree on all four multiplicities. This counts structured input matrices. It gives no frequency for inputs chosen by an application. Six reconstructions reuse a fixed tape to check placement. The rejection bounds come from the probability argument.

The result leaves the all-input question open. In particular there can be zero pairs, low root rank or too many dimensions lost on a correction. The [earlier zero-row route](../zerorows/README.md) addresses some of those inputs. This calculation also leaves the distribution after a successful L3 draw, L4, total honest completeness and the concrete seeded implementation open.

## Reproduction

Run `bash lateonly/replay.sh` from the archive. The script checks [18 supporting Lean results](LateOnly.lean) and [their axioms](axioms.log), compares the two layout counts, checks the [rank inequalities](ranks.log), [opening determinant](opening.log), [prices](costs.log) and [physical examples](history.log), then replays the previous calculations through the 11,122,725 scalar inequalities. Use a built Lean 4.36 package directory via `MATHLIB_PACKAGES` if necessary.

The Lean results include a fiber cardinality argument, the cost of adding observations, the two rank thresholds and selected address and margin calculations. The full probabilistic reduction is a written argument with executable checks.

## IACR Graphify

The [search log](graph.json) records five matches with queries, claim identifiers, PDF hashes and page links on the same frozen index. Four papers also appeared in earlier searches. The new VSS reference helped distinguish which observations to fix in each part of the proof. Three passages influenced this argument.

* [Compact VSS and Efficient Homomorphic UC Commitments](https://eprint.iacr.org/2014/370), [Lemma 4 on page 10](http://192.168.1.112:8765/v1/papers/2014/370/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10), describes uniformity over matrices consistent with the current view. Here we distinguish the view before early images from the one after them.
* [Fast Linear Codes over Large Fields](https://eprint.iacr.org/2026/2316), [page 13](http://192.168.1.112:8765/v1/papers/2026/2316/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=13), tracks ranks of equations while enumerating supports. Here the support of a linear relation determines which products can still supply entropy.
* [Mutual Correlated Agreement and List-Decoding](https://eprint.iacr.org/2026/2617), [Lemma 10.4 on page 54](http://192.168.1.112:8765/v1/papers/2026/2617/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=54), studies shortening a code to a specified set of coordinates. We retain the unused addresses while counting the relations that vanish on them.

These are methodological references. The numerical constants and the applications to Akita are derived here and in the linked earlier proofs.
