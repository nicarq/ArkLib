# L3 with repeated rows and nonperiodic columns

A root can have 1,024 active rows, just one independent setup image and no short column period. For the [two explicit placements](placement.md), the joint probability of **reaching L3 and exhausting all 4,096 coefficient proposals there** is at most **0.6058%** or **0.6514%**. The [direct fp32 proof](../refs/schedule-catalog.tsv#L94) remains **73,231 bytes**. This analysis keeps the original products, random tape, proposal caps, prover and verifier.

## Which roots are covered

Fix an admitted root and ordinary query before the [ideal shared setup and coins](../overlap/argument.md#statement-and-scope). Use the [corrected L0 response](../reference/README.md#correction-to-the-root-response). The $1024\times2560$ matrix of balanced root digits repeats every $p$ rows, for $p=1,2,4,8,16$. Every row is active. Require a nonzero column in 43–169 and require the last 1,152 columns to span the column image in each big field. Scalar repair means the same identities hold coefficientwise over the base field.

Choose any two distinct whole columns $A,B$ and put them at the indicated zeros and ones. A star is unrestricted subject to the hypotheses. Neither pattern admits a column period of 1 through 1,280.

| Sufficient root condition | Additional requirement | Joint L3 upper bound |
|---|---|---:|
| [Complete word](complete.txt) | $p\le8$ | **0.6058%** |
| [Partial word](partial.txt) with 400 stars | Scalar repair | **0.6514%** |
| [First quotient rank condition](products.md#which-rank-statements-suffice), no prescribed columns | Missed on passing prospective draws with mass at most $2^{-46}$ | **0.6058%** |
| [Four reduction rank conditions](products.md#which-rank-statements-suffice), no prescribed columns | Same allowance and scalar repair | **0.6514%** |

These are sufficient conditions for each fixed root. The placement test handles all possible nonzero differences between the two six-digit response vectors at once. A single mask determines whether those vectors can coincide, with all other masks fixed. The [examples](physical.log) include ranks one through sixteen. The [previous eleven-shift calculation](../eleven/README.md) still applies to its own patterns.

## How common are exceptions in a finite set of inputs?

At period sixteen fix all but **134,522** of the 16,777,216 words in the templates, using the [specified free positions](counting.md#removing-the-tests-on-the-fixed-exterior). For any choice of the fixed words, at most a fraction $2^{-713}$ of the assignments need to be excluded to obtain **0.6058%** simultaneously for all ordinary queries. The count includes failures of the activity and span tests. Over all period-sixteen tables the corresponding fraction is at most $2^{-75977}$.

This result measures sets of inputs. It makes no prediction about the distribution of witnesses in a particular application. A single fixed witness may lie in an exceptional set of any positive size.

## Why the proof size stays fixed

* [Use the first compression quotient](products.md#the-first-quotient). The existing slot 22 contains the high coefficients needed to mix a full output. Bounding the possible constraints on this product avoids assuming a fresh multiplier after the other observations.
* [Use all four reductions](products.md#all-four-reductions). When the first argument lacks rank, a different test can make the four reduced products uniform together before their bits are observed. Existing windows of 23 coordinates then suffice.
* [Retain crossing polynomials](counting.md#keep-the-first-complete-packet). Freeze only the lower digits already used by the previous response row. This cuts the general period-sixteen count from six variable lanes to four for simultaneous queries. A [separate opening calculation](counting.md#the-opening-rows) reduces the fixed-query count to one lane under the stated conditions on other templates.

The remaining problem is **worst-case honest completeness**. Unrestricted roots, the law after successful L3 nonce selection, its propagation into L4 and the concrete seeded setup are open. A joint failure bound at one stage gives neither the conditional failure rate among arrivals nor an end-to-end guarantee.

## Verification

Run `bash sidelaw/replay.sh` from the research archive. With `--local` it runs this directory's tests only. It needs Lean 4.36.0 and built Mathlib packages, Python 3.10 or newer and a C++17 compiler. Set `MATHLIB_PACKAGES` if required. The full script also runs the [predecessor replay](../eleven/replay.sh).

* [Twenty supporting Lean results](SideLaw.lean) cover field extension of the equations, extraction of a nonzero pure power, rank loss, a product of images, finite counting and arithmetic margins. [The axiom list](axioms.log) is checked on each run.
* [Two constructions of the rank equations](controls.log) agree in all ten tests. A [second solver](transpose.cpp) builds the transpose by dividing monomials and uses a different elimination order. [The reference checks](physical.cpp) reconstruct the digit layout of 18 explicit examples on one pinned mask tuple.
* [Exact probability budgets](cost.log) include all 255 nonempty patterns of factor support. The [table counts](counts.log) use both the physical slot order and the polynomial order.

The complete probabilistic argument, correspondence to the protocol and finite rank computations remain written mathematics and executable checks. The production ArkLib axiom audit covers its own library separately.

## IACR Graphify leads

The [local search record](graph.json) stores the queries, frozen page links, claim identifiers and PDF hashes. These papers suggested methods. The Akita estimates above require the specific calculations in this directory.

* [Fast Linear Codes over Large Fields](https://eprint.iacr.org/2026/2316) treats binary columns on [page 6](http://192.168.1.112:8765/v1/papers/2026/2316/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=6) and scalar extension on [page 4](http://192.168.1.112:8765/v1/papers/2026/2316/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=4). This suggested testing a single binary pattern by exact base-field elimination, then using a left inverse in both extensions.
* [Optimal Proximity Gaps for Subspace-Design Codes](https://eprint.iacr.org/2025/2054), [Lemma 4.1](http://192.168.1.112:8765/v1/papers/2025/2054/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=20), studies lists contained in low-dimensional spaces. We count projected rows through pivots in the actual nuisance space. We have no subspace-design premise for the witness.
* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [page 6](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=6), distinguishes a uniform output on a fixed nonzero input from stronger joint conditions. The reused tape here requires its own average over the original marginal.
* [PikkuFold](https://eprint.iacr.org/2026/1809), [page 26](http://192.168.1.112:8765/v1/papers/2026/1809/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=26), separates exceptional coordinate patterns when estimating a lower tail. Its example illustrates the risk in a uniform Gaussian approximation. Our finite classification concerns supports of compression functionals.
