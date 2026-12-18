# L3 exhaustion from the positions the prover reads

For the [direct 30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94) the proof stays at **73,231 bytes**. The new argument reaches examples at **every root rank from 1 to 1,024**. At rank one a single uniform polynomial determines all 1,024 root images, each equal to it or its negative. The placement of the signs matters. Constant rows and alternating signs fail this particular rank test.

## What is bounded

Fix an admitted root and ordinary query before sampling the [ideal shared setup, points and proposals](../overlap/argument.md#statement-and-scope). Let $J$ mean reaching L3 and $H$ mean exhausting all 4,096 L3 coefficient proposals. The table bounds $\Pr[J\land H]$. It leaves open the probability conditional on arrival, later failure including L4, and the law under concrete seed expansion.

Keep [root activity and tail span](proof.md#inputs). Use either the previous combined rank deficit at most 42 or the new [two local tests](proof.md#two-tests-in-place-of-global-rank). The latter concern the placement of image digits and the ability to correct the first compression products. They allow global rank as low as one.

In the 57 early rows numbered 0 and 4 through 59, mark row $r$ if some active root column $c$ satisfies $256r\le6c$ and $6c+5<256(r+1)$. This uses the input alone. The [one-mask estimate](../pairedlaw/witness.md#one-active-column-suffices) handles the chance that such a row vanishes.

| Input information | Upper bound | Previous half-output bound under the global hypothesis |
|---|---:|---:|
| All 57 marked | **0.8998%** | 0.9116% |
| At most one missing | 0.9232% | 0.9353% |
| At most two missing | **0.9567%** | 0.9691% |
| At most three missing | 1.0063% | 1.0192% |
| At least 24 marked among rows 33 through 59 | **3.6145%** | 3.6522% |
| No marks credited | 15.5290% | — |

The global hypothesis guarantees the 24 tail marks. The local tests alone need the last line unless marks are counted. All the [explicit examples](examples.md) have every mark. For three missing, [29,135 of 29,260 choices](ceilings.log) give a bound below 1%. This counts subsets of rows. It gives no frequency estimate for a population of witnesses.

## Where the change comes from

1. [Rank from digit placements](proof.md). Replace each projected digit slot by a formal symbol. A single algebraic assignment can certify a nonzero minor, even if no actual tape realizes that assignment. Then bound its vanishing probability on the true digit distribution.
2. [Opposite rows](signed.md). The digits of $Y$ completely determine the digits of $-Y$. A carry changes some of the latter in a different way from an ordinary increment. Two families of disjoint pairs of input words let us count along both directions without conditioning on a fictitious independent draw.
3. [Shared setup](proof.md#keeping-the-first-compression-products-fixed). Repeated images can cancel the effects of a setup change. A second construction needs at most 57 specified root rows for any single comparison.
4. [Full outputs](proof.md#using-all-128-coordinates). A sharper estimate for 32 addresses unused by the last compression gives a small enough space of constraints to price all 128 coordinates of each remaining image. This also improves the [previous result](../quotientmix/README.md) for its entire input class.

## Checks and scope

Run `bash localspan/replay.sh` in the research archive with Lean 4.36, built Mathlib packages, Python 3.10 or newer and a C++17 compiler. Set `MATHLIB_PACKAGES` to the package tree if needed. The `--local` option runs the new checks, including regeneration of the full price table and pinned examples, and skips the separate predecessor chain.

* [21 supporting Lean theorems](LocalSpan.lean) cover the finite slice count, degree accounting, cyclic factorization, determinants, carry steps, independence of directions and numerical margins. [Axiom output](axioms.log). The full probability reduction, digit placement and protocol composition remain written arguments with executable checks.
* [Exact arithmetic](limits.log), [disjoint digit pairs](signed.log), [formal ranks](patterns.log), [input families](families.log), [small finite controls](controls.log) and [eight reconstructions on the pinned tape](history.log) test different steps. The reconstructions check wiring and rank. They do not estimate a probability.
* [Repricing](ceilings.py) uses the earlier 11,122,725 price inequalities with the corrected coupled middle and high moments. No changes to the prover, verifier, setup, retry rule or transcript are needed.

The main unresolved cases include roots with arbitrary relations besides equalities and negations, placements where many late rows coincide, and failure of the tail span. Even a complete L3 estimate would leave the distribution after selection and the transfer into L4 to prove.

## Literature

The [IACR Graphify record](graph.json) stores queries, exact page links, claim identifiers and verified PDF digests. The following comparisons helped separate the algebraic test from the sampling law.

* [Locally Computable High Independence Hashing](https://eprint.iacr.org/2026/622), [Definition 4.1](http://192.168.1.112:8765/v1/papers/2026/622/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=10), and [Ramp hyper-invertible matrices](https://eprint.iacr.org/2023/1369), [Theorem 2](http://192.168.1.112:8765/v1/papers/2023/1369/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=12), suggest asking which small sets of coordinates determine independent images. Here it suffices to test specific regions of the layout over each extension field.
* [One-Share Everywhere-Short Secret Sharing](https://eprint.iacr.org/2026/2841), [Lemma 4](http://192.168.1.112:8765/v1/papers/2026/2841/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=10), uses unique neighbors to produce a full minor. Equal rows here can have no private coordinate. A matched pair of positions instead cancels the entire change in eight ordinary products.
* [Multiparty Computation with Minimal Overhead without Circuit Transformation](https://eprint.iacr.org/2026/2891), [Claim 1](http://192.168.1.112:8765/v1/papers/2026/2891/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=12), studies rank for random Toeplitz structure. The sampling assumptions differ here. We exploit the fixed stride 256 by a Vandermonde specialization.
* [A Survey of Interactive Verifiable Computing](https://eprint.iacr.org/2025/008), [section 4.4.1](http://192.168.1.112:8765/v1/papers/2025/008/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=14), describes ordinary uniform polynomial testing. The [paired count](signed.md) replaces its uniform-coordinate step.
* [Dwivedi and Grinberg on Hankel matrices](https://arxiv.org/abs/2109.05415) supply the exact rank count used for both levels of compression.
