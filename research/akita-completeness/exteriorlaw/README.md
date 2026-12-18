# When all six L3 tests fail

The full completeness claim remains open at **73,231 bytes**. The main result here is a reason to study **two columns under the same draw**. Even exact one-column distributions conditional on the images can leave the answer on either side of the proposed 0.4% budget. A new reduction gives a numerical target for the average interaction of two distinct columns. It also isolates the earlier histories for which that calculation needs a separate bound.

## Which probability

Use the [fixed request, direct 30-variable fp32 experiment](../historymass/README.md#experiment), $q=2^{32}-99$. Fix the admitted root and ordinary query before sampling the shared ideal setup. Use the specified paged tape, fresh proposal draws, common opening point, actual carries, first successes, 4,096-attempt caps and original verifier. The analysis changes no protocol bytes. Write $R_i$ for reaching the search at level $i$. The quantity here is
$$
 B=\Pr[R_3,\ p_*=0].
$$
This is the probability of arriving at L3 with no certified pass floor. The prover can still succeed on those histories. In the [earlier sufficient budget](../historymass/README.md#what-remains), $B\le0.004$ would leave room for the L4 contribution if the separate raw tail were small enough. Neither target has been proved for arbitrary requests.

## What the numbers establish

| Scope | Conclusion about $B$ | What is still needed |
|---|---|---|
| [Specified periodic inputs and marked families](families.md#input-hypotheses), including examples at every rank 1 through 1,024 | Below **4.0002%** for one fixed choice of 126 images. Below **12.5002%** uniformly over allowed choices | Stronger joint estimates and extension beyond these hypotheses |
| [Local or global rank route without any marks credited](families.md#input-hypotheses) | Below **55.0002%** for the same fixed choice | Activity, tail span and the indicated rank or local tests are still required |
| [Any fixed input](pairs.md#an-integrated-target) | Below **0.4% if** two explicit inequalities hold, one on earlier histories and one on two-column dependence | Prove both in the honest experiment |
| [Six individual prefixes](pairs.md#reconstructions) | Conditional upper bounds before L2 between **1.3299% and 1.3734%**. All six meet the deterministic eligibility test for the pair calculation | These six prefixes on a common tape do not measure how often an honest run qualifies |

The family statements average over earlier setup and proposal draws. They do not assume arrival at L3. They address a different event from [exhausting L3](../localspan/README.md). The fixed choice is a proof device available where whole groups admit the stronger comparisons. The adaptive estimate covers even the event that some permitted choice fails all six at the same history.

## Why the six tests reduce to one

Use the [same designated images and increasing convex cover](../historymass/columns.md#separating-a-column-without-conditioning-on-its-other-entries) $F$ at all six centers. Here $m_j$ is the number of designated packed cells in column $j$. Replace their actual energies by $\mu=4816$ in the total to obtain $\bar E_j$. Define
$$
 A_{r,j}=\left\lceil(6-m_j)F\left(\frac{6\bar E_j-m_jr}{6-m_j}\right)\right\rceil,
 \qquad K_r=2064F(r).
$$
Since $0\le m_j<6$, every summand is nonincreasing in $r$ and $K_r$ is nondecreasing. Thus all six fail exactly when
$$
 \sum_j A_{51500,j} > K=2064\cdot807068878=1665790164192 .
$$
The [Lean comparison](ExteriorLaw.lean) treats monotonicity and the last test. The ceiling preserves order. This equivalence makes no claim that the six positive pass floors are interchangeable. Retain the strongest passing floor when charging later events. In [the family argument](families.md) and [the arbitrary-prefix calculation](pairs.md), $R=51500$ and $A_j=A_{R,j}$.

## Why further marginal calculations are insufficient

[Two finite models](obstruction.md) have identical T2 laws and identical conditional distributions for each column's non-image energy given **the entire T2 array**. Under one coupling, the probability that every choice fails all six exceeds **0.4410%**. Under the other, the probability that even one choice fails all six is below **0.0032%**. The models obey a common individual fourth-moment bound. They are distributions on relaxed variables. We have no proof that either comes from an honest mask vector. They separate the information supplied by the one-column estimates from the additional structure imposed by the prover.

The next proof should test the [ordered-pair expression](pairs.md#an-integrated-target) against the same support, sign and point randomness in both columns. A bound on its average suffices. Taking an absolute value before summing would discard cancellation. The other obligation is to control the probability of failing the pre-L2 moment and image test, especially for roots with repeated or inactive rows.

## Verification

Run `bash exteriorlaw/replay.sh --local` from the research archive with Python 3.10 or later, C++17, Lean 4.36 and built Mathlib. Omit `--local` to include the preceding chain. The [reconstruction](cases.sh) recomputes the inputs and earlier checks. [Integer comparisons](checks.py) test 9,541,233 cell inequalities, all 3,072 reconstructed column placements and the first-moment envelopes. The [18 Lean lemmas](ExteriorLaw.lean) include the finite covariance identity, variance decomposition, clipping, tail, Jensen and numerical implications. [Axiom output](axioms.log) covers the listed declarations. The physical layout, group comparisons, table generation and full probability argument remain written mathematics and executable checks outside Lean. There was no independent external review.

## IACR Graphify leads

The [search records](graph.json) pin the graph snapshot, queries, claim identifiers and PDF hashes. These papers suggested comparisons. Their sampling assumptions do not establish the missing Akita estimates.

* [Formally Verified Correctness Bounds for Lattice-Based Cryptography](https://eprint.iacr.org/2025/1562), [indexed page 2](http://192.168.1.112:8765/v1/papers/2025/1562/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=2). The single-entry reduction motivated bounding each column on the same bad event and keeping the transfer to selected nonces explicit.
* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 26](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=26). Lemma 5.3 uses a small projection guaranteed by dual distance. Here the group moment and pair identity use only the coordinates they need. No dual-distance property is assumed for the carried response.
* [Quadratic Extractors](https://eprint.iacr.org/2026/2775), [indexed page 26](http://192.168.1.112:8765/v1/papers/2026/2775/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=26). The rank combiner near Lemma 8.3 suggested checking the specific projection needed before a rank claim. Its separate seed cannot be assumed independent of a witness generated with the same setup.
* [On Phase Decompositions with Applications to Digit Decomposition](https://eprint.iacr.org/2026/537), [indexed page 14](http://192.168.1.112:8765/v1/papers/2026/537/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=14). The final carry conversion in the digit discussion is a warning against dropping the carry. The prefix bound retains the actual middle digit.
* [Sonata: Certifying Canonical Openings in High-Arity Lattice Folding](https://eprint.iacr.org/2026/2011), [indexed page 17](http://192.168.1.112:8765/v1/papers/2026/2011/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=17). Proposition 4.1 prices projection errors at fixed inputs. Here the separate group comparisons are applied before averaging over earlier histories. Fresh projections at successive folds would change the model.
