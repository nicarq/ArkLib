# L3 exhaustion for nonperiodic root matrices

**The joint probability of reaching L3 and exhausting all 4,096 coefficient attempts is at most 0.6748%** for each fixed input in [the family](rows.md#family) and any fixed ordinary query in the [ideal shared setup experiment](../overlap/argument.md#statement-and-scope). The [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. The analysis leaves the prover, verifier, encoding, challenges, attempts and setup unchanged.

The earlier [periodic calculation](../shiftprice/README.md) exploited repeating images. Here the root can have independent changes in hundreds of rows. There are concrete families of matrices of **every rank from 181 through 1,024** in both field factors. They must satisfy the two structural conditions. Rank alone does not suffice for this proof.

## Why the new argument works

1. [Pair two masks](rows.md#early-rows). Fixing the signed and shifted sum leaves two low-slot equations that determine both masks. Counting the pairs avoids any assumption about mask independence after the response passes.
2. [Choose a different setup position for each late row](rows.md#late-rows). A matching survives deletion of the early pivots. A first singular minor determines one of the digit planes of 256 raw words. This gives the ten late products needed after fixing the early ones.
3. [Restore all eight ordinary compression products](products.md#eight-ordinary-b0-products). Eight auxiliary residues give enough independent lower digits. The opening product can change and still costs at most 511 field coordinates.
4. [Use three reduced products](products.md#three-reduced-b1-products). They limit the probability of a prescribed pattern on the binary slots. The argument treats both field factors together when required. This supplies four separate comparisons for the [remaining outputs](products.md#the-first-four-outputs-of-block-29).

The rows controlling the masks and those supplying independent setup images can be **disjoint**. In one [rank-385 construction](rows.md#two-constructions) 130,356 polynomial entries can take arbitrary values within the digit bound. The [reconstruction](history.log) checks one such instance as well as examples of ranks 181 and 1,024.

In [one example](copies.md) every setup image has a copy elsewhere. Restricting the observations in the rank proof to the positions actually read recovers 180 independent directions. This provides a second, local image condition for the same bound.

## Numerical calculation

Use the [mixed fourth-moment calculation](../shiftprice/joint.md) with early multiplicity three, eleven usable L1 blocks and the same widths and price table. For the middle powers use the individual modified products and the three common products as in the [early template calculation](../shiftprice/modes.md#groups-and-retained-masks). Each side uses each common product at most three times. The [late-row rank argument](rows.md#late-rows) gives the needed conditional projection, and the [mixed comparison](products.md#the-mixed-low-and-middle-moments) covers all 7,680 position and mask combinations. These comparisons can expose different parts of the same setup. The nonnegative bounds discard any unneeded restrictions before the corresponding averages.

Keep the [296-image groups](../response/prices.md#the-spanning-class). Price the four further images as **four singletons**. This changes the reciprocal and sixth moment of the centered sum while leaving the baseline 511,903,766,800 and the per-column fourth norm bounds unchanged. [The calculation](rejection.py) verifies the scalar table and recomputes the aggregate moments from this partition. The reciprocal fourth norm is at most 1.052659524.

[New exceptional events](errors.log) cost less than $2^{-30}$ after the selection factor 1.009, including the mask tests, both late-rank tests, the B0 and B1 ranks, and the final binary lists. The calculation also conservatively keeps the older mixed, clipped-cell, opening and rank reserves. The older disjoint-sign-ball allowance is unnecessary here.

| Contribution | Upper bound per trillion |
|---|---:|
| Fourth-power term | 6,601,427,106 |
| Reciprocal tail | 145,293,036 |
| Other exceptions and search remainder | 445,916 |
| Total using unrounded terms | 6,747,166,056 |

The [rounded cross-check](controls.log) gives **0.6833%**. It reuses the coarser fourth-moment and price ceilings in [the earlier control](../shiftprice/controls.py), replaces the reciprocal limit 1.051 by 1.053 and replaces the 131 ppm allowance by 147 ppm. Both calculations use the same probability argument and input estimates.

## Reproduction and limits

Run `bash freeimage/replay.sh` in the archive root. The replay checks [the placements](positions.log), [loss estimates](errors.log), [small examples and negative controls](controls.log), [11,122,725 numerical inequalities](rejection.log) and the [four reconstructions](history.log). The reconstructions check setup addresses, raw images, digit placement and the binary region on fixed inputs. They do not measure a rare event.

[Sixteen supporting Lean theorems](FreeImage.lean) compile with the [recorded standard axioms](axioms.log). They include the matching theorem, the one-entry determinant test and the equivalence of affine fibers. The full distribution proof and its link to the numerical verifier remain written mathematics. The ArkLib library validation runs separately from these private files.

The 1% threshold is an internal diagnostic. The probability conditional on reaching L3 could be higher. The proof assumes ideal draws and stops before L4. The original all-witness completeness question remains open.

My planning estimate is **89/100**. I raised recursive distribution to 23/25 from [22/25](../shiftprice/README.md#what-remains) for the nonperiodic extension. Other weights stay at 8/10 for the target, 14/15 for one fold, 29/30 for setup reuse, 13/15 for rejection and 2/5 for end-to-end verification. This judgment gives no probability or time estimate for the remaining work.

The next step is to narrow the visible set separately for each minor and character. The [local image test](copies.md) still collects 824 indices into a common set. An individual determinant can use far fewer. The separate mask condition and transport through the selected L3 draw also remain open.

## IACR Graphify

[Eight selected passages](graph.json) record the frozen snapshot, page links and verified PDF hashes. The following ideas guided the construction. The numerical result here requires its own argument.

* [Improved GGM Witness-Encryption Bypassing Rank Gap, Proposition G.1](https://eprint.iacr.org/2026/2995), [indexed page 49](http://192.168.1.112:8765/v1/papers/2026/2995/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=49). A distinguished minor controls rank through a leading term. Here a chosen diagonal entry gives an affine determinant after fixing its cofactor.
* [Multiparty Computation with Minimal Overhead without Circuit Transformation](https://eprint.iacr.org/2026/2891), [indexed page 12](http://192.168.1.112:8765/v1/papers/2026/2891/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=12). The Toeplitz calculation exposes columns as they introduce randomness. Here a new column need not contain a fresh word. A matching selects a native layer, and the other ten layers are counted.
* [Quadratic Extractors, Lemma 8.3](https://eprint.iacr.org/2026/2775), [indexed page 26](http://192.168.1.112:8765/v1/papers/2026/2775/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=26). The affine source case makes the rank condition important. Here exact fiber translations give the conditional comparison over the two field factors.
* [Formally Verified Correctness Bounds for Lattice-Based Cryptography](https://eprint.iacr.org/2025/1562), [indexed page 3](http://192.168.1.112:8765/v1/papers/2025/1562/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3). Its discussion of connecting a formal probability statement to external computation motivates keeping the Lean scope and the arithmetic replay explicit.
