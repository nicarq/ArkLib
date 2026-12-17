# Eighteen more images for each honest input

The [new argument](argument.md) covers response blocks that reuse the same setup as the earlier folds. It brings the full plan from **108 to 126 of 300 T2 images** on the [73,231-byte direct profile](../refs/schedule-catalog.tsv#L94). This is an average over ideal setup and honest coins for **each** admitted root and ordinary query fixed independently of setup. It includes sparse, repeated and rank-deficient inputs.

| Event jointly with reaching L3 | Upper bound |
|---|---:|
| The 18 new images have total packed energy above 854,000 | $2^{-90}$ |
| The 126 designated images have total packed energy above 5,531,000 | $2^{-90}$ |
| The earlier 108 designated images have total packed energy above 4,899,000 | [Earlier result](../frequency/argument.md#energy), $2^{-192}$ |
| At least one of the designated image tests fails under the two price plans | $1.21\cdot10^{-8}$ |

The proof takes three images in each of blocks 0 and 3 and two in each of blocks 1, 2, 4, 5, 10 and 11. The mixed plan uses 112 images since it omits blocks 0–5. The selection is local to each block. All bounds include the first-passing comparison for the early coefficient draws. They give no joint independence across the 23 blocks, and no guarantee conditional on a particular successful transcript.

## Why the rounded response can be handled

The earlier [T1 proof](../frequency/argument.md) could recover complete raw slices from the digits it saw. A single rounded response can mix dozens of input rows. The key step here is to consider **several hypothetical draws on one fixed setup**. If too many draws landed on a short list of possible responses, suitably many of them would recover a pattern of unlikely earlier inputs. A test of one draw against all the others bounds the chance that the reconstruction fails. The argument uses only the low bits available at each position. The actual prover sends the same messages with the same parameters, retry limits and proof size.

The [rank argument](argument.md#lists-of-sources-compatible-with-a-rank-failure) bounds the size of that list by counting pairs of vectors under a bilinear map. The [multiple-draw argument](argument.md#repeated-draws-bound-one-proposal) converts the list size to an event probability. A [separate common-factor case](argument.md#two-images-or-a-common-factor) fills the gap between the one-image and all-rows estimates.

## Verification

Run the following from this research directory with Lean 4.36.0 and a populated ArkLib Mathlib cache.

~~~sh
bash foldlaw/replay.sh
~~~

* [Seven Lean lemmas](Response.lean) with [standard axioms](axioms.log) cover a two-factor alternative, the deletion count, cancellation, both linear tests for a collision and the averaging inequality. The hypotheses of these lemmas are explicit.
* [Coverage](coverage.py) checks each interval of scalar ranks and the integer budgets. [Controls](controls.py) reconstructs the layout from root indices and checks all 1,196,054 integer cases separately. It exhausts 511 small two-factor patterns. In a degree-two test all four matrices are singular after reduction to the residue field. Three recover every short input, while the repeated-row control has collisions. Increasing the target by one row per layout leaves gaps in the sufficient estimates.
* [Tails](tails.py) uses the [earlier integer and upward-rounded checks](../frequency/verify.py). See [the complete output](checks.log). The 1,196,054 cases concern parameter and rank combinations. They are not samples of honest executions.

The ring and packing instantiation, bilinear grid count, input reconstruction, list probabilities and full composition remain written arguments with component checks. The ArkLib library validation runs separately. These local research files are outside its build targets.

## Research sources

[Graphify search evidence](graph.json) records the queries, frozen snapshot, matched claim identifiers, exact PDF digests and pages. The pages below were read in the verified local PDFs. The indexed links use the private service.

* [Foundations of Data Availability Sampling](https://eprint.iacr.org/2023/1079), [indexed page 31](http://192.168.1.112:8765/v1/papers/2023/1079/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=31). The proof discussion suggested fixing earlier randomness and solving a linear system after several fresh challenges. Here we use the idea solely to bound an honest one-draw probability. The setup and frozen rows keep the same values in every hypothetical draw.
* [A Gaussian Leftover Hash Lemma for Modules over Number Fields](https://eprint.iacr.org/2025/1852), [indexed page 16](http://192.168.1.112:8765/v1/papers/2025/1852/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=16). Lemma 3.1 uses a small point mass to control a random matrix over a field. Our masks are ring elements. The low-bit test needs the prime above two and separate control of signs and supports.
* [The Geometry of Collusion Leakage in Inner-Product Functional Encryption](https://eprint.iacr.org/2026/2404), [indexed page 5](http://192.168.1.112:8765/v1/papers/2026/2404/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). Corollary 2.4 counts uniform affine fibers under linear observations. Here the digit map is nonlinear. We pay separately for missing digits and restrict the uniform-fiber calculation to linear observations.

The goal remains the [Akita completeness question](https://opencryptology.org/2026/1983/text). None of the related papers gives the claimed numerical bounds on this schedule.

## Weighted assessment

I estimate **62/100**, up from [60/100](../frequency/progress.md), using the same weights. This is a judgment about proof coverage. The two additional points are in randomness after setup reuse, now 21/30. Target and schedule remain 8/10, one fold 14/15, recursive distribution 13/25, overall abort 4/15 and end-to-end verification 2/5.

The full plan still has 174 images outside these guarantees. The remaining L3 score probability, response digits and partial openings, L4 selection and terminal costs prevent an overall success bound. The next useful test is to control how several remaining images contribute to the same energy column, where their shared setup matters most.
