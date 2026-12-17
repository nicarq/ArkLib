# How often do the image bounds hold for every fixed honest root?

The [new counting argument](argument.md) raises the minimum from **90 to 108 of 300 T2 images** under the pinned [73,231-byte profile](../refs/schedule-catalog.tsv#L94). It applies to each admitted root and query fixed independently of setup, including repeated, sparse and rank-deficient inputs. It uses the same setup tape at repeated addresses. All probabilities include reaching L3 and average over the ideal setup and honest draws for that request.

| Bad event jointly with reaching L3 | Upper bound |
|---|---:|
| The local rank or activation exceptions for this selection | $2^{-285}$ |
| The combined packed energy on the designated 108 images exceeds 4,899,000 | $2^{-192}$ |
| Any designated cell exceeds 7,616 or a designated block misses its penalty allowance in either plan | $1.0001\cdot10^{-8}$ |

Use the ten images of each of blocks 12, 13 and 16–22, plus **three of ten** in each of blocks 23–28. In these six blocks earlier products can consume setup randomness. We bound how often those products fail to supply enough independent directions. A shift by 64 coefficients gives a sharper count when a bad output test uses only one factor of the small ring. When we can use a high setup row, a second estimate recovers randomness from the interior before seeing the earlier products.

A triple can depend on the earlier observations in its block. Uniformity holds on each block’s own good fibers in the one-proposal calculation. Each block has a separate exposure, and a zero source yields zero. We apply the first-passing comparison to probabilities of bad events. We do not assume simultaneous independence of all 108 images, or uniformity given a full successful transcript.

The [weighted assessment](progress.md) is 60/100. Both [remaining L3 scores](argument.md#image-price-tests) still contain the other 192 images and response costs. The [three dense examples](../families/README.md) go further on specific observations. Their conditional retry estimates have yet to be proved over arbitrary honest histories. The L4 and terminal distributions remain open. The protocol, prover, verifier and proof size are unchanged.

## Checks and limitations

From the research directory with a populated ArkLib cache, run the following.

~~~sh
bash frequency/check-lean.sh
python3 -B frequency/verify.py | diff -u frequency/checks.log -
~~~

[Ten Lean lemmas](Frequency.lean) passed with [standard axioms](axioms.log). They cover the packed-pair identity, disjoint shift and dimension step, integer rank inequalities, three-row count, multiplication of a conditional bound by an earlier mass, tilted tail comparison and cap sum. [The numerical checker](verify.py) enumerates the layout, both signs on all basis vectors, integer rank budgets and the two competing choices. It checks the exponent cutoffs, two implementations of the energy tails, the image penalties, and the combined estimate. The lines for rank minima give the conservative guarantee for each $d$ in increasing order from zero. They use the weaker summed bound (2).

The correspondence with protocol data, rank encoding, fiber and list arguments, and probability composition are mathematical arguments with checks on components. An end-to-end Lean proof remains open. The repository validation covers the ArkLib library separately.

## Sources found through IACR Graphify

The [retrieval record](graph.json) gives matched claims, queries, the frozen snapshot, PDF hashes and page links. The pages below were read from hash-checked PDFs. Indexed links need the local service.

* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 15](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=15). Lemma 3.5 uses scalar tests of a transposed linear map. We pull output tests back to a space of setup observations. Here the multipliers depend on earlier products.
* [Partial Derandomization for Leakage-Resilient Shamir's Secret Sharing over Composite Order Fields](https://eprint.iacr.org/2026/1475), [indexed page 17](http://192.168.1.112:8765/v1/papers/2026/1475/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=17). Its trace-coordinate matrix illustrates how surjectivity controls the distribution after linear observations. Our obstruction uses the same type of rank question with two ring sizes.
* [Multi-Instance Randomness Extraction and Security against Bounded-Storage Mass Surveillance](https://eprint.iacr.org/2023/409), [indexed page 5](http://192.168.1.112:8765/v1/papers/2023/409/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5). The discussion of correlated sources motivated selecting a subset and allowing its indices to vary. The paper’s independent seeds are unavailable for a reused setup. Our lists and shifts provide the needed counting argument.
* [Lova: Lattice-Based Folding Scheme from Unstructured Lattices](https://eprint.iacr.org/2024/1964), [indexed page 19](http://192.168.1.112:8765/v1/papers/2024/1964/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=19). Its probabilistic completeness discussion motivates checking a tail at a fixed proof size. Its challenge distribution cannot be substituted for these digits.

The [Akita target](https://opencryptology.org/2026/1983/text) is the honest-history question in Theorem 10.9 and Appendix K. None of the related papers supplies the numerical bounds above.
