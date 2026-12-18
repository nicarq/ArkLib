# L3 exhaustion bounds without a trace assumption

The [direct fp32 proof](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. The [previous result](../rotloss/README.md) left an unbounded trace event. The [new calculation](prices.md) gives explicit upper bounds for the joint event of reaching L3 and exhausting all 4,096 coefficient attempts there. The experiment uses the same verifier, attempt limits, setup addresses, oracle law and transcript. Fix the root and ordinary query before the ideal random draws.

| Inputs under the [300-image hypotheses](../unseen/argument.md#claim-and-scope) | Upper bound with all exceptional events included |
|---|---:|
| Periodic with active column residues contained in two adjacent positions modulo five, or the earlier repeated-band and two-type examples | **3.8279%** |
| Periodic with at least two distinct columns | **4.1659%** |
| All periodic inputs satisfying the rank and anchor conditions | **5.8427%** |

The periodic condition means that the root digit matrix repeats every five columns and every $p$ rows for $p=1,2,4,8$. Keep rank at least $\lceil p/2\rceil$ in each field factor and nonzero rows at 862, 864, 959 and 961. The repeated-band example allows any fixed ordinary query. The two-type example still assumes $E_0=0$. Use the best applicable row for a fixed input.

These conservative upper bounds do not estimate the actual failure rate. They exceed the 1% diagnostic. They do not cover arbitrary honest roots or settle L4 or end-to-end completeness.

## How to reach the tighter target

For the first row, [the second calculation](prices.md#scope-and-results) gives **0.9320%** plus the probability of reaching L2 with $P>20$. The [new score](spectrum.md#a-smaller-remaining-event) uses only the response and partial-opening digits of L1. A bound of 680 parts per million on that joint tail suffices. Alternatively an eighth moment at most $20^8$ on the L2 submeasure gives 0.9320% directly. Neither condition is proved.

This changes what remains to estimate. We can work with the L1 signs and opening point given the previous witness. The score no longer reads inner images or later compression quotients. The earlier witness still depends on setup and earlier selection. The next step is to estimate the autocorrelations of the sixteen low and middle response cells together with the partial openings under that law.

## Why the old trace event can be removed

* [The spectral bound](spectrum.md) sums the actual negacyclic autocorrelations before squaring. It dominates the cross terms. A convex upper comparison on small groups of uniform digits supplies eighth moments for the image contribution.
* [The rotation argument](periodic.md) lifts short quadratic identities to characteristic zero. The resulting divisibility test costs at most one assignment of 41 signs. For unequal columns, a separate determinant estimate and a weighted Hamming ball give six independent rotations except on a small event.
* [The price proof](prices.md) includes the mean shift in the opening correction. It bounds dependent terms with Hölder before averaging over nonce selection.

## Checks

Run **bash pairenergy/replay.sh** and **bash pairenergy/replay-cases.sh** from the archive root. The first checks [19 Lean lemmas](PairEnergy.lean) with [standard axioms](axioms.log), [the spectral and energy bounds](cell_moments.log), [the harmonic constants](periodic.log), [stress cases](stress.log) and 22,282,445 scalar inequalities across the [full](full.log) and [earlier-digit](front.log) price tables. The probability proof also uses written arguments and earlier calculations. It has no end-to-end Lean audit.

The second reconstructs [seven examples](cases.log) on a common tape. It checks 3,584 trace inequalities and compares the front computation with a direct signed sum at the layout boundaries. Changing the later images and the final block leaves the score unchanged. The seven scores rounded upward range from 16.320224 to 19.355873. These are deterministic examples. The separate and rank-56 examples are outside the probability result.

## IACR Graphify

Ten Graphify queries led to [nine selected passages](graph.json). Each PDF matched its indexed SHA-256. The following are method references. All numerical bounds above are specific to this calculation.

* [Akita](https://eprint.iacr.org/2026/1983), [indexed page 170](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=170). The model distinguishes the exact packed energy identity from coordinatewise cross-moment assumptions. We retain the two-channel Gram terms.
* [A Critique on Average-Case Noise Analysis](https://eprint.iacr.org/2025/1036), [indexed page 6](http://192.168.1.112:8765/v1/papers/2025/1036/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6). Proposition 4.4 treats powers of Gaussian polynomials. We use a convex upper comparison and compute shifted moments directly.
* [A note on short invertible ring elements](https://eprint.iacr.org/2019/1200), [indexed page 4](http://192.168.1.112:8765/v1/papers/2019/1200/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4). The algebraic norm approach suggested checking divisibility of a multiplication determinant. Our two-variable estimate uses the actual splitting and short coefficients.
* [New Solutions to Delsarte's Dual Linear Programs](https://eprint.iacr.org/2024/730), [indexed page 14](http://192.168.1.112:8765/v1/papers/2024/730/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=14). The packing argument suggested counting disjoint balls in the sign cube. The ten doubled signs require their own weighted count.
* [Decryption-Failure Rate with Multidimensional Lattice Decoders](https://eprint.iacr.org/2026/1924), [indexed page 14](http://192.168.1.112:8765/v1/papers/2026/1924/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=14). Its Gaussian limit assumes independent inputs. That limit would not justify replacing all reused rows at once.
* [Weight of Polynomial Products](https://eprint.iacr.org/2025/2180), [indexed page 3](http://192.168.1.112:8765/v1/papers/2025/2180/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=3). The treatment of covariance suggested keeping the cross terms when summing rotations.
* [Exact Error Analysis for Blind Rotation](https://eprint.iacr.org/2026/269), [indexed page 29](http://192.168.1.112:8765/v1/papers/2026/269/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=29). The decomposition-specific moment calculations motivated checking the actual balanced grid and carries.
* [LaBRADOR](https://eprint.iacr.org/2022/1341), [indexed page 16](http://192.168.1.112:8765/v1/papers/2022/1341/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=16). Its discussion of heuristic size estimates motivates isolating the probability of exhausting the existing attempts.
* [PikkuFold](https://eprint.iacr.org/2026/1809), [indexed page 37](http://192.168.1.112:8765/v1/papers/2026/1809/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=37). Its independent rejection sampler provided a comparison for what selection preserves. Our transfer uses the earlier first-passing calculation.

## Weighted assessment

I estimate **87/100**, up from [85/100](../rotloss/README.md#weighted-assessment). I assign 22/25 to recursive distribution for removing the two-residue restriction on the stated periodic class, and 12/15 to rejection for an explicit bound with no unresolved event. The other scores remain 8/10 for the target, 14/15 for one fold, 29/30 for setup reuse and 2/5 for end-to-end verification. This is a judgment about remaining work. The open arbitrary-input and L4 arguments can change it.
