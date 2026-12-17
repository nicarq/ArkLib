# Block 15 when later images are dependent

The [direct 30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94) still uses **73,231 bytes**. A single independent later image can suffice for all ten outputs of block 15, even with full rank on the six early digit positions. The result depends on how the image occurs across the eight compression products. It does not apply to every rank-one family.

## Result and assumptions

Use the [fixed admitted root and query, ideal paged setup and fresh draws](../fifteen/argument.md#result). The root and query are independent of the setup and coins. Choose the [anchor and strips](../planes/projection.md#experiment-and-notation) before sampling. Each strip contains portions of the same early image. The issue is that the setup was already used by eight compression products and one ordinary opening. The previous [independent-image argument](../planes/later.md) needed 24 independent later root images, or 16 with zero ordinary openings. The new argument can use dependent later rows in two ways.

1. [Remove combinations of the eight products](elimination.md). Eleven weighted digit equations recover a linear relation on the raw products, even when that relation fails on every individual digit. Track the subspace of relations so obtained. Take a union bound at the first failed step so that the same random image can be used several times.
2. [Use the carries](elimination.md#getting-another-direction-from-carries) when two nonzero rows are proportional with different magnitudes. Their raw relation leaves a second constraint on their digits. Unknown openings initially cost too much at doubling. After solving for pivot coordinates, a residual digit has only 22 possibilities there. The resulting counting bound works with one image and arbitrary fixed openings.

Each output then needs one of [three tests](head.md). If individual digits are covered, use a single address. If only raw products are covered, take three complete groups of eleven pieces. The first strip overlaps an earlier binary product. A separate estimate there uses five groups and two more pieces when the next early image is zero by support. It includes the cost of every possible binary pattern on the overlap.

Let $J$ denote reaching L3. Let $E_{136}$ count the energy of the 126 previously designated T2 images plus the ten block 15 images. The last column bounds the **joint** probability $\Pr[J\land E_{136}>5{,}958{,}000]$. These are upper bounds under the indicated sufficient tests, including first-passing selection. They give no bound by themselves on total honest rejection.

| Steps allowed in the test | Failure per indicated step | Joint energy tail |
|---|---:|---:|
| Whole images with one to three new directions per band | $<2^{-127}$ | $<2^{-89}$ |
| Also one CRT component with one direction | $<2^{-56}$ | $<2^{-52}$ |
| Whole images and carries at scale at least 4 | $<2^{-137}$ per carry | $<2^{-89}$ |
| Whole images and carries at scale at least 3 | $<2^{-84}$ per carry | $<2^{-80}$ |
| Whole images and carries at scale at least 2 | $<2^{-51}$ per carry | $<2^{-48}$ |
| Whole images and two independent copies per doubling step | $<2^{-139}$ per carry | $<2^{-89}$ |

Scale means the larger absolute integer in a reduced ratio. The [exact rational calculation](bounds.py) allows up to eight steps and ten output tests. It leaves the previous [L3 reduction](../fifteen/argument.md#result) intact. The general partition still contains 20 unknown block terms plus the response term and an allowance of 64 parts per million. The special partitions require their own hypotheses and still contain five block terms plus the response term and an allowance of 114 parts per million.

## Reproducing the examples

The [scalar checker](scalar.py) takes a list of column numbers, a matrix of 1,024 rows restricted to those columns, and the selected anchor column. It interprets matrix entries as constant polynomials and omitted columns as zero. It assumes that the caller has an admitted root. It tests the whole-image construction with one to three new directions, the two-value carry rule and the three output tests. The one-component extension and combinations across different bands in a single step are outside this checker. An open row means this sufficient test is inconclusive.

The two [constructed examples](examples.py) have 1,024 active rows, root rank seven, 58 distinct early bands, six occupied early slots with full local rank and no matching later address. They use anchor 38 and slots 228 through 233. All later images are multiples of the single random setup entry at 38. The masks come from the archived family with the sign in lane zero chosen to exercise all six digit planes. These are constructed proposals for checking identities. They give no estimate of how often the prover generates those histories.

* In the first example, the last of the eight rows is the sum of the first seven. The seven later directions span this relation. On [replay](history.log), every one of the 550 individual digit residual arrays was nonzero. The 50 weighted combinations all vanished. Nine rows use complete groups and one uses the boundary estimate with 6,400 binary bits.
* In the second, the later rows use multipliers one and eight. The seven raw directions alone leave all ten rows open. The carry rule adds the eighth direction and all ten pass. [The C++ check](history.cpp) recovered all 14,336 word occurrences including 12,642 with modular wrap. Many occurrences reuse the same word.
* [Other tests](scalar.log) cover ratios $2,-2,3/2,-3/2,-64/63$ and usable rows of ranks one, two and three. Replacing the later rows by identical copies or using the ratio $-1$ in the second pattern leaves all ten rows open. Neither example establishes an honest failure.

[Defect.lean](Defect.lean) contains 30 audited lemmas, including [the affine alphabet bound and signed digit count](Defect.lean#L265). The [axiom log](axioms.log) lists only standard axioms. The probability estimates and their protocol application remain written arguments with exact checks. There is no Lean theorem for the full result yet. The [finite checks](check.log) cover 1,428 small opening comparisons, 19,683 joint shift cases, 1,056 affine subspaces, 252 signed scale cases and all 40 strips.

Run at the fork root with the Lean 4.36.0 Mathlib cache present.

~~~sh
export MATHLIB_PACKAGES="$(git rev-parse --show-toplevel)/.lake/packages"
bash research/akita-completeness/defect/replay.sh
~~~

## Literature

The [IACR Graphify record](graph.json) contains the query, graph snapshot, claim ID and checked PDF hash for each entry. Indexed pages require the local library. The proofs above give the estimates used here.

* [Quadratic Extractors](https://eprint.iacr.org/2026/2775), [indexed page 26](http://192.168.1.112:8765/v1/papers/2026/2775/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=26). Definition 8.2 suggested tracking ranks of combinations. Its binary quadratic setting differs from our linear tests over a large odd field.
* [A Survey of Polynomial Multiplications for Lattice-Based Cryptosystems](https://eprint.iacr.org/2023/1962), [indexed page 30](http://192.168.1.112:8765/v1/papers/2023/1962/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=30). Section 5.5.2 describes the transpose of multiplication in a bilinear calculation. We use ordinary, unreduced polynomial products so the shared shift in the two observations is injective.
* [Universal Hashing Based on Field Multiplication and (Near-)MDS Matrices](https://eprint.iacr.org/2023/696), [indexed page 18](http://192.168.1.112:8765/v1/papers/2023/696/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=18). The authors test small matrix ranks explicitly. This suggested turning the sufficient conditions into a deterministic check on the root.
* [Rare-Event Decorrelation for Linear Tests of Low-Complexity Pseudorandom Functions](https://eprint.iacr.org/2026/2357), [indexed page 18](http://192.168.1.112:8765/v1/papers/2026/2357/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=18). The treatment of an exceptional invertibility event motivated keeping the probability estimates on the original setup. We charge the first failure in a fixed sequence.
* [On the Properties of HighBits and LowBits Functions and their Applications](https://eprint.iacr.org/2026/895), [indexed page 4](http://192.168.1.112:8765/v1/papers/2026/895/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4). Remark 2.2 highlights the importance of digit boundaries. Our calculation uses the actual centered radix-eight convention, including wrap.
* [Explicit Bounds on the Existence Probability of Random Multivariate Quadratic Systems over Finite Fields](https://eprint.iacr.org/2026/733), [indexed page 2](http://192.168.1.112:8765/v1/papers/2026/733/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=2). The random quadratic systems studied there have different dependencies. We cannot assume independent equations for different uses of the tape.

## Weighted assessment

My estimate is **67/100**, up from [66/100](../planes/README.md#weighted-assessment). I moved shared setup from 23 to 24 out of 30 because a single repeated image can now suffice in a class that defeated the previous rank tests. The other estimates remain 8/10 for the target, 14/15 for one fold, 15/25 for recursive distribution, 4/15 for total rejection and 2/5 for end-to-end verification. This score is a judgment about difficulty. It does not measure the share of witnesses covered.

The guarantee for every fixed honest root in the ideal experiment remains **126 images**. The new cases reach **136**. A concrete next test is the sign pair $X,-X$, where most digit pairs cancel and the present preimage estimate is too large. Constant later rows can also leave an uncovered direction. The residual L3 response, the remaining image terms, selection through L4 and total honest rejection are open.
