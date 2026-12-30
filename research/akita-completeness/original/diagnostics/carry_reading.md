# Methods screened for the L3 carry calculation

Targeted reading of 114 distinct ePrint PDFs, at the passages indexed
below. The last column records a decision or question for [(45)](mask_bands.md).
These are applications to consider, including reasons to reject analogies.
No result about Akita is assumed from a paper. The review covers selected
methods, including some related-work passages, rather than every argument
in each paper. The PDF page index starts at one.

I used the IACR library with 24 results per query. The selected set
has 45 Denseon hits and 89 Graphify hits, with 20 in both. Graphify
was used for discovery. I checked the source PDFs against the returned
SHA-256 digests and read the indexed passages from the extracted text.
For Graphify rows the page is the evidence page and the snapshot is
`eb35bcb9a32a60e63f04334d13165b98e56f0b1ccc560a5e6c7896dcb0132ab2`.
The library link for such a page is relative to the reader's
IACR_SEARCH_URL under `/v1/papers/{id}/pdf?snapshot={snapshot}#page={page}`.
The record links below are public. Check the digest if comparing a revision.

## Decisions

* Keep one low digit shared by both incident edges. The discussion of
  windows in 2026/537 and the carry variables in 2011/245 motivate this
  test. Neither the parallel implementation nor the cyclic input law is
  needed. Compare joint feasibility to three separate carry ranges.
* Use the identity coupling of the history and its observation. The
  conditional event in 2023/1478 and the coupling viewpoint in 2020/1187
  suggest verifying implications on the same history, including repeated
  positions. Feasibility counts alone give no distribution on histories.
* Keep the arithmetic integral through the price comparison. The methods
  in 2025/1562 and 2026/3104 motivate separating numerical certification
  from the mathematical assumptions on the distribution.

## Search log

- d0 proof systems lattice folding completeness norm bounds
- d1 correctness error probability overflow concentrated sums and coefficient rounding lattice encryption
- d2 carry propagation range constraints integer addition modular decomposition proofs arithmetic
- d3 variance concentration Fourier probability tails of random polynomials negacyclic convolutions
- d4 probabilistic program verification coupling exact distribution of sums random variables formal Lean
- d5 proof systems amortized small norm proofs bounded openings rejection sampling
- d6 correctness probability exact rounding dependent errors compression unbiased rounding
- d7 lattice proofs constraints short polynomials Euclidean norm decomposition range check
- g0 How are concentration inequalities used to prove honest prover completeness and norm bounds?
- g1 How do range proofs handle carries and digit decomposition of summed vectors?
- g2 How do proofs bound correlations of random polynomial coefficients using Fourier transforms and moment generating functions?
- g3 Which constructions analyze completeness when rejection sampling is repeated?
- g4 How do folding protocols handle norm growth of honest witness vectors?
- g5 Which papers derive exact correctness bounds for rounding and compression errors using joint distributions?
- g6 How do formal proofs of probabilistic programs use coupling and conditioning?
- g7 Which proof systems use decompositions of polynomials with bounded coefficients in small characteristic?
- g8 What arguments bound the Euclidean norm after Johnson Lindenstrauss projection of a fixed vector?
- g9 How do papers derive concentration via higher moments in proofs of correctness?

## Reading log

| Record | Query | PDF page | Application or limitation |
|---|---|---:|---|
| [2021/540](https://eprint.iacr.org/2021/540) | g1 d2 | 4 | Express both ends of each digit interval by slack variables. Their simultaneous feasibility matters for the shared letter. |
| [2022/1153](https://eprint.iacr.org/2022/1153) | g1 d2 | 1 | A relaxed range can introduce an extra carry at either endpoint. Use the exact digit alphabet. |
| [2026/2011](https://eprint.iacr.org/2026/2011) | g1 d0 | 3 | Separate canonical openings from algebraic membership. Recover a unique digit via its range and residue together. |
| [2023/800](https://eprint.iacr.org/2023/800) | g1 d5 | 38 | A shared proof for varying bit lengths suggests batching the three bounds while keeping each edge's width. |
| [2022/1249](https://eprint.iacr.org/2022/1249) | g3 d5 | 9 | Condition a single trial on the complete earlier history before accounting for repetitions. |
| [2024/2052](https://eprint.iacr.org/2024/2052) | g3 d5 | 21 | A repeated rejection step can consume the same allowance many times. Keep the original stopping law. |
| [2026/1809](https://eprint.iacr.org/2026/1809) | g4 d0 | 13 | Separating the fresh summand in a fold suggests reserving unused rows for conditional integration. |
| [2026/721](https://eprint.iacr.org/2026/721) | g4 d0 | 10 | Returning inside a global norm cap does not certify a particular column price. |
| [2026/359](https://eprint.iacr.org/2026/359) | g4 d0 | 10 | Identify which witness component the multiplier touches before bounding growth. The same mask touches all four positions. |
| [2026/242](https://eprint.iacr.org/2026/242) | g4 d0 | 14 | Keep the sum-check norm estimate separate from deterministic losses on digit expansion. |
| [2024/1964](https://eprint.iacr.org/2024/1964) | g4 d0 | 3 | Decomposition before a fold changes which sums carry. Here the raw convolution precedes the digit split. |
| [2025/313](https://eprint.iacr.org/2025/313) | g4 d0 | 3 | Combining norm checks could save arithmetic. It gives no new distribution of the combined quantity. |
| [2026/1317](https://eprint.iacr.org/2026/1317) | g4 d0 | 27 | A unit coefficient helps additive growth. The convolution here also has signed taps across coordinates. |
| [2026/2853](https://eprint.iacr.org/2026/2853) | g4 d0 | 30 | Preserve cross terms when folding quadratic forms. A sum of component maxima can lose their joint constraint. |
| [2025/294](https://eprint.iacr.org/2025/294) | g4 d0 | 9 | Small challenges help bound raw coefficients but leave ambiguity near radix boundaries. |
| [2025/1562](https://eprint.iacr.org/2025/1562) | g5 d1 | 12 | For a tiny failure budget use directed numerical enclosures or integer comparisons. Our finite tables allow integers. |
| [2023/1514](https://eprint.iacr.org/2023/1514) | g6 d4 | 8 | A syntactic independence argument can separate two fresh tapes. It cannot separate two windows of the same tape. |
| [2026/3104](https://eprint.iacr.org/2026/3104) | g6 d1 | 17 | Separate rational assembly of a failure estimate from analytic inequalities supplied to it. Audit both. |
| [2025/247](https://eprint.iacr.org/2025/247) | g7 d0 | 52 | Small-modulus projections require checking how many lifts remain after reduction. |
| [2024/257](https://eprint.iacr.org/2024/257) | g7 d0 | 4 | Expansion before folding supplies a size invariant. Changing the order would change the experiment. |
| [2024/281](https://eprint.iacr.org/2024/281) | g0 | 32 | Price each completeness event on its own measure before combining. A bound after conditioning needs its mass. |
| [2026/2146](https://eprint.iacr.org/2026/2146) | g0 | 25 | An expected projected squared norm alone offers insufficient information about rare large values. |
| [2026/1196](https://eprint.iacr.org/2026/1196) | g0 | 1 | A quadratic projection test could target the pair-square cap. Its random map would need the actual mask law. |
| [2016/538](https://eprint.iacr.org/2016/538) | g0 | 9 | Keep explicit parameters for imperfect proofs. An asymptotic slack cannot settle the strict finite budget. |
| [2024/430](https://eprint.iacr.org/2024/430) | g1 | 4 | Apply the same digit membership check at every vertex of the overlap path. |
| [2026/2648](https://eprint.iacr.org/2026/2648) | g1 | 16 | Two windows with the same digit histogram may disagree about the shared endpoint. Preserve order. |
| [2021/1251](https://eprint.iacr.org/2021/1251) | g1 | 20 | Binary expansion can encode carries, provided the negative endpoint is shifted exactly. |
| [2020/1183](https://eprint.iacr.org/2020/1183) | g1 | 4 | The discussion of nonbinary carries motivates deriving the carry range separately at each radix. |
| [2022/510](https://eprint.iacr.org/2022/510) | g1 | 25 | Multiplicity counts could compress equal prices after solving the ordered constraints. |
| [2025/1159](https://eprint.iacr.org/2025/1159) | g1 | 1 | Batched polynomial checking reduces verification cost. It supplies no probabilities on the accepted tuples. |
| [2026/537](https://eprint.iacr.org/2026/537) | g1 | 12 | The related-work comparison of neighboring digits suggests keeping the middle vertex through two window transitions. |
| [2026/2368](https://eprint.iacr.org/2026/2368) | g1 | 1 | Extract tentative digits in parallel and account for the residual carries explicitly. Here integer division is exact. |
| [2026/1202](https://eprint.iacr.org/2026/1202) | g1 | 5 | Coordinate-specific ranges can share an accumulator, but the boundary values must remain recoverable. |
| [2026/1440](https://eprint.iacr.org/2026/1440) | g1 | 4 | Subgroup-based range membership needs a separate map from a signed interval. Direct integer bounds suffice here. |
| [2025/528](https://eprint.iacr.org/2025/528) | g1 | 11 | Bound each limb before combining it with a carry. Avoid rounding the sum of separate ceilings. |
| [2025/1301](https://eprint.iacr.org/2025/1301) | g1 | 13 | A lookup split with an uneven final block needs an explicit last bin, especially at positive saturation. |
| [2023/645](https://eprint.iacr.org/2023/645) | g1 | 16 | Lipschitz control is fragile at a digit rollover. Split intervals at the discontinuities. |
| [2024/161](https://eprint.iacr.org/2024/161) | g1 | 7 | Boolean matrices could encode transitions on low letters. Counting paths needs multiplicity as well as existence. |
| [2021/1002](https://eprint.iacr.org/2021/1002) | g2 | 2 | Check linear independence before using a product of Fourier coefficients. Repeated response rows may coincide. |
| [2026/2902](https://eprint.iacr.org/2026/2902) | g2 | 750 | A chord majorant requires an actual bounded likelihood ratio. A singular conditional law may lack one. |
| [2026/2321](https://eprint.iacr.org/2026/2321) | g2 | 3 | Verify the finite experiment directly to avoid introducing an infinite repetition process. |
| [2025/013](https://eprint.iacr.org/2025/013) | g2 | 16 | A difference removes smooth shifts, but the digit map can jump under the same shift. |
| [2026/733](https://eprint.iacr.org/2026/733) | g2 | 12 | An explicit case split with positivity checks is practical for a fixed small radix. |
| [2025/1036](https://eprint.iacr.org/2025/1036) | g2 | 4 | Check independence hypotheses in Gaussian product estimates. The shared mask generally couples the columns. |
| [2022/1413](https://eprint.iacr.org/2022/1413) | g2 | 6 | Sparse evaluation may accelerate a convolution. It does not justify dropping rare modes. |
| [2025/2055](https://eprint.iacr.org/2025/2055) | g2 | 35 | Random separation of functions would require a new random point. This proof uses deterministic projections. |
| [2025/1414](https://eprint.iacr.org/2025/1414) | g2 | 27 | Structured matrix products suggest precomputing adjacent sums before applying the same convolution. |
| [2018/773](https://eprint.iacr.org/2018/773) | g3 | 19 | Removing an abort would change the target. Preserve the original mass on passing paths. |
| [2022/803](https://eprint.iacr.org/2022/803) | g3 | 9 | A completeness implication inherits every component premise. Keep the residual estimate explicit. |
| [2017/759](https://eprint.iacr.org/2017/759) | g3 | 24 | An amplified acceptance probability needs the right law conditional on the setup. |
| [2022/509](https://eprint.iacr.org/2022/509) | g3 | 59 | Keep the explicit failure term. A negligible remainder without a finite constant is insufficient. |
| [2023/1932](https://eprint.iacr.org/2023/1932) | g3 | 18 | Preserve the first acceptable attempt under a fixed retry cap when charging paths. |
| [2019/642](https://eprint.iacr.org/2019/642) | g3 | 15 | A single acceptance parameter is useful only after specifying what has been fixed. |
| [2026/1790](https://eprint.iacr.org/2026/1790) | g3 | 4 | Process a sparse sum tap by tap, applying each tap to all positions together. |
| [2017/1123](https://eprint.iacr.org/2017/1123) | g3 | 43 | Extending one pair to several pairs requires joint consistency on shared vertices. |
| [2024/1972](https://eprint.iacr.org/2024/1972) | g4 | 17 | Translate balanced digits before computing the unsigned carry and undo the offset afterward. |
| [2023/1405](https://eprint.iacr.org/2023/1405) | g4 | 15 | Retain the original linear relations when eliminating witness coordinates. |
| [2021/307](https://eprint.iacr.org/2021/307) | g4 | 19 | A relaxed additive relation must identify its error term. Here it is an integer carry with two possibilities. |
| [2024/1220](https://eprint.iacr.org/2024/1220) | g4 | 3 | Eliding a commitment from a computation gives no permission to remove its statistical dependencies. |
| [2025/1220](https://eprint.iacr.org/2025/1220) | g4 | 30 | Check intermediate bounds before moving from folded raw values to their decompositions. |
| [2026/1334](https://eprint.iacr.org/2026/1334) | g4 | 8 | Compare two implementations on the same random tape for the projection step. |
| [2026/289](https://eprint.iacr.org/2026/289) | g4 | 37 | An unresolved norm-growth condition cannot serve as an unconditional moment bound here. |
| [2024/1605](https://eprint.iacr.org/2024/1605) | g4 | 6 | An incremental commitment records states, but does not resample the state after a successful step. |
| [2020/737](https://eprint.iacr.org/2020/737) | g4 | 5 | Treat a pair of ring rows as a joint map even when their rank drops. |
| [2022/141](https://eprint.iacr.org/2022/141) | g5 | 3 | Quantify rounding by a bounded integer discrepancy, then intersect the discrepancies from overlapping edges. |
| [2023/087](https://eprint.iacr.org/2023/087) | g5 | 2 | Check that the verified sampling variant matches the stock procedure and its exact digit endpoints. |
| [2026/2675](https://eprint.iacr.org/2026/2675) | g5 | 51 | Split good deterministic responses from the mass left over, preserving the probability of entering the test. |
| [2022/162](https://eprint.iacr.org/2022/162) | g5 | 32 | Classify losses by noise source. Separate carry ambiguity from uncertainty in earlier images. |
| [2022/1557](https://eprint.iacr.org/2022/1557) | g6 | 2 | Split the concrete generator from the constraints used to check its output. |
| [2021/1253](https://eprint.iacr.org/2021/1253) | g6 | 2 | A relational coupling is useful for the projection. The classical shared tape already provides it. |
| [2023/1478](https://eprint.iacr.org/2023/1478) | g6 | 9 | Bound the joint event that a premise holds and its projected conclusion fails on the specified random variables. |
| [2024/952](https://eprint.iacr.org/2024/952) | g6 | 5 | Fix the public random tape explicitly before reasoning about conditional costs. |
| [2022/1007](https://eprint.iacr.org/2022/1007) | g6 | 6 | Sampling error in numerical integration needs a rigorous remainder at the target scale. |
| [2025/1122](https://eprint.iacr.org/2025/1122) | g6 | 6 | Total probability over disjoint histories works for zero-mass fibers without conditional division. |
| [2004/332](https://eprint.iacr.org/2004/332) | g6 | 4 | State each replacement as an event on one probability space and charge any disagreement. |
| [2022/1120](https://eprint.iacr.org/2022/1120) | g6 | 1 | Preserve input and error correlations. Carries are determined by the same digits that enter the price. |
| [2021/1078](https://eprint.iacr.org/2021/1078) | g6 | 1 | Keep intermediate distributions explicit through any rewinding or conditioning argument. |
| [2025/316](https://eprint.iacr.org/2025/316) | g7 | 3 | Integer closeness must be measured on compatible lifts across all three edges. |
| [2024/1046](https://eprint.iacr.org/2024/1046) | g7 | 1 | Linear-time sum-check evaluation still needs an efficiently represented summand on the actual history space. |
| [2025/199](https://eprint.iacr.org/2025/199) | g7 | 7 | Small coefficient constraints can check carry support directly once the signed lifts are fixed. |
| [2025/1085](https://eprint.iacr.org/2025/1085) | g7 | 38 | Root membership can encode a short range, but a root count supplies no mask weights. |
| [2024/1293](https://eprint.iacr.org/2024/1293) | g7 | 19 | Distinguish ring evaluation from integer shortness at the point where the tariff is evaluated. |
| [2025/368](https://eprint.iacr.org/2025/368) | g7 | 28 | A rank relation can change with the characteristic. Avoid field inversion in the elimination. |
| [2023/1784](https://eprint.iacr.org/2023/1784) | g7 | 4 | Distinguish tower-field coordinates from integer limbs with carry. |
| [2026/1133](https://eprint.iacr.org/2026/1133) | g7 | 17 | A linear code oracle describes feasible words. The induced masses on words need a separate calculation. |
| [2024/1138](https://eprint.iacr.org/2024/1138) | g7 | 6 | Dot products can represent energies, with the physical weights included in one factor. |
| [2022/1341](https://eprint.iacr.asia/2022/1341) | d0 | 31 | A Berry–Esseen estimate would need independent summands and an explicit error far below the budget. |
| [2026/551](https://eprint.iacr.asia/2026/551) | d0 | 14 | A random polynomial identity test adds a degree-dependent failure term. Exhaust the small domains instead. |
| [2026/1127](https://eprint.iacr.asia/2026/1127) | d0 | 33 | An expected running-time bound alone cannot price a capped retry failure. |
| [2025/327](https://eprint.iacr.org/2025/327) | d0 | 23 | An inner-product reduction must preserve the cross term between adjacent letters. |
| [2026/1857](https://eprint.iacr.asia/2026/1857) | d0 | 62 | Repetition with fresh masks differs from several overlapping observations within one proposal. |
| [2017/988](https://eprint.iacr.asia/2017/988) | d1 | 7 | An exact integer sampler illustrates why the target distribution must be specified before enumerating outcomes. |
| [2020/337](https://eprint.iacr.asia/2020/337) | d1 | 22 | A concentration bound assuming independent rows does not transfer to repeated views of one mask. |
| [2019/068](https://eprint.iacr.asia/2019/068) | d1 | 2 | Relative error guarantees can multiply rare-event bounds only when they hold on the needed support. |
| [2015/953](https://eprint.iacr.asia/2015/953) | d1 | 4 | Use exact integer inequalities at bin boundaries instead of precision-dependent threshold tests. |
| [2017/1025](https://eprint.iacr.asia/2017/1025) | d1 | 12 | Truncated tails need a paid exception. Here the signed digit range is available exactly on passage. |
| [2026/780](https://eprint.iacr.asia/2026/780) | d2 | 4 | Redundant signed representations require canonicalization before squaring. |
| [2011/245](https://eprint.iacr.asia/2011/245) | d2 | 5 | Count joint carry patterns with variables for distinct positions. The paper's cyclic binary law differs from the radix-16 path. |
| [2018/716](https://eprint.iacr.asia/2018/716) | d2 | 1 | Carry constraints in integer addition suggest checking a path of local recomposition identities. |
| [2026/855](https://eprint.iacr.asia/2026/855) | d2 | 4 | A characteristic-zero lift avoids interpreting modular equality as a unique integer sum. |
| [2021/750](https://eprint.iacr.asia/2021/750) | d2 | 11 | Bucketing can merge several witnesses to the same event. Keep multiplicity separate from its probability. |
| [2026/2141](https://eprint.iacr.org/2026/2141) | d2 | 36 | A packed bit equality needs a range check to determine an integer carry. |
| [2019/520](https://eprint.iacr.asia/2019/520) | d3 | 4 | Predictable coefficients can use earlier masks. Coefficients chosen from the current response need separate justification. |
| [2026/1075](https://eprint.iacr.asia/2026/1075) | d3 | 3 | Classify structured observations before invoking an ensemble tail bound. |
| [2025/2010](https://eprint.iacr.asia/2025/2010) | d3 | 1 | A volume estimate for a ball requires a density comparison before it measures an actual path. |
| [2020/1187](https://eprint.iacr.asia/2020/1187) | d4 | 3 | Couple a projection to its original random system with the identity tape. |
| [2017/698](https://eprint.iacr.asia/2017/698) | d4 | 5 | Verify the normalization of a moment bound before applying a tail inequality. |
| [2026/899](https://eprint.iacr.asia/2026/899) | d4 | 8 | An equivalence on tapes should preserve weights even when the observation map is many-to-one. |
| [2026/2007](https://eprint.iacr.asia/2026/2007) | d5 | 19 | Upper and lower probability enclosures should account for the numerical remainder separately. |
| [2026/269](https://eprint.iacr.asia/2026/269) | d6 | 9 | A second moment of a polynomial product can retain cross terms but may leave a large tail gap. |
| [2025/666](https://eprint.iacr.org/2025/666) | g8 | 7 | Separate a fixed projection from an adaptive choice made after inspecting responses. |
| [2026/2032](https://eprint.iacr.org/2026/2032) | g9 | 39 | Check product-measure premises before applying an antichain estimate to the overlapping events. |
| [2026/2123](https://eprint.iacr.org/2026/2123) | g9 | 87 | A union over signs can cost much more than the shared bad event. Use simultaneous feasibility when possible. |
| [2025/1903](https://eprint.iacr.asia/2025/1903) | d7 | 4 | Lift a quadratic norm identity with explicit integer size bounds before using a modular check. |

## SHA-256 of each PDF

```
8f6b886d15bdb135174cc053b3468f6b2e46bc3d01815ece8f7f992ea8d301c9 2021/540
9d6c5780b7151f1a643f8b245a690300ba195a3ea21fe6c46723244731413c83 2022/1153
b0a5aed7423d0854d99d19001672d778e84d3ec88c69b66656fac055c3df7113 2026/2011
e80490875d2f65ea00d5da520d59e49507d988b782190e28336fb549d138d7ab 2023/800
2f4892551efd89099bc2ba59c992bad9ace3f86b8fd1e86fb6b9587c9ef34b8c 2022/1249
78b3623307e9ec7527ac6761dceb5d84668ca0aa9bdd42efc4393dccc074ae5e 2024/2052
8cbfa85c60cca0955a9339983fff6f1109368de8fc2422c3e15a381940131350 2026/1809
0e7603af730f88783f98087dea09ebbd52850f6877530004842d0ca45193844b 2026/721
4e82fee95fa683f9e245a5773c83415d2ee64eed40680f401948a01e6b2880e3 2026/359
a47a58a164d22515c982bf2da5ffaee87a9cddd0e5dbec9f37f248b1f29bb447 2026/242
4b7bb6388d6e969366f1acf8a78a47110bd5fa1047b4da8580f4ed8cd80de5d1 2024/1964
12e0fb7d1fe5d4602b78ba73389dd1cbaff6e2ceda044a2e31842233ad574a9c 2025/313
9f8a593f5e15106eee7a8c95d7c8db1b9774553ea334a82decc0ad6d65f9c229 2026/1317
9ed7628caad36d9468d56390e72ba52d2d334c24427fce32ea987c3c0532bb91 2026/2853
aea289d8f2b4bde87e9539ff4cd4dcf14a1262f05ff3de24347e00ae99c6b5c0 2025/294
33b9e0eeeb278f50ebfaae5f3b18eb4d156317a2c55c3253abd3b6297da53e6d 2025/1562
7a19f81133245cff617a8793c4b35c383c63ad2f247e8fe9dafbc3ca34d3388e 2023/1514
18d28fb61ce62be256e26918a2cfe95896349193589ff32f042748b2eafbcc3d 2026/3104
48f40d28f42978236d7fcaa335022d124df76061ef48ccbd400127e7eb130ea1 2025/247
1b266e5ed2062b2fa1c25878a4612a94d8d0541a3a16d7f09a146615f9290c62 2024/257
a9be7b5c1e9024d2d0c03865978d7f3ea1ed941dce8883f93f9576ae46a73b73 2024/281
7ab7fb91cc76514cd78692dc2b271e86033dbb10a3dbdee40c8e3c880fc52b93 2026/2146
29cfa953889754a625764ff69c9072a0d1660af0542a98a990aafaa92583728c 2026/1196
a6d24ee8541531d6e3cab71d928bc46016a74ba1a21b9a7aa496d3253fea0bcb 2016/538
3a7e5f16562a542e4a308735fc32e9c14bd4eaf711e052a3ebab8fd1e9ab9e22 2024/430
abb75c65153c6fe2876d556e3edfc80e4ce3b9b7db837557c3a65ee474490f5a 2026/2648
90b7f2b33c3bcf14554ea1827b868516d842702aab1080a205b3bcb4f2a9a9e4 2021/1251
734496a6c2d07597d4f668792bfe5a9362ce238d16a69335752adf94f9ad263b 2020/1183
29bb2a877ba96d703f88f65d459a84797f58eaa056a03eceb604488375452603 2022/510
93e830369605d21903308aee5196c8c1824c303d805cbf1c1ff29e98cc7822d5 2025/1159
ddbd8ac719743501340fc288c8a61a09a190d8063806f5688f5f34f6a71b2c4c 2026/537
e8f6b3bbfb1bd8851dca69a8299915b086c6b18d956fc4e55dd18754a2684fdb 2026/2368
bdb1a653eaf212ffb4b5647c663899802a88f7629602faa352e895f5458b0c8a 2026/1202
b251eb85057cd265d8a3671850145571de9ea7e4977354abdfc5ae4a525557e2 2026/1440
7fd0a2fc6138167af55df318660a2cf016a8f4bbdf4d67e2e462ab95e5ed3cea 2025/528
048ba3ae4fe97eae0417138b816572b1c79b503727db54ce76576a4d38190b19 2025/1301
717bd7cc7083b9c81440f742e3de2c2fc050ba971051e047ecaf622497883093 2023/645
992d0fcc6399470373903f8d67115f4ba33f14790b12266d02e2983f2c488934 2024/161
02ca8b9e278f0d7f25cd1da3d4027ebbe9b8d1b520ac4f51382add6299520013 2021/1002
9b34699a47ab9d5246922e430499982a99b7daf9e150726857f49abfe301de8a 2026/2902
8143cabecafaddd725484efc7ba5a8bef96c42684f8e70f72bf12e6f2103e9ee 2026/2321
3cade6d5625fb247f8d9198ec32d39664dee64e3097d8a998943f8e0f212e7d4 2025/013
f9d720459ad3487ce30a56007a1e6add9c6bf021e31dc18e60d948daebd83b07 2026/733
800d7a5a5433af68cb51139df624ee09a9184aeac7fe5150fc150234bdb8fcce 2025/1036
f94f2d59fed54cf06dddf63d9c21cdd7a4bb497169ab6e9b2a7c63c279fcf394 2022/1413
8f6b42e6f75101698f0d7ff6f26d0d8776e27880b386c7932d3f8890c39df572 2025/2055
e072ffa19afd2339975d549e649ea2f39c85ae12596368f896d562f38fb238ee 2025/1414
ce7ee97c0095de80a7b2c48ba94e11cdde18576892eab1204db48e6e3ea60c90 2018/773
6a61e87174f842d8eaf8fe234a1f6a4a40a789367fe81c9c3a99250b044a3b0f 2022/803
73a70838e3013b8ac3cd6f039b4b856db601a9366a3ce0385aa51def6cbe54e3 2017/759
fb60f9538f6a2da5db946356ebe0553d87af6ccee5c6d4d73780ad7b6ffd26d9 2022/509
27840d6f035561db92904945c707a8c09bf24b4ae92f72de1dc9f4571eb8ab70 2023/1932
897b3bb65ada5a7d416abc7abb3567844563ef9be18776c4421357537cbffa54 2019/642
b3c47b254f6da78c58febbd1d8b2bd259ce4c2a8540bb706c72a6041a11365eb 2026/1790
02e22661074abc207f64b8d7a8973c4ef8c25f18d27fbf39b7b6f2f4f35b5974 2017/1123
4380680a343855f9a880a93055f07c387c42454cf66176f372522f67658f1860 2024/1972
4269ee95e9313d7b51623acda3857ef2ba7f17611eb492a5aa28208bad07b496 2023/1405
0cee7334d243d4d2122cd90b6b189d2fc2b4613f1ee11b255b2e2ef4f2189114 2021/307
7208a2b707edc46c5fe0f543d9ef91aed1fb08f468b881bf4d35053014ee1ca2 2024/1220
c0bf9bafcc1e4dc42941e6649041932e1dd263469a73a3ac2a1938830e3e9d83 2025/1220
4e6f6d99ffe1a8154ac29c5de40e4a3437c72d021b2094965dd94bdc5e7f00b8 2026/1334
f1d1d82c7f498e2e719e60de5361adeccf27df7690fa9936a76663bc7679b2d1 2026/289
53e26cecfdfb2e5dd2f9e4c2bb84dcc31dde41953d44e8a6394baaca79913ef9 2024/1605
34bde98877b630364363544a306f18300dab31f8c59698688fad2dae2fa9b1e0 2020/737
9ccabe93d143ac338c349d15a69b13cb5d51adf746054c656d0cc2d12bd91914 2022/141
adcb4bc0e0e5a20e53d85d4e5eea38b8ca445942daa11fefe7beb4eb63c43840 2023/087
451685e041453a101150af218f1b25d1aa1909576011bff4246f3eebeb730f3e 2026/2675
a4ee82afaeed1a378a57cae2565422ddbbac58ef4a5be814246a8e4401724710 2022/162
9dd8d6afc2f55b6550b365c3bd536adcdbc734849972b41618d7afd5309343e5 2022/1557
ed558eef611347a6c818f152dbb4326efdf393b5e0ed3ba9358a8b488cd1ffdf 2021/1253
c982283d6b36284ec04fb7cbd37632bd75cd0c4d6ab99c00cd94adb20775bc9e 2023/1478
fd4724f5ef2f32875f4d2d596f5215b04aa4bd5b0252da447371c08df6ec13c3 2024/952
ffb0218bd7888e6e31bbbd0b37c0324a240becbbe6c7b498e43b4ff97494d040 2022/1007
306f6c3e7c64fa9d2a151d1fb21c53d2757ba9c8c16a32e310c590956f22a856 2025/1122
fde1f65e83ec85297f58840bf87de15fb68e91ada8aefaf77db3b153cf826820 2004/332
074d872ac399ab9c9524bc9ae0e68ee19e3d32956a226cc8efd724383549f43d 2022/1120
181d19a28f176f724d8fad16648a53af4793b7cb2e728991b8e5104d6d8c2003 2021/1078
f45792fc95a7e6116f4c0a59e6c4df7f2d1f55407f2aea5d8a1167c6497fd15e 2025/316
7be5b75c09ad6b051c9f01b2511fdfeb505e9c885b39b9466220309b3ce71888 2024/1046
c1832c6bedb72c74087390cc45b1c7b7a664ebca75fc6e3f10e40df9a6aef662 2025/199
f847e6ece9cee6e3ef7fc531fc3c89da84d1cdb77cf8be5378557865fd3776a5 2025/1085
cec9aa888c5a26733b78d61e5002265b6bc44571d43d94fc4d70b70511ce1cf9 2024/1293
f36aa562ff27b4f051d6c4e6514a49de236ab15420961eaa5d7d3e5ea806b887 2025/368
14f965bbc20d9bb4cb005f009dac7494c895c2a27f8cbecd44413d031d740799 2023/1784
c11a0c63ab159f540a34351c6149f476215442dc35a55c88fc6a94b38d0709ac 2026/1133
61393d1dc1e4057fec1b58eaf6291784bc90eba8cb89b53a1ae8b7187846880a 2024/1138
87b99030c9cc11d922ebcb7cc475a5f44ccb20188ec18b1442c2d8f45412e581 2022/1341
797f40b60482b4e7dc8ab6ba991ce90dd664ccb64efdabcd198f334dfaa2df65 2026/551
4780b61ff7a62cf3c2323cc578769430060437afb37fcc1d4ffab7c305f81ac4 2026/1127
029c913fbd6b4f9e1146b9ccdad4e2c0f5b5af860645cc2272603970cd0331c6 2025/327
40d9ad015eaea7cc01f394991cb622c5a147d8739778ae4b874903c2a6d8649e 2026/1857
f25fe5f9677db3fa75e876b5c342fdca6f311950108310d1170389303578c58d 2017/988
cc7866d675863eea9f2d05c476a865bcead6c9eacb297fea0dde8dd25067737a 2020/337
b95075bf93142bcf9fcf34ed29a41d85915d68e5e8a9b324c7dc0dcf0b890a92 2019/068
1aa38dca9814bd3635236328d665bf9ba1dc68b27d3fcb0e338e45878322d293 2015/953
211d53b63e7edd52894eda5185d5dfb597a9b0cd8ca94c8eda50730b60a69cfc 2017/1025
ae935721ff7b6fce7d8bb369e85f9a5b0eceb4c39697f88017ff6a7469216d76 2026/780
cf441d9069e2b3cf44796e53d09b5e6f7299b2cc51ac17a8a99a5d94ac748067 2011/245
03a5ca30ef551a72b03998ac42a30863c53420d5f693061dff958164d8db7486 2018/716
fc84fba5ce62c124b2904d85362829c66aea7e2e0ec7eb056261c7fe257b483e 2026/855
675f57b99efbb7ea40add8af6ee74fb487f065702adcb5013f375c6739e91899 2021/750
8eb9282b8e1e506bbd7b6f10cbdf35f059994d0008d7acf5b5824e5694d3d029 2026/2141
b1947dff5c949567dfe753ca707f8ddd5f088ac51e5cc47232adaa1bf82851b8 2019/520
6c3064c3bcc2b5b74b2f75ffdf0ea15eef30caf857fd05875bd09ca4c5149029 2026/1075
d164111953f533a72e718300204facceb636dadbf369839aa8148a2ef9bddd7c 2025/2010
f414b964164a3c975b6b22fbc8178105ae53f0848cd22debbbf0c2c162007ebe 2020/1187
2186fa6aefc536dc0612f9ca42aaee1eea51ce88aed6bc05a1b9d3699277f2b7 2017/698
572ef03f00e0a08e94471ac3eb6c726bd19d154aea17c3e34fe3cecc8148d6bd 2026/899
47786a8a32d0b6085cb848c20814573950911255e9c5c712bad09602f2e85308 2026/2007
7ba1c6f3af31e03142c4d97125b3b5986c0cd0d505c973a0e629eb08ae33194f 2026/269
91774104adbdec2004bac7a6bbcdbd7634f50e566c2dd6312c65109032d6ba64 2025/666
7abb65842994745018a34887b1af40f2157a0165022c5717e7e0713eae9d2fa7 2026/2032
947d1f1a66ea0cd0789fa2fdaa893db35abc301e5a9aa6184a4919ab295582f9 2026/2123
f20f72fab858c4cbe00033e721349adc68528bc1250815a48a6d2df321b4cca4 2025/1903
```
