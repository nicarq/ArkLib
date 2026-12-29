# Short witnesses, aggregation and recursion

[Review method and conclusions](README.md) · [PDF checksums](sources.tsv)

### [2022/284 · Lattice-Based Zero-Knowledge Proofs and Applications: Shorter, Simpler, and More General](https://eprint.iacr.org/2022/284)

The bimodal procedure adds a random sign and then rejects to shape the response law. Sign symmetry can be exploited analytically before selection. The independent Gaussian mask and rejection rule are absent here. PDF page [38](https://eprint.iacr.org/2022/284.pdf#page=38).

### [2019/642 · Algebraic Techniques for Short(er) Exact Lattice-Based Zero-Knowledge Proofs](https://eprint.iacr.org/2019/642)

The completeness proof first lower-bounds survival, then compares the surviving response with a discrete Gaussian for a second test. Make both terms explicit. An additive error at the scale quoted there would already exceed the response budget here. PDF page [17](https://eprint.iacr.org/2019/642.pdf#page=17).

### [2023/800 · Vector Commitments With Proofs of Smallness: Short Range Proofs and More](https://eprint.iacr.org/2023/800)

A non-power-of-two interval is expressed by two shifted power-of-two tests. Use the intersection as an analysis identity for asymmetric signed cutoffs. Keep the single original range check in the prover. PDF page [50](https://eprint.iacr.org/2023/800.pdf#page=50).

### [2026/575 · RoKoko: Lattice-based Succinct Arguments, a Committed Refinement](https://eprint.iacr.org/2026/575)

A repeated block-diagonal projection is followed by gadget decomposition. Sharing a single matrix across blocks is a close structural parallel. One can analyze a fixed block at a time, but raising a one-block probability to the block count would reuse randomness. PDF page [21](https://eprint.iacr.org/2026/575.pdf#page=21).

### [2026/398 · Orthus: Practical Sublinear Batch-Verification of Lattice Relations from Standard Assumptions](https://eprint.iacr.org/2026/398)

The honest bound unions one-coordinate tails for the response Sc. This needs no independence across output coordinates once each marginal is bounded. Apply that reasoning to the range check, where a norm-only bound can miss a spike. PDF page [35](https://eprint.iacr.org/2026/398.pdf#page=35).

### [2017/280 · Amortization with Fewer Equations for Proving Knowledge of Small Secrets](https://eprint.iacr.asia/2017/280)

The abort proof charges every Gaussian vector that may exceed the bound by a union over opened and response vectors. In Akita count actual tested positions and use their conditional tail bounds. The Gaussian premise has to be replaced. PDF page [15](https://eprint.iacr.org/2017/280.pdf#page=15).

### [2022/1341 · LaBRADOR: Compact Proofs for R1CS from Module-SIS](https://eprint.iacr.org/2022/1341)

The authors mark the decomposition estimates as heuristic and invoke them for the honest norm check. They supply a useful map of the quantities to account for, with no independent certificate of the desired probability. PDF pages [16](https://eprint.iacr.org/2022/1341.pdf#page=16), [19](https://eprint.iacr.org/2022/1341.pdf#page=19).

### [2026/2146 · Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146)

The proof pays twice the expected squared projection norm using Markov. Remark 2 suggests Cantelli with independent projection rows. Here compute the covariance under the surviving directions first. Cantelli cannot give a useful bound exactly at the mean. PDF pages [14](https://eprint.iacr.org/2026/2146.pdf#page=14), [25](https://eprint.iacr.org/2026/2146.pdf#page=25).

### [2020/1449 · More Efficient Amortization of Exact Zero-Knowledge Proofs for LWE](https://eprint.iacr.org/2020/1449)

The protocol in Figure 3 has perfect completeness by direct satisfaction of its checks. The Markov argument elsewhere concerns a different algorithm. It cannot supply a completeness bound for Akita’s selected prover responses. PDF page [20](https://eprint.iacr.org/2020/1449.pdf#page=20).

### [2017/759 · Simple Amortized Proofs of Shortness for Linear Relations over Polynomial Rings](https://eprint.iacr.org/2017/759)

Rejection and smallness are separate stops. The expected cost of retrying to success is discussed under Fiat–Shamir. A finite nonce space requires its own exhaustion term even when this expectation is small. PDF pages [24](https://eprint.iacr.org/2017/759.pdf#page=24), [25](https://eprint.iacr.org/2017/759.pdf#page=25).

### [2024/311 · Aggregating Falcon Signatures with LaBRADOR](https://eprint.iacr.org/2024/311)

A counter gives a fresh projection after an honest rejection of probability one half. Reuse the conditional geometric calculation. In Akita a retry refreshes a mask table within a level and cannot resample the shared setup. PDF page [67](https://eprint.iacr.org/2024/311.pdf#page=67).

### [2023/1405 · Lattice-based Succinct Arguments from Vanishing Polynomials](https://eprint.iacr.org/2023/1405)

Theorem 16 lists separate lower thresholds for auxiliary terms before claiming completeness. A useful checklist for exact quotient and compression costs. Their threshold choices do not imply the catalog bounds for this recursion. PDF page [39](https://eprint.iacr.org/2023/1405.pdf#page=39).

### [2025/313 · Lattice-based $\Sigma$-Protocols for Polynomial Relations with Standard Soundness](https://eprint.iacr.org/2025/313)

The composed reductions require an explicit bound of the form δ+cb≤γ. Follow the same discipline by checking each output against its next input bound. The target response threshold still requires a probabilistic estimate. PDF page [28](https://eprint.iacr.org/2025/313.pdf#page=28).

### [2023/846 · Lattice-Based Polynomial Commitments: Towards Asymptotic and Concrete Efficiency](https://eprint.iacr.org/2023/846)

The completeness definition even allows an instance selected after setup. Its PowerBASIS lemma chooses widths for its own randomized construction. Keep the timing of our fixed request explicit. The lemma gives no law for our shared tape. PDF pages [27](https://eprint.iacr.org/2023/846.pdf#page=27), [38](https://eprint.iacr.org/2023/846.pdf#page=38).

### [2025/1220 · RoK and Roll – Verifier-Efficient Random Projection for $\tilde{O}(\lambda)$-size Lattice Arguments](https://eprint.iacr.org/2025/1220)

The projection bounds separate a dominant input coordinate and handle modular wrap explicitly. Partition by sparse spikes before applying a diffuse estimate. The probability model for the entries of A is essential to the binomial calculation. PDF page [21](https://eprint.iacr.org/2025/1220.pdf#page=21).

### [2026/551 · Succinct Verification of Lattice-Based Compressed $\Sigma$-Protocols via Delegated Proofs of Correct Folding of Cryptographically Generated Public Parameters](https://eprint.iacr.asia/2026/551)

Theorem 1 checks a folded linear identity directly. This supports splitting off deterministic correctness of multiplication and encoding. It leaves open whether a short integer encoding is available at the selected nonce. PDF page [16](https://eprint.iacr.org/2026/551.pdf#page=16).

### [2025/294 · Neo: Lattice-based folding scheme for CCS over small fields and pay-per-bit commitments](https://eprint.iacr.org/2025/294)

The proof separates completeness of sumcheck from the linear combination and decomposition reductions. Preserve this split between algebraic checks and the response norm event. This is the earlier Neo paper, related to the later combined treatment. PDF pages [30](https://eprint.iacr.org/2025/294.pdf#page=30), [43](https://eprint.iacr.org/2025/294.pdf#page=43).

### [2025/1903 · Serval: Slack-Free ℓ2-Sound Polynomial Commitments from Lattices](https://eprint.iacr.org/2025/1903)

Perfect completeness reserves the operator expansion at every split-and-fold step and converts the resulting coordinate bound into a final Euclidean bound. This gives a rigorous sparse-input fallback only where it fits the existing caps. PDF page [18](https://eprint.iacr.org/2025/1903.pdf#page=18).

### [2025/2124 · SALSAA – Sumcheck-Aided Lattice-based Succinct Arguments and Applications](https://eprint.iacr.org/2025/2124)

Structure preservation is proved for honest outputs of the joined and folded relations. For Akita one may carry a disjunction of output properties, but each reachable branch has to reestablish a usable property for the next level. PDF pages [29](https://eprint.iacr.org/2025/2124.pdf#page=29), [36](https://eprint.iacr.org/2025/2124.pdf#page=36).

### [2026/1196 · Grand Danois: Succinct Multilinear Polynomial Commitments over Lattices](https://eprint.iacr.org/2026/1196)

The proof delegates the projection identity to sumcheck and uses a norm comparison in the evaluation protocol. Verifying a projection algebraically does not establish the distribution of an honestly generated recursive projection. PDF pages [20](https://eprint.iacr.org/2026/1196.pdf#page=20), [23](https://eprint.iacr.org/2026/1196.pdf#page=23).

### [2022/458 · Multilinear Schwartz-Zippel mod N with Applications to Succinct Arguments](https://eprint.iacr.asia/2022/458)

The multilinear zero estimate requires a polynomial coprime to the modulus and uniform evaluation coordinates. For our prime field check that a tested minor is nonzero as a polynomial before bounding bad opening points. A structural zero never satisfies the premise. PDF page [32](https://eprint.iacr.org/2022/458.pdf#page=32).

### [2026/3433 · Succinct Lattice-Based Polynomial Commitments with Straight-Line Extractability](https://eprint.iacr.org/2026/3433)

The recalled evaluation lemma grows the per-round bound geometrically with arity and challenge expansion. This is a useful direct estimate for small occupied sets but has no claim at the much tighter Akita thresholds. PDF page [21](https://eprint.iacr.org/2026/3433.pdf#page=21).

### [2025/1536 · Inner-Product Commitments Over Integers With Applications to Succinct Arguments](https://eprint.iacr.org/2025/1536)

The quoted multilinear zero lemma makes the error depend on the number of variables and the sampling interval as well as the modulus. Repeated point coordinates must be treated as a single variable, and a one-field-element loss alone is too expensive. PDF page [35](https://eprint.iacr.org/2025/1536.pdf#page=35).

### [2020/1448 · Shorter Lattice-Based Zero-Knowledge Proofs via One-Time Commitments](https://eprint.iacr.org/2020/1448)

Coefficient rounding treats the top modular boundary separately before taking high bits. This reinforces using the exact balanced representative and signed inequalities when counting a carry. Even one exceptional residue can exceed our target probability. PDF page [24](https://eprint.iacr.org/2020/1448.pdf#page=24).

### [2024/281 · Polynomial Commitments from Lattices: Post-Quantum Security, Fast Verification and Transparent Setup](https://eprint.iacr.org/2024/281)

The honest proof propagates three norm bounds through two challenge multiplications and an intermediate map. Evaluate such an inequality on the actual occupied blocks. Replacing occupied by all blocks quickly spends the available headroom. PDF page [32](https://eprint.iacr.org/2024/281.pdf#page=32).

### [2020/517 · Practical Product Proofs for Lattice Commitments](https://eprint.iacr.org/2020/517)

The argument conditions on surviving rejection, then invokes an explicit distributional comparison to obtain small responses. That separation is useful. Acceptance after selection cannot supply the probability that selection succeeds. PDF page [15](https://eprint.iacr.org/2020/517.pdf#page=15).

### [2020/1183 · Practical Lattice-Based Zero-Knowledge Proofs for Integer Relations](https://eprint.iacr.org/2020/1183)

The proof-size calculation counts the sign bit and the coefficient range guaranteed by rejection. The analogous Akita accounting must include the actual terminal code and the nonce budget as well as the probability of fitting. PDF page [11](https://eprint.iacr.org/2020/1183.pdf#page=11).

### [2026/1920 · Compact Lattice Anonymous Credentials from Tighter Approximate Range Proofs](https://eprint.iacr.org/2026/1920)

Projection of a masked product does not generally factor into a product of projections. Track exactly which masks and components feed each packed coordinate, particularly when conditioning on an earlier test. PDF pages [19](https://eprint.iacr.org/2026/1920.pdf#page=19), [28](https://eprint.iacr.org/2026/1920.pdf#page=28).

### [2026/1440 · Rarus: A Succinct and Efficient Range Proof for Polynomial-based Vector Commitment](https://eprint.iacr.asia/2026/1440)

The range proof avoids poles by restricting the challenge domain. In Akita a similar restriction would alter the sampler. Exceptional evaluation points must instead be covered by the original law or by a direct argument. PDF page [19](https://eprint.iacr.org/2026/1440.pdf#page=19).

### [2022/1048 · Practical Sublinear Proofs for R1CS from Lattices](https://eprint.iacr.org/2022/1048)

The correctness theorem qualifies acceptance by the prover surviving rejection. Our question includes that survival probability. A bound on the remaining checks cannot replace a bound on exhaustion. PDF page [16](https://eprint.iacr.org/2022/1048.pdf#page=16).

### [2022/803 · How to Avoid Repetitions in Lattice-based Deniable Zero-Knowledge Proofs](https://eprint.iacr.org/2022/803)

The transformation inherits completeness from an underlying protocol. Its changes to the interaction fall outside our constraints, and the inheritance step would still require proving the underlying bound. PDF pages [5](https://eprint.iacr.org/2022/803.pdf#page=5), [9](https://eprint.iacr.org/2022/803.pdf#page=9).
