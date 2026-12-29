# Subgaussian comparisons and retry selection

[Review method and conclusions](README.md) · [PDF checksums](sources.tsv)

### [2019/520 · A Note on Sub-Gaussian Random Variables](https://eprint.iacr.asia/2019/520)

Lemma 2.1 and its proof iterate a uniform conditional moment generating function bound. Apply the tower property even for dependent increments. If the conditional mean is nonzero it must stay inside the exponential or be separately bounded. PDF pages [2](https://eprint.iacr.org/2019/520.pdf#page=2), [3](https://eprint.iacr.org/2019/520.pdf#page=3).

### [2017/698 · δ-subgaussian Random Variables in Cryptography](https://eprint.iacr.asia/2017/698)

The discretization proof conditions on the unrounded input, then uses a centered randomized residual and a basis norm bound. A deterministic carry given its input has no such randomness. Seek uniform conditional bounds at a coarser exposure. PDF pages [16](https://eprint.iacr.org/2017/698.pdf#page=16), [17](https://eprint.iacr.org/2017/698.pdf#page=17).

### [2026/2193 · Square-Root Log-Rank Standard Deviations for the Higher-Rank Kadison–Singer Problem: Polynomial-Time Algorithms via Schatten-Norm Potentials](https://eprint.iacr.org/2026/2193)

The matrix signing result supplies a good choice of signs with a trace-variance guarantee. Existence of one good choice is much weaker than the mass of good choices in a fixed proposal table. Searching for those signs would alter the prover. PDF pages [2](https://eprint.iacr.org/2026/2193.pdf#page=2), [3](https://eprint.iacr.org/2026/2193.pdf#page=3).

### [2020/337 · Improved Discrete Gaussian and Subgaussian Analysis for Lattice Cryptography](https://eprint.iacr.asia/2020/337)

The analysis specifies where injection matters and separates independent entries from independent isotropic rows. In a rank-deficient branch a projection can have an atom, and a row-wise concentration inequality needs its own covariance check. PDF pages [11](https://eprint.iacr.org/2020/337.pdf#page=11), [23](https://eprint.iacr.org/2020/337.pdf#page=23).

### [2013/580 · Random Projections, Graph Sparsification, and Differential Privacy](https://eprint.iacr.asia/2013/580)

The Laplacian calculation removes a common nullspace before comparing spectra. Restrict covariance arguments to the actual image and carry the deterministic components separately. Equal ambient dimension does not guarantee equal support. PDF page [8](https://eprint.iacr.org/2013/580.pdf#page=8).

### [2026/3410 · Lattice-Based Data Availability Sampling, Verified on a Smartwatch](https://eprint.iacr.org/2026/3410)

The outer completeness argument invokes the underlying commitment and proof system. It shows why a local admission estimate must have the same quantifiers as its caller. It supplies no quantitative estimate for the inner norm event. PDF pages [19](https://eprint.iacr.org/2026/3410.pdf#page=19), [21](https://eprint.iacr.org/2026/3410.pdf#page=21).

### [2024/2052 · Compact Lattice Signatures via Iterative Rejection Sampling](https://eprint.iacr.org/2024/2052)

Lemma 1 balances the masses of the two shifted preimages exactly, obtaining both a target conditional law and a survival probability. For a candidate cancellation identity in Akita count the preimages including all rejected attempts. PDF page [12](https://eprint.iacr.org/2024/2052.pdf#page=12).

### [2024/411 · Polytopes in the Fiat-Shamir with Aborts Paradigm](https://eprint.iacr.asia/2024/411)

The acceptance region and the deterministic high-bit identity are separate checks. The low-bit margin controls a carry under a perturbation. Such a margin can separate an interior region from a boundary charge without changing the sampler. PDF pages [6](https://eprint.iacr.org/2024/411.pdf#page=6), [31](https://eprint.iacr.org/2024/411.pdf#page=31).

### [2021/924 · On Removing Rejection Conditions in Practical Lattice-Based Signatures](https://eprint.iacr.asia/2021/924)

The correctness and termination lemma labels its acceptance rate heuristic even though returned signatures are correct. Distinguish validity on success from the probability of reaching success within the allowed attempts. PDF pages [11](https://eprint.iacr.org/2021/924.pdf#page=11), [15](https://eprint.iacr.org/2021/924.pdf#page=15).

### [2013/383 · Lattice Signatures and Bimodal Gaussians](https://eprint.iacr.asia/2013/383)

The output probability is compared to a known reference and a signed overlap is estimated by exposing the signs. Akita also allows a sign calculation before filtering, provided the conditioning and the wrap signs of the products are kept. PDF pages [14](https://eprint.iacr.org/2013/383.pdf#page=14), [18](https://eprint.iacr.org/2013/383.pdf#page=18).

### [2023/245 · A Detailed Analysis of Fiat-Shamir with Aborts](https://eprint.iacr.org/2023/245)

The correctness calculation separates correctness of every returned response from an output probability fixed by the sampling design. In Akita the latter varies with the reached witness. PDF page [27](https://eprint.iacr.org/2023/245.pdf#page=27).

### [2023/246 · Fixing and Mechanizing the Security Proof of Fiat-Shamir with Aborts and Dilithium](https://eprint.iacr.org/2023/246)

Proposition 1 studies the first non-aborting tuple jointly with the earlier failed commitments for a fixed invocation. Retain this stopped-sample distinction. Any independence established at fixed state must be rechecked when the state is averaged. PDF page [19](https://eprint.iacr.org/2023/246.pdf#page=19).

### [2022/1359 · Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle Model](https://eprint.iacr.org/2022/1359)

The retry procedure distinguishes randomness of the sampled input from randomness of an oracle value at that input. Our geometric calculation uses distinct nonce addresses on a fixed history. Shared setup addresses retain their original values. PDF page [19](https://eprint.iacr.org/2022/1359.pdf#page=19).

### [2025/1350 · Rhyme: A Fiat-Shamir Lattice-based Signature with 3C Sampling](https://eprint.iacr.org/2025/1350)

The definition quantifies over each challenge and the completeness argument invokes an exact sampled law. Here it suffices to control the reached-history average, and the sampled law must come from the existing masks. PDF pages [8](https://eprint.iacr.org/2025/1350.pdf#page=8), [24](https://eprint.iacr.org/2025/1350.pdf#page=24).
