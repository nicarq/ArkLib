# Folding, projection and range checks

[Review method and conclusions](README.md) · [PDF checksums](sources.tsv)

### [2026/2067 · Maltese: Succinct Polynomial Commitment from Lattices](https://eprint.iacr.org/2026/2067)

Sparse multiplication has an explicit coefficient expansion cost τ₁+2τ₂. This gives a deterministic bound when very few blocks contribute. Summing that bound over a full column ignores signed cancellation and cannot price the tight energy cap. PDF page [19](https://eprint.iacr.org/2026/2067.pdf#page=19).

### [2026/1983 · Akita: A High-Performance Lattice-Based Polynomial Commitment Scheme](https://eprint.iacr.org/2026/1983)

Theorem 10.9 averages exhaustion over reached histories. Appendix K tracks a Gaussian prediction and explicitly calls out the packed cross moments. Keep the actual joint law in (154). Proposition K.11 needs the additional conditional premise, so cannot supply it. PDF pages [72](https://eprint.iacr.org/2026/1983.pdf#page=72), [73](https://eprint.iacr.org/2026/1983.pdf#page=73), [74](https://eprint.iacr.org/2026/1983.pdf#page=74), [170](https://eprint.iacr.org/2026/1983.pdf#page=170), [171](https://eprint.iacr.org/2026/1983.pdf#page=171).

### [2026/3585 · Birds of a Feather Fold Together](https://eprint.iacr.org/2026/3585)

The projection analysis separates modular wrap from norm deviations and uses an exponential bound for a fixed vector under fresh signed hashing. We can likewise split the integer range loss from energy. The buckets and signs there have a different law from the pooled masks. PDF pages [18](https://eprint.iacr.org/2026/3585.pdf#page=18), [22](https://eprint.iacr.org/2026/3585.pdf#page=22).

### [2026/156 · Hachi: Efficient Lattice-Based Multilinear Polynomial Commitments over Extension Fields](https://eprint.iacr.org/2026/156)

The ring-switching witness includes a decomposed quotient and the recursion can avoid decomposing an already short object again. Use the quotient identity to locate fixed contributions. Changing which Akita objects get decomposed would change the protocol. PDF pages [4](https://eprint.iacr.org/2026/156.pdf#page=4), [19](https://eprint.iacr.org/2026/156.pdf#page=19), [25](https://eprint.iacr.org/2026/156.pdf#page=25).

### [2024/306 · Concretely Efficient Lattice-based Polynomial Commitment from Standard Assumptions](https://eprint.iacr.org/2024/306)

The opening theorems impose explicit smoothing widths and norm cutoffs for the blinded vectors. Their Gaussian premise is supplied by the prover. Canonical digits of a reused setup have no such source of independent noise. PDF pages [16](https://eprint.iacr.org/2024/306.pdf#page=16), [25](https://eprint.iacr.org/2024/306.pdf#page=25).

### [2024/257 · LatticeFold: A Lattice-based Folding Scheme and its Applications to Succinct Proof Systems](https://eprint.iacr.org/2024/257)

The folding inequality reserves a worst-case expansion factor for every short summand. Its discussion of projection failure separates deterministic completeness from a small honest rejection rate. Reserve worst-case growth only for the occupied sparse summands. PDF pages [27](https://eprint.iacr.org/2024/257.pdf#page=27), [56](https://eprint.iacr.org/2024/257.pdf#page=56).

### [2024/1293 · Greyhound: Fast Polynomial Commitments from Lattices](https://eprint.iacr.org/2024/1293)

The implementation uses signed projections and retains a heuristic on their tails. Copying the estimate would leave a distribution assumption in precisely the place where we need a proved bound. PDF page [28](https://eprint.iacr.org/2024/1293.pdf#page=28).

### [2026/1317 · ProtogaLattice: Lattice-based Algebraic Folding](https://eprint.iacr.org/2026/1317)

The side accumulator pays its old bound once plus an operator-norm increment from new terms. This suggests isolating frozen pieces before pricing the fresh pieces, provided the cross term is retained for squared norms. PDF pages [25](https://eprint.iacr.org/2026/1317.pdf#page=25), [27](https://eprint.iacr.org/2026/1317.pdf#page=27).

### [2026/2103 · LaBinius – Fast Lattice-Based Binary Polynomial Commitment Scheme](https://eprint.iacr.org/2026/2103)

The honest argument constructs exact limb and binary quotients and feasible carries before charging the field reductions. In Akita use exact carry identities first. Their existence alone places no probability bound on the norm of their images. PDF page [48](https://eprint.iacr.org/2026/2103.pdf#page=48).

### [2026/242 · Neo and SuperNeo: Post-quantum folding with pay-per-bit costs over small fields](https://eprint.iacr.org/2026/242)

The linear combination and decomposition proofs keep packing and base splitting separate. Check each digit identity on the signed representative interval. A deterministic bound on split coefficients does not fix their joint second moments. PDF pages [33](https://eprint.iacr.org/2026/242.pdf#page=33), [48](https://eprint.iacr.org/2026/242.pdf#page=48), [54](https://eprint.iacr.org/2026/242.pdf#page=54).

### [2024/1964 · Lova: Lattice-Based Folding Scheme from Unstructured Lattices](https://eprint.iacr.org/2024/1964)

The optional completeness loss is controlled by a Bernoulli count of nonzero challenge entries in place of a worst-case count. This suggests grading occupied subsets. Akita fixes the total support and truncates its order, so the Bernoulli count itself does not transfer. PDF pages [13](https://eprint.iacr.org/2024/1964.pdf#page=13), [19](https://eprint.iacr.org/2024/1964.pdf#page=19).

### [2025/247 · LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems](https://eprint.iacr.org/2025/247)

The decomposition reduction uses a prior large bound to recover two short witnesses. Delaying decomposition is discussed when there is extra headroom. Here we have to work at the original cuts and must show headroom before using it. PDF page [40](https://eprint.iacr.org/2025/247.pdf#page=40).

### [2026/2011 · Sonata: Certifying Canonical Openings in High-Arity Lattice Folding](https://eprint.iacr.org/2026/2011)

The proof conditions on the reached state including earlier retries. Fresh ternary projection has expected energy at most 192 S and threshold 384 S. Reuse the conditioning step. At an Akita history even a factor of two between threshold and mean is unavailable in general. PDF pages [39](https://eprint.iacr.org/2026/2011.pdf#page=39), [40](https://eprint.iacr.org/2026/2011.pdf#page=40).

### [2026/359 · Cyclo: Lightweight Lattice-based Folding via Partial Range Checks](https://eprint.iacr.org/2026/359)

The accumulator enters with coefficient one, giving β+Lbγ by the triangle inequality. This is useful for small occupied sets. The same coefficient does not protect a repeatedly packed Akita accumulator against energy growth. PDF pages [10](https://eprint.iacr.org/2026/359.pdf#page=10), [21](https://eprint.iacr.org/2026/359.pdf#page=21).

### [2025/1905 · Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding](https://eprint.iacr.org/2025/1905)

The range reduction batches constraints on already short objects. The final completeness proof invokes the component guarantees. This is a useful separation of obligations but gives no estimate of the mass of short Akita histories. PDF pages [23](https://eprint.iacr.org/2025/1905.pdf#page=23), [41](https://eprint.iacr.org/2025/1905.pdf#page=41).

### [2026/1809 · PikkuFold: Efficient Folding in a Few Kilobytes](https://eprint.iacr.org/2026/1809)

Upper projection tails are priced by comparing even moments with Gaussian moments and optimizing an integer power. Apply this idea to independent signs after the support is fixed. The same paper separates operator-norm selection, which can couple the surviving signs. PDF pages [27](https://eprint.iacr.org/2026/1809.pdf#page=27), [28](https://eprint.iacr.org/2026/1809.pdf#page=28), [35](https://eprint.iacr.org/2026/1809.pdf#page=35).

### [2026/721 · Improving LatticeFold+ with ℓ2-norm Checks](https://eprint.iacr.org/2026/721)

The quoted 256-row projection lemma assumes an independent ternary matrix and a fixed vector of bounded norm. Conditioning on an earlier vector is valid only for directions that are still free after the conditioning. PDF page [7](https://eprint.iacr.org/2026/721.pdf#page=7).

### [2025/666 · Adaptive Robustness of Hypergrid Johnson-Lindenstrauss](https://eprint.iacr.org/2025/666)

The hypergrid formulation distinguishes a fixed vector from one depending on the drawn matrix. This is a quantifier check for our uses of a projection theorem. We need a probability over the honest dependence, with the input fixed before setup. PDF page [4](https://eprint.iacr.org/2025/666.pdf#page=4).

### [2026/2853 · ASCENT: Algebraic Structured Compilation of Exact Norms for Succinct Lattice Proofs](https://eprint.iacr.org/2026/2853)

Perfect completeness is built from exact algebraic identities and witness shortness supplied by construction. Retain separate checks for correct identities and for the occurrence of the assumed shortness at the chosen caps. PDF pages [16](https://eprint.iacr.org/2026/2853.pdf#page=16), [27](https://eprint.iacr.org/2026/2853.pdf#page=27).

### [2026/1289 · A Toolkit for Succinct Lattice-Based Zero Knowledge Proofs](https://eprint.iacr.asia/2026/1289)

The calculation separates Gaussian tails from rejection probabilities and combines multiple acceptance events. Its responses are explicitly rejection sampled towards a specified law. Akita takes the first admissible response from a different distribution. PDF page [29](https://eprint.iacr.org/2026/1289.pdf#page=29).

### [2026/3543 · Dovetail: Efficient Aggregation of ML-DSA Signatures](https://eprint.iacr.org/2026/3543)

The admitted-input theorem isolates the cap, then counts independent nonce searches in compiled completeness. In Akita geometric exhaustion applies inside a reached state. Passing a norm filter can change the submitted witness even if the nonce trials themselves are independent. PDF pages [35](https://eprint.iacr.org/2026/3543.pdf#page=35), [74](https://eprint.iacr.org/2026/3543.pdf#page=74).
