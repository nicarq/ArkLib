# L3 selection and L4 retries at the existing proof size

**For any fixed legal L4 input of physical energy at most 25,033,103, all 4,096 attempts fail with probability at most 0.0646%.** At energy at most 24,314,375 the stronger estimate is below $2^{-170}$. Neither estimate requires an image rank, independence between witness rows or any particular law of the earlier accepted response. Both assume fresh ideal L4 attempts, the [filter and sampler bounds](orbit.md#sampling-law) and the [direct 30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94). The proof still occupies **73,231 bytes**.

The main question remains open. For a root and ordinary query fixed before setup, we need to bound the mass reaching high-energy histories under the actual first-success rule. A worst-case legal input and a typical reached history pose different questions. The bounds below use [Theorem 10.9, equation (154)](../refs/akita.txt#L4526). They make no assumption that the stronger [per-history premise](../refs/akita.txt#L10568) holds.

## What can be decided before the L3 search

Let $H$ be exhaustion of L3, or a later arrival at L4 followed by exhaustion there. The next three statements are conditional on a reached L3 input. Each holds even if that input depends on the entire reused setup. We number the root L0.

| Sufficient condition on the physical L3 input | Upper bound on $\Pr(H)$ |
|---|---:|
| At most four occupied rows and 103 occupied columns, with arbitrary legal values in the rectangle | $2^{-179}$ |
| Six or fewer occupied rows and absolute coefficient sum at most 13 per column across those rows | $2^{-237}$ |
| Two arbitrary nonbinary rows on at most 66 columns in the suffix band, plus any binary compression suffix, with the rest zero | $2^{-182}$ |

[Preselection argument and more cases](prefix.md) · [Integer calculations](prefix.log)

There is also a **joint** bound below $2^{-170}$ for reaching L3 in either of two [monomial families](adaptive.md) and then incurring $H$. One permits arbitrary signed monomial positions in up to 179 slots of each full row and 198 of the short row. The other permits occupation of all 5,904 slots with a prescribed reference position in each, allowing up to eleven changes of position **anywhere in each row**. The support and signs may depend on setup. This calculation includes the exceptional setup probability. It does not divide by the chance of reaching either family.

## Where the general case stands

1. [Symmetry and encoding](orbit.md) give the uniform fixed-input bounds. The earlier [moment comparison](../fullrank/retries.md) becomes vacuous at 24,980,000. With the same maximum tilt the new exponential bound uses 25,029,000. A separate count reaches 25,033,103.
2. [Correlated rows](cut.md) can also pass above this threshold. For example, a synthetic tensor of energy 25,557,798 gives at most 13,929 parts per billion. A second tensor with the same energy leaves only the trivial bound of one. Neither example is claimed reachable.
3. [First-success accounting](selection.md) reduces the joint problem to the reached L3 exhaustion probability and a **single raw** L3 proposal cost. It preserves dependence between rejection and the candidate passed to L4. The second quantity remains to be estimated for general fixed roots.
4. [Weighted work](progress.md) separates the covered cases from the missing probability over the remaining histories.

## Verification

Run `bash admissionlaw/replay.sh --local` from the research root. Omit `--local` to include the [preceding chain](../sidelaw/replay.sh). This requires Python 3.10 or later, C++17 with 128-bit integers and the pinned Lean 4.36.0 and Mathlib build. Override `LEAN_EXE` and `MATHLIB_PACKAGES` to select their locations.

* [35 Lean lemmas](AdmissionLaw.lean) include orbit counting, repeated squaring, moment implications, the selection bound and integer budgets. [Audit](Audit.lean) and [axiom report](axioms.log) cover these lemmas only. The identification of the actual sampler, Fourier identities, probabilistic hypotheses and tail computations still require mathematical and software review.
* [Independent checks](checks.py) compare the signed shell formula with a generating function, compute a carry-free seventh power, test every exponent difference and run two direct 512-transform checks. [Prefix checks](prefix.py) compare every colex prefix in a seven-site model with enumeration. [Direct negacyclic dot products](direct.cpp) check all six synthetic Gram calculations. [Results](controls.json) retain the cases in which the new method is inconclusive.
* No prover code, witness rule, verification test, parameter, challenge law or nonce count changes. All comparisons and classifications happen in the analysis. No statement concerns the distribution from a particular deterministic hash seed.

## Ideas from IACR Graphify

The [five records](graph.json) bind the queries and pages to one snapshot and include the PDF digests. These were leads for the argument. Their probability assumptions differ from Akita's.

* [LatPRE: Compact Lattice-Based Proxy Re-Encryption with Security against Honest Re-Encryption Attacks](https://eprint.iacr.org/2026/2964), [indexed page 9](http://192.168.1.112:8765/v1/papers/2026/2964/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=9). Conjugate frequency blocks suggested using exactly 64 representatives.
* [Secure Noise Sampling for Differentially Private Collaborative Learning](https://eprint.iacr.org/2025/1025), [indexed page 34](http://192.168.1.112:8765/v1/papers/2025/1025/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=34). The orthogonal sign transform in Algorithm 10 suggested averaging eight signs per rotation.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections](https://eprint.iacr.org/2026/2146), [indexed page 27](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=27). The fourth-moment expansion in Lemma 7 suggested computing the moments of the actual weight-31 law before combining projections.
* [Orthus: Practical Sublinear Batch-Verification of Lattice Relations from Standard Assumptions](https://eprint.iacr.org/2026/398), [indexed page 47](http://192.168.1.112:8765/v1/papers/2026/398/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=47). Appendix H.1 treats independent binomial coordinates. Its characteristic function cannot be substituted for the fixed-weight filtered law. The cut argument instead uses independent whole masks.
* [On the Expected Number of Iterations in ML-DSA Signing: A Complete Accounting of the Rejection Conditions](https://eprint.iacr.org/2026/2456), [indexed page 11](http://192.168.1.112:8765/v1/papers/2026/2456/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=11). The count conditional on surviving the earlier test motivated keeping the accepted draw and downstream cost in the same expectation.
