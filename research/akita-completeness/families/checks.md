# Reproduction and limits of verification

From the ArkLib worktree with Lean 4.36.0, the populated Mathlib cache, Python 3.11 or newer and a C++17 compiler, run

~~~sh
export MATHLIB_PACKAGES="$PWD/.lake/packages"
cd research/akita-completeness
shasum -a 256 --check --quiet manifest.sha256
bash families/check-lean.sh
python3 -B families/controls.py
bash families/replay.sh
~~~

The two shell scripts create and remove temporary work directories. Set LEAN_EXE if the toolchain is outside the standard elan directory. The direction hashes use little-endian 32-bit coefficients, as generated on the tested arm64 machine. The C++ checks use the existing Clang support for 128-bit integers. The probes use deterministic local seeds. None of the auxiliary directions or randomness is sent by the prover.

## Numerical checks

* [replay.sh](replay.sh) stages the [earlier model](../reference/model.py) with the corrected first-response radix 8 and rebuilds three repeated dense inputs. It checks source and moment hashes against earlier records. [generate.cpp](generate.cpp) generates the short directions. The [hashes](directions.sha256) bind the exact inputs of the product and rank tests.
* [preserve.cpp](preserve.cpp) checks the 109 row identities, seven ordinary product cancellations and one reduced product for all 132 directions per input. It reconstructs the history after adding a mixture of shifted directions and high-slot changes on the same tape. It compares S, T, resp, f0, f1, d0, d1, S2, Z and E, and requires all 300 T2 images to change. Those three perturbations test the implementation. The [shift argument](setup.md#keeping-the-l1-products-fixed) is what justifies using every shift. Earlier repeated input reconstruction and the product checks share the same field arithmetic.
* [rank.cpp](rank.cpp) tests the 11 signed relations, both 109-by-109 component minors and the remaining 1,744 scalar coordinates. See [ranks.tsv](ranks.tsv). The high-row rank test uses [the prior checker](../reference/minors.py), which uses integer polynomial multiplication and elimination without division. The low rank algorithm uses the [earlier finite-field code](../law/field.hpp) and [scalar elimination](../moving/correct.hpp). Its answers remain computational certificates outside the Lean kernel.
* [prices_all.py](prices_all.py) chooses the offers without inspecting T2 values. [marginals.py](marginals.py) propagates centered integer moments through degree eight. [crosscheck.py](crosscheck.py) bins counts from the other endpoint of each price interval, checks the slopes by rational tangents, multiplies scaled exponential generating functions of **raw** moments, centers at the end and evaluates both bounds with combined integer numerators. The two calculations share the grid counts, the recorded choices and the earlier moment bounds. See the [complete replay output](replay.log).
* [controls.py](controls.py) checks all paired address ranges, 625 small scalar rank comparisons, both polynomial upper bounds across the price singularity and finite couplings where the original groups are copies of one variable. [Control output](controls.log).

## Lean scope

[The Lean runner](check-lean.sh) compiles the prior weighted Cauchy–Schwarz lemma and the three new files with warnings treated as errors. All 25 new audited declarations use a subset of the standard Lean axioms. [Audit list](Audit.lean), [axiom output](axioms.log) and [run log](lean.log).

| File | What is checked | What the application still needs |
|---|---|---|
| [Uniform.lean](Uniform.lean) | Shift lengths and paired offsets, rectangle arithmetic, cancellation, lifting through the remaining coordinates, affine fiber translations, uniform finite averages and charging exceptional mass | The actual earlier multipliers, exposure order and ranks of the maps |
| [Marginal.lean](Marginal.lean) | Pointwise price conversion, two positive multipliers, weighted products, the full eighth-moment estimate and its threshold arithmetic | A valid earlier price inequality on each input and the six moment bounds |
| [Coupling.lean](Coupling.lean) | Diagonal mass, off-diagonal row sums, disjoint residuals, weighted union bound, truncating to agreement and numerical tolerances | The conditional group marginals and construction of their joint coupling |

The mapping from the prover to these hypotheses uses written reasoning, the earlier [probability calculation](../harmonics/argument.md) and executable checks. No end-to-end Lean completeness theorem follows. These experiments live outside the ArkLib library and test targets. ArkLib's own validation checks the library separately.

## IACR Graphify leads

The [search record](graph.json) records the frozen graph, queries, claims, page URLs and PDF hashes. The page references use the private IACR service. The PDF digests matched and the indicated pages were read. The cited papers motivated the following choices. The Akita calculation does not import their protocol-specific assumptions.

* [Perfect MPC over Layered Graphs](https://eprint.iacr.org/2023/330) ([page 11](http://192.168.1.112:8765/v1/papers/2023/330/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=11)) discusses conditional sampling for an adaptive simulation with linear shares. We retained earlier linear observations and looked for translations inside their solution set. The Akita setup must still be checked against each physical product.
* [Fully Anonymous Perfect Secret-Sharing](https://eprint.iacr.org/2026/2145) ([page 17](http://192.168.1.112:8765/v1/papers/2026/2145/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=17), [page 18](http://192.168.1.112:8765/v1/papers/2026/2145/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=18)) uses a linear system to change a distribution while preserving specified low-order marginals. This suggested checking the particular image groups required by the estimate. Here we solve for setup directions and preserve the actual earlier products.
* [Tight Indistinguishability Bounds for the XOR of Independent Random Permutations by Fourier Analysis](https://eprint.iacr.org/2024/338) ([page 5](http://192.168.1.112:8765/v1/papers/2024/338/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5)) describes a basis-independent formulation of low-order weights. We explored projections onto the variables of each column group. The final bound uses finite group averages and moment inequalities. It requires no Fourier estimates for permutations.
* [Sliced Rényi Pufferfish Privacy: Tractable Privatization Mechanism and Private Learning with Gradient Clipping](https://eprint.iacr.org/2026/321) ([page 36](http://192.168.1.112:8765/v1/papers/2026/321/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=36)) describes maximal coupling for a single record and the mismatch interpretation of total variation. We use a separate kernel on each group of the original dependent vector and sum the mismatch probabilities. No independence of those mismatches is assumed.
