# Evidence and reproduction

## What the checks cover

Run from the ArkLib worktree with its populated Lake cache, Lean 4.36.0, Python 3 and a C++17 compiler. Each script creates temporary files and removes them on exit. Use LEAN_EXE if the pinned Lean executable is outside the default elan directory.

~~~sh
export MATHLIB_PACKAGES="$PWD/.lake/packages"
cd research/akita-completeness
shasum -a 256 --check --quiet manifest.sha256
bash variance/replay.sh
bash variance/projection.sh
bash variance/perturb.sh
~~~

The [main run](replay.log) rebuilds the earlier data with the [pinned schedule](../refs/schedule-catalog.tsv#L94), including the base-8 first response. It checks hashes of the physical sources, witnesses, opening bases, response bounds and traces, plus parity and spectral tables where used. It reconstructs the free setup indices with [the earlier exposure scan](../reference/profiles.cpp), chooses local prices and compares all 13 [records](results.tsv) byte for byte. The inputs come from the same reference tape as the [earlier calculation](../harmonics/README.md). The choice of rule was informed by these examples.

* [access.py](access.py) searches for separate two-by-two minors in the two residue fields. It evaluates signed negacyclic coefficients and projects them with the two square roots of $-1$ modulo $2^{32}-99$. [verify.py](verify.py) recomputes the pairs by full polynomial multiplication using [minors.py](../reference/minors.py). It checks the allowed addresses, both projections, the list of all 20,032 same-row pairs and the hashes of the free indices, minor witnesses and local choices.
* [integrate.py](integrate.py) assigns the exact digit counts to rounded centers and computes the first two moments on the digit grid. [verify.py](verify.py) bins the counts a second way, computes the fourth centered moment for the lower variance bound and rechecks 91,358 prices with [rational tangent bounds](../powers/review.py). It checks the [spread table](spread.tsv) and recomputes the rejection bound with one rational numerator before rounding. Both calculations share the [grid count recurrence](../reference/prices.py), the earlier moment inputs and the same proposed choices. They test different arithmetic paths, with those common dependencies.
* [compress.py](compress.py) contracts the rows explicitly along the weights $1,j+1$, then checks each individual and all 20,032 pairs again in both fields. The [table](project.tsv) counts the remaining uniform ring elements and field words. The [mathematical argument](projection.md) explains why no higher rank is required for these moments.
* [perturb.cpp](perturb.cpp) rebuilds the history after deterministic changes to all selected setup slots and after changes along the two directions. It compensates at offset 440 for the three periodic inputs. In each run it asserts equality of the stored earlier arrays S, T, d0, d1, S2, Z and E and checks exactly which T2 images changed. In each mode 1,985 images changed and 1,915 stayed fixed across the 13 inputs. See [changes](changes.tsv) and [output](perturb.log). These are regression checks on two perturbations per input. The argument for all changes uses the [ordinary](../reference/argument.md#3-a-way-to-expose-less-setup-for-any-root) and [paired](../reference/argument.md#4-a-second-exposure-for-full-support) exposure proofs.
* [controls.py](controls.py) checks that equal image rows incur a covariance charge, an extra pivot removes it, a hidden digit has no effect on the visible charge and a visible digit does. It checks small finite distributions for the density comparison and tests the scalar inequality on both sides of $K-A=0$.

## Lean scope

All 27 reported declarations passed with only standard Lean axioms. The [first audit](axioms.log) contains 23 declarations and the [projection audit](projection.axioms) adds four. The [projection run](projection.log) checks the latter separately. These experiments live outside the ArkLib build targets.

| File | What is checked | Key hypotheses |
|---|---|---|
| [RowPairs.lean](RowPairs.lean) | Two-coordinate solution, uniform images of surjective additive maps, product averages and column placement | Nonzero determinant, finite uniform coordinates, actual index ranges |
| [GroupMoments.lean](GroupMoments.lean) | Weighted Cauchy–Schwarz, density comparison, covariance cancellation and fourth moment expansion | Normalized finite weights, bounded density and the stated centering or factorization |
| [PriceVariance.lean](PriceVariance.lean) | One-sided bound, mixed price, conversion to the 1% criterion and variance decomposition | Pointwise retry inequality, nonnegative weights and penalties, bounds on the first two moments |
| [Projection.lean](Projection.lean) | Invertible change of variables, linear contraction, line size and union-bound arithmetic | Distinct weights, a field, a nonzero pivot for line counting and the field size lower bound |

The mapping from the honest prover to the conditional law, the CRT and layout argument as a whole, the validity of the earlier price certificates, the numerical loops and the conclusion for the saved observations still rely on written reasoning and executable checks. The archive contains no end-to-end Lean completeness theorem. An ArkLib library validation checks its own modules separately.

## Papers found with IACR Graphify

The [search record](graph.json) contains the queries, snapshot, claim identifiers, PDF digests and exact page links. The linked pages were checked against the corresponding local PDFs. They suggested proof strategies. None of the bounds here assumes a theorem about the distribution of Akita witnesses from another paper.

* [Multivariate Commitments and Signatures with Efficient Protocols](https://eprint.iacr.org/2025/2035) ([page 39](http://192.168.1.112:8765/v1/papers/2025/2035/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=39)), Lemma 6, solves for two coefficients after the others are fixed. For Akita, distinct indices alone cannot ensure independence. We check the two component determinants and charge a covariance term on failure.
* [Exact Error Analysis for Blind Rotation in Fully Homomorphic Encryption](https://eprint.iacr.org/2026/269) ([page 56](http://192.168.1.112:8765/v1/papers/2026/269/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=56)), Appendix M, separates the second moment through a shared key and conditional independence. Here the argument retains the shared setup within each row. It obtains only the pair laws needed for the sum of costs.
* [Rare-Event Decorrelation for Linear Tests of Low-Complexity Pseudorandom Functions](https://eprint.iacr.org/2026/2357) ([page 18](http://192.168.1.112:8765/v1/papers/2026/2357/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=18)), discussion before Lemma 5.2, explains why conditioning can lose cancellation in signed averages. We compare the nonnegative centered square of each whole group under the two laws, keeping its cross terms together.
* [Formally Verified Correctness Bounds for Lattice-Based Cryptography](https://eprint.iacr.org/2025/1562) ([page 10](http://192.168.1.112:8765/v1/papers/2025/1562/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=10)), section 5.1, separates distribution operations from bounds on their accuracy. We keep exact multiplicities through the grid-to-price map, then bound the effect of the field restriction. See also the [authors’ copy](https://kannwischer.eu/papers/2025_ec_lattice_bounds.pdf#page=10).
