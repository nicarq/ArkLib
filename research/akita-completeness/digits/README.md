# Joint low and middle digit concentration

[Proof and hypotheses](argument.md) · [Tail bounds](bounds.tsv) · [Observed energies](results.tsv) · [Lean audit](axioms.log) · [Graphify searches](graph.json) · [Replay](replay.log)

We keep the **73,231-byte** proof, the nonce limits and the direct [fp32 schedule](../witness/input/fp32_dense.aks). The following bounds use the [ideal setup and first-passing model](../exterior/argument.md#experiment). All probabilities include reaching L3. No claim conditions on an already successful history.

## What is controlled

At each coefficient of the L2 response let $x$ be its balanced base-16 low digit and $y$ the next digit **after the carry from $x$**. Write $L,M,O$ for the weighted averages of $x^2,y^2,x^2 y^2$ over the same coefficients. The weights repeat $1,2,2,2$ as in the physical packing. The product $O$ measures overlap of large squared digits. It can differ from $LM$.

For each row of the table, the probability of reaching L3 and **exceeding any one** of the three limits is below the last column.

| Sufficient condition | $L$ | $M$ | $O$ | Failure bound |
|---|---:|---:|---:|---:|
| Two triples of full-rank row windows | 25 | 32 | 1,024 | $2^{-20}$ |
| Same test separately on even and odd rows | 25 | 35 | 1,024 | $2^{-20}$ |
| Each of six windows has full rank separately | 25 | 48 | 2,048 | $2^{-19}$ |
| Six active rows in each of eight classes | 25 | 52 | 2,112 | $2^{-20}$ |
| Two active rows in each class | 25 | 54 | 2,112 | $2^{-20}$ |

[Geometry](argument.md#where-the-randomness-comes-from) defines the windows, the two CRT rank tests and the scope of these events. Without an a priori guarantee of rank the event includes passing that rank test. The last two rows allow identical setup images. They also apply to the covered part of **any** fixed honest root, counting uncovered positions as zero with the original denominator. This leaves the actual energy of uncovered positions to be bounded separately.

The [root-only argument](argument.md#root-only-guarantees) proves the second row for a family of varying, potentially highly repetitive roots supported in a single common base-128 source plane. Each of 49 rows needs a designated active column with a small enough coefficient valuation. It allows the constant and alternating families. The arithmetic charges possible missing pivots. We check a full-field example by a separate rank calculation at its observed draw.

## What changed

A product over positions uses one Fourier mode per position. This makes it possible to keep the same challenge mask over all positions, the actual carry and the shared setup. The bound handles $x^2+y^2$ and $x^2y^2$ directly. For example, under the parity test the probability of reaching L3 with $O\ge1024$ is below $2^{-21}$. The simultaneous table also uses the [earlier low-digit estimate](../mixed/bounds.tsv). The three tests can be arbitrarily dependent.

[Eleven saved executions](results.tsv) reproduce their previous witness hashes. The observed middle means range from 5.532 to 21.518. The weighted empirical covariance of squared digits ranges from −1.799 to +5.515. The three cyclic inputs have rank 15 in both CRT components on their recorded L0 draws. These observations check the interpretation of the proof and are not probability estimates.

## Remaining gap

The [L3 rejection score](../mixed/argument.md#return-to-rejection) depends on which cells share each physical column with setup images, high digits and partial openings. Global mean constraints alone do not control that nonlinear score. Six saved inputs have no coverage under the two-row test. A general proof still needs to charge those cells and establish how often the resulting column scores are too large. This work neither establishes completeness for arbitrary roots nor changes the prover.

Run `bash research/akita-completeness/digits/replay.sh` from the local checkout with its existing Lake cache. The script checks nine Lean declarations, recomputes the finite estimates, rebuilds the recorded histories and verifies the cyclic ranks. [Verification scope](argument.md#verification-scope) separates the Lean proofs, integer certificates and mathematical arguments.
