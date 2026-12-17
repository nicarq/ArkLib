# Low response digits across honest folds

[Derivation](argument.md) · [Energy bounds](bounds.tsv) · [Pattern counts](patterns.tsv) · [Replays](results.tsv) · [Audit](axioms.log) · [Graphify search](graph.json)

We keep the **73,231-byte** proof, all nonce limits and the [dense fp32 schedule](../witness/input/fp32_dense.aks). These results apply to the single-group direct route, a fixed honest root and opening point independent of the setup, and the [ideal draw and setup assumptions](../exterior/argument.md#experiment). Write $J$ for reaching L3. Probabilities involving $J$ are joint probabilities, without conditioning on reaching that level.

## What changed

* **Every input.** The first two base-16 digits of an L2 response can agree as a pair at 120 of the 128 coefficients of any active position with probability below $2^{-53}$ over the search, including the union over 1,024 positions. The pair may be chosen after the draw and all higher digits may differ. The [counting proof](argument.md#reading-a-mask-from-low-bits) works with a normalized window of three consecutive bits and generalizes to all four early folds. It also bounds families of prescribed mixed patterns.
* **Every L2 prefix.** For each coefficient the expected square of the middle digit is at most 24.98 for a fresh proposal and 25.1 under the first passing coefficient draw, whenever it succeeds. [This estimate](argument.md#the-middle-digit) accounts for the carry from the low digit. It is only a first moment.
* **Roots with two active rows per class.** Let $U$ be the energy in the entire lowest plane of the L2 response stored in S3. Divide by $1024\cdot224$ to obtain the weighted mean square. The probability of $J$ and that mean exceeding **27** is below $2^{-40}$. At **32** it is below $2^{-53}$. The maximum allowed by the digit interval alone is 64. The [root test](argument.md#which-positions-are-covered) needs no rank assumption. Two identical earlier rows can qualify. At least 2,309 active root digit columns always suffice. Both scattered examples pass with just 56 entries each.
* **Every fixed root, with adaptive coverage.** The new residual score $G$ omits the low cells supported by two earlier rows in their class. It charges all binary compression cells at their maximum. The [calculation](argument.md#return-to-rejection) gives
$$
 \Pr[J\land\text{L3 coefficient exhaustion}]\le
 \Pr[J\land G>0.670]+2^{-20}.
$$
For empty coverage the low cells remain in $G$. For full coverage all 1,024 leave the test.

## Limits

The distribution of $G$ remains open. It depends on the middle and top digits, uncovered low cells, partial openings and matrix images. The [previous estimate](../exterior/README.md) removes 90 matrix images and retains the low cells. Its smaller error applies to that different score. Neither proof establishes that we can remove both sets simultaneously. The two tests can also be used side by side, charging the intersection of their failure events and adding both error budgets. Nothing here proves full recursive completeness.

All 11 replays meet the cutoff. Five have full coverage and six have none. These examples helped set the analytic constants. They give no estimate of the probability of a failing history. The [replay table](results.tsv) rounds weighted means upward in thousandths and the score upward in millionths.

## Verification

From the local ArkLib checkout run `bash research/akita-completeness/mixed/replay.sh` with the pinned Mathlib build. The [replay log](replay.log) covers the 17 new Lean declarations, exact integer and rational inequalities, the cosine certificate and independent reconstruction of all 11 raw responses from the earlier masks and physical inputs. The [proof notes](argument.md) specify what is established outside Lean, including the Fourier comparison, the cyclotomic instantiation and the bridge to the concrete schedule.
