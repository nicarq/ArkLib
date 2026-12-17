# A column bound for the original L3 rejection check

[Argument and hypotheses](argument.md) · [Exact budget](budget.tsv) · [Observed scores](results.tsv) · [Axiom audit](axioms.log) · [Graphify record](graph.json) · [Replay](replay.log)

The [direct fp32 schedule](../witness/input/fp32_dense.aks) still produces a **73,231-byte** proof. The bounds use the original 4,096 attempts, the same challenge sampler and the existing digit representation. They apply to coefficient rejection at L3. The complete recursive completeness claim remains open.

## Two results

**At a fixed history.** If every one of the 512 physical columns has total squared energy at most 51,500, the probability of exhausting all L3 coefficient attempts is below $2^{-50}$, assuming fresh ideal attempts. This needs no rank or distribution hypothesis on that history. The [new table](table.txt) also permits unequal column energies.

| Common column energy limit | Earlier bound on one rejection | New bound |
|---|---:|---:|
| 43,000 | 0.377242 | 0.191215 |
| 46,000 | 0.760182 | 0.360800 |
| 50,000 | 1 | 0.762698 |
| 51,000 | 1 | 0.909443 |
| 51,500 | 1 | 0.991484 |

The table rounds probabilities upward. The gain comes from conditioning on which squared magnitudes the sampler selects and bounding the remaining signed sum in descending order. The calculation allows the same masks to be reused across all columns.

**Across honest histories.** Fix any honest root and ordinary point independently of setup and coins, in the [earlier ideal model](../exterior/argument.md#experiment). Let $J$ mean reaching L3. The calculation now accounts for covered low digits **and** setup images in one inequality. It keeps the measured middle digits after their actual carries, the high digits, partial openings, uncovered low digits and the remaining images together.

For each column, form $B_j$ by replacing the covered low cells with 4,928, covered image cells with 4,816, and binary cells with 224. Keep the remaining energies unchanged. These are analytic charges. The [coverage rules](argument.md#what-remains-in-a-column) do not inspect the values being replaced. Set
$$
 W = \sum_{j<512}\big(B_j-b_j\big)_+^2,\qquad
 b_j=\begin{cases}49000&j<80,\\44500&j\ge80.\end{cases}
$$
The first 80 columns have both partial openings and an extra image. Write $W_{90}$ for this statistic with 90 T2 polynomials covered. Then
$$
 \Pr[J\land\text{L3 coefficient exhaustion}]
 \le \Pr[J\land W_{90}>10^9]+2^{-21}.
$$
Under the [root tail rank test](../carry/next.md#extension-using-a-local-rank-test-on-the-root), there is a second statistic $W_{240}$. The proof can use the better of both tests on each history, with the choice made entirely in the analysis.
$$
 \Pr[J\land\text{L3 coefficient exhaustion}]
 \le \Pr[J\land W_{90}>10^9\land W_{240}>300000000]+2^{-20}.
$$

## Evidence and limitations

All eleven saved histories pass the first test. The maximum $W_{90}$ was 90,001,405. Among four histories with the rank guarantee the largest $W_{240}$ was 37,147,993. In the field example the previous bound on a single rejection was 0.602817 and the new one is 0.286130, rounded up. These are upper bounds. The examples do not estimate either probability on the right.

The remaining problem is to control how often the squared excess is large for arbitrary honest inputs. The [previous joint digit result](../digits/README.md) bounds averages over the entire witness. The columns above depend on where large values occur together. Six archived histories retain every low cell. The general argument covers that possibility.

Twelve [Lean declarations](AuditColumns.lean) check the signed-sum induction under its table hypotheses, the antichain argument and the column inequalities. The numerical tables, probabilistic comparisons and links to the schedule still rely on exact computations and written mathematics. Run `bash research/akita-completeness/columns/replay.sh` from the local ArkLib checkout using its Lake cache.
