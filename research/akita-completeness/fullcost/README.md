# Expected response and L3 exhaustion for a class of fixed tables

For every fixed admitted table and ordinary query satisfying the [input tests](inputs.md) without any E0 rows, on the [honest ideal shared setup](../historymass/README.md#experiment),
$$
 \boxed{\mathbb E[1_{R_2}D]\le45182\cdot10^{-9},
              \qquad \Pr[H_3]\le0.003611069 .}
$$
Here D is the [original pooled response charge](../residualrank/response.md) and $H_3$ means reaching and exhausting L3. The second bound already includes the response. The [73,231-byte plan](../refs/schedule-catalog.tsv#L94), caps, rejection checks and retries are unchanged. These are proofs about the honest law with the input fixed before the setup. They leave other inputs and later folds open.

The [explicit family](inputs.md#explicit-tables-with-equal-or-opposite-rows) includes tables with ranks from 1,001 to 1,024 in both large factors. For every ordinary query it has the even improvement, with **13,895 ppb** for the expected D and **0.003163572** for exhaustion. At the zero ordinary query it satisfies the strongest E0 test, giving **149 ppb** and **0.002453415**.

## Choosing the estimate

All entries below are upper bounds in parts per billion. The [block choices](estimates.md#choosing-the-blocks) are made without reading the new products. The first two lines in each part of the table use the same input conditions. Eleven suffices even if one discards block 22 everywhere. Split keeps that block in 320 columns. The even improvement additionally requires the indicated early support.

| Early support | Rule | E0 rows needed | Expected D | Direct exhaustion | Smaller exhaustion bound |
|---|---|---|---:|---:|---:|
| General | Eleven | None | 112,839 | 4,248,791 | 3,817,681 |
| General | Split | None | 45,182 | 3,611,069 | 3,611,069 |
| General | Twelve | 60 | 7,947 | 3,309,321 | 3,309,321 |
| General | All | 60–64 | 633 | 2,789,883 | 2,789,883 |
| Even | Eleven | None | 33,287 | 3,721,060 | 3,721,060 |
| Even | Split | None | 13,895 | 3,163,572 | 3,163,572 |
| Even | Twelve | 60 | 2,499 | 2,900,807 | 2,900,807 |
| Even | All | 60–64 | 149 | 2,453,415 | 2,453,415 |

For the last column also use [the group estimate](../repairclass/README.md), which adds 3,704,842 ppb to the expected D. The two upper bounds can be minimized after integration.

## Pricing the full proposal

Use the [group laws](../repairclass/opening.md) on a common submeasure, allowing fractional retention weights. In a structural zero group use zero centered deviations in the two denominator estimates. For the positive price weights each cell has its minimum price on such a group, hence is dominated by the grid price. On a uniform branch remove zeros of either half of an output as in [the original multiplier comparison](../signed/credit.md). The remaining nonnegative averages use one projection at a time before first-success transfer. No independence across image groups is used.

With $S,\alpha,M,g,V,\beta_0,\gamma,W_j$ as in [the response definition](../residualrank/response.md), put $x=\alpha(V-M)/g$ and keep $x_D$ from the original multiplier. Let $B=\min(4/5,x_+)$ and $B_D=\min(4/5,(x_D)_+)$. On the common good part with $x\le4/5$, use [the two denominator bounds](../signed/README.md#two-charges-and-their-denominators). Write $Z_j=(M_{*,j}R_i(h_j))^4$ using the [new response moments](estimates.md) and [original tariff](../jointcost/README.md#from-the-actual-raw-proposal-to-a-fourth-norm). They give
$$
 \begin{aligned}
 D&\le \frac{\gamma\beta_0}{g}
     \sum_j W_j\frac{(Z_j-1)_+}{1-B_D},\\
 \Pr[H_3\mid h_2]&\le
 (1-g/(5S))^{4096}+
   \frac{\gamma\beta_0}{g}\sum_j W_j\frac{Z_j}{1-B}.
 \end{aligned}
$$
The second probability starts from the reached prefix before L2 selection. The first inequality uses the original positive part after the conditional raw mean and subtracts the credit only once. The second uses a chord directly on the exhaustion probability. The image comparisons give step bounds on the decreasing prices and both inverse denominators. Use [the finite tariff and majorization inequalities](../signed/README.md#combining-dependent-prices) for the response norm and high center. Sum the integrals on the physical shapes with their actual multiplicities, allowing all terms in each product to be dependent.

Pay the following exceptional masses once. The [arithmetic](placements.py) sums before rounding.

* Use $2^{-59}$ for the group comparisons and $2^{-2000}$ for the zero halves on the uniform branches.
* The [input conditions and opening calculations](inputs.md) allow $2^{-94}+2^{-60}$ for certificate failures, and less than $425859\cdot10^{-15}$ for opening exceptions including selection.
* Use less than $2^{-46}$ for the parity correction in [the moment argument](estimates.md#low-digits-carry-and-opening).
* By [the direct 24th moment](../signed/README.md#image-costs-on-the-prefix), $x>4/5$ costs at most $(202690/800000)^{24}<49\cdot10^{-16}$.

The sum is below $427\cdot10^{-12}$. Pay that amount at one for exhaustion, plus $2^{-490}$ for the retry term. For the expected D pay it at $5\gamma S/g$. These charges are included in the table.

## Replay

Run `bash check.sh` with Python and NumPy. The [layout and constants](placements.log) and [independent checks](independent.log) cover the 512 columns, input family, late gains, all 117 Gaussian moments, colex layer counts, fourth-moment coefficients and opening witnesses. The [price calculation](price.py) uses 48 distinct moment profiles and 102 integrations. It also checks every integral against [the reverse calculation](../signed/control.py) at finer precision. Both give the same [eight pairs of ceilings](price.log). The earlier [joint](../jointcost/check.sh) and [signed](../signed/check.sh) replays check the original coefficients and finite Lean inequalities separately. The probability arguments and their application here are written proofs.
