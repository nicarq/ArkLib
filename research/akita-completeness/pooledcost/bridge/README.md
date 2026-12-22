# Charging 198 images before the remaining probability test

Fix the admitted request and ordinary query before the [shared ideal draw](../../historymass/README.md#experiment). We keep the [73,231-byte schedule](../../refs/schedule-catalog.tsv#L94), original labels, repeated reads, six radix-eight slots, first successes, guards, stops and all 4,096 attempts. Write $H_3$ for reaching L3 and exhausting those attempts. Use integrals on the **reached L2 measure**, without division by its mass. For every such input we obtain
$$
 \Pr[H_3]\le 10^{-9}+\frac{200}{199}
       \left(\frac1{65536}+X+0.000841939+Z\right). \tag{1}
$$
Here X is the [response fee](../separate/split.md), the integral of $\min(1,\Phi(\mu))$ with the same exceptions as in [the single-prefix inequality](../separate/prices.md). The new fee Z depends only on a centered sum from **102 images**. The bound needs no rank or independence assumption on the request. **The sufficient estimate $X+Z\le0.003122801$ remains open.**

## What to measure

Take the five classes, multiplicities $m_i$, prices $b_i$ and column counts $n_i$ of [the original image calculation](../separate/prices.md#two-measured-quantities). Use the five reference values
$$
 10^6\nu=(1130349,480483,485833,465368,1262333),\qquad
 B=\sum_i n_i\nu_i/512=19190611/32000000.
$$
These are the individual digit-grid means rounded up to millionths and their weighted average. For an image j with its eight plane energies $e_{jt}$ in class i, put
$$
 z_j=\frac1{512m_i}\sum_{t=0}^7(b_i(e_{jt})-\nu_i).
$$
The assignments are the [132 whole images and eight split ones](../../halfrows/README.md#the-price-of-140-images), [36 other window positions](../../interiors/price.md) and [22 further response positions](../centered/rows.md). Let C sum these 198 scores. Let R sum the other 102, four in each of blocks 0–5, 10 and 11 and all ten in 6–9, 14, 15 and 29. Then the actual score satisfies $A=B+C+R$. These definitions use the five new classes even where the older [centered estimate](../centered/README.md) uses four.

Extend the [image function](../separate/split.md#an-additive-comparison) $\Psi$ by zero to negative inputs. In (1), use
$$
 Z=\int\min\{1,\tfrac14\Psi(4(B+R-0.45))\}.
$$
Thus the 102 scores enter as a **signed sum before applying the fee**. No independence among them, or between this sum and the response, is used.

## Other choices

For a fixed pair $(u,a)$ from [the table](allowance.log), replace $0.000841939$ by $K_{u,a}$ and Z by
$$
 Z_{u,a}=\int\min(1,F_{u,a}(R)),\qquad
 F_{u,a}(r)=
 \begin{cases}
 (1-u)\Psi((B+r-ua)/(1-u)), &u<1,\\
 44(B+r-a)_+, &u=1.
 \end{cases}
$$
Every row gives a separate inequality. Choose once for the full integral. The first numeric block gives K as the total rounded up in parts per billion. It rounds the individual columns separately, so their displayed sum can be larger. Later blocks give the remaining allowance, a sufficient pointwise cap on R in millionths and the resulting probability upper bound in billionths if $R\le0$. The block marked `response 0` gives the combined budget for X and Z. The cap and probability in that block assume X vanishes.

| Fixed pair | K | Sufficient $X+Z_{u,a}$ | Sufficient $Z_{u,a}$ at $\Delta\le47$ | Sufficient $Z_{u,a}$ at $\Delta\le19$ |
|---|---:|---:|---:|---:|
| .75, .600 | .000841939 | .003122801 | .001658852 | .002062594 |
| 1, .698 | .002480094 | .001484646 | .000020697 | .000424439 |
| 1, .710 | .002826351 | .001138389 | — | .000078182 |

The last two columns use only the respective [rank conditions on X](../strips/README.md). For example, at $\Delta\le47$ we get
$$
 \Pr[H_3,\ R\le0.09829340625]\le0.003979199.
$$
At $\Delta\le19$ we have $\Pr[H_3,\ R\le0.11029340625]\le0.003921425$. Indeed restrict the prefix in [the proposal comparison](../separate/prices.md), use nonnegativity to keep the original X and K, and take the rows with $u=1$. For the full event the reached mass above the indicated threshold bounds Z, since its integrand vanishes below that threshold. These mass estimates remain to be proved.

## Evidence

[The derivation](comparison.md) gives the finite-dimensional inequalities and the comparison with the actual law. [BridgePrice.support, combine, sufficient and cutoff](../pool/modules/BridgePrice.lean) prove the weighted line inequality, integration and numerical implications in Lean under the displayed hypotheses. The probability comparisons are written arguments. The [schedule](schedule.py), [group](groups.py) and [integration](allowance.py) checks use integers and rational numbers. Run `bash pooledcost/check.sh --kernel` from the research root for the input construction, arithmetic, pool and type checks.
