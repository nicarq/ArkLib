# Separate response and image bounds for the retry probability

For the [fixed honest request](../../historymass/README.md#experiment), use the original setup, early stops, 73,231-byte schedule, six radix-eight slots at the root, shared masks, opening point and 4,096 attempts. The **unrestricted 0.004 goal remains open**. We give an inequality for all requests, a bound on its response term for one class of requests, and a separate comparison that would suffice for the image term.

Use the original reached L2 prefixes h including the entire setup. Their weights w sum to at most one. Put
$$
 X=\sum_h w_h\min(1,\Phi(\mu_h)),\qquad
 Y=\sum_h w_h\min(1,\Psi(A_h)).
$$
Here $\mu_h$ measures the sixth power of excess response energy on one prospective proposal. $A_h$ averages the prices of all 2,400 actual image planes already fixed at h. See [the definitions and pricing inequality](prices.md) and [the two functions](split.md). Neither fee uses the multiplier in [the older test](../law.md).

**Every fixed admitted request and ordinary query** satisfies
$$
 \Pr[H_3]\le 10^{-9}+\frac{200}{199}
    \left(\frac1{65536}+X+Y\right).
$$
It is sufficient that $X+Y\le0.003964740$. This is a target for the original masses, including selection before L2. There is no independence hypothesis on X and Y or on different columns.

Let $\Delta$ sum the two deficits of the root digit matrix from rank 1,024 in the two large fields. [The response estimate](response.md) gives the following results without requiring either rank to be preserved on a suffix. The integral bounds use parts per billion. The last column is a bound on a joint event with the displayed prefix test.

| Hypothesis | Upper bound on X | Sufficient bound on Y | Prefix test | Joint probability of $H_3$ and the test |
|---|---:|---:|---:|---:|
| $\Delta\le47$ | 1,562,236 | 2,402,504 | $A_h\le.749$ | 0.003994222 |
| $\Delta\le19$ | 1,060,207 | 2,904,533 | $A_h\le.782$ | 0.003984759 |

[One additional comparison](images.md) would give $10^9Y\le1526961$. **Only under that extra condition**, the total probability is at most **0.003120058** for $\Delta\le47$ or **0.002615506** for $\Delta\le19$. An estimate on Y itself suffices. The stronger comparison on each image separately has not been established for those rank classes.

## Checks

[SeparateRetry](../pool/modules/SeparateRetry.lean) proves the chord and division inequalities, the split into two charges and the numerical implications on rational lists with the displayed hypotheses. It uses the accepted retry module. The physical comparisons, character estimates, sorting and price certificates are written and executable calculations.

From the research directory, `bash pooledcost/check.sh --kernel` uses the [driver](../../leanpool/experiment.py) to build the [point schedules](../balanced/README.md) and signed moment inputs from source. It compares the [price check](offers.log), [response profiles](profiles.log), [image reference](eight.log) and [final integration](separation.log) against the saved outputs. No fit to a sampled prefix or floating optimizer enters the check.
