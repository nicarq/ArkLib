# Charging the probability of exhausting L3 directly

**The unrestricted 0.004 target remains open.** For every admitted input and ordinary query fixed before the [shared ideal setup](../../historymass/README.md#experiment), the probability of reaching L3, meeting **any** test in the first table and exhausting all 4,096 attempts is at most **0.002026239**. The bound applies to the joint event. We have no estimate strong enough for the mass left outside the tests.

This is the direct 73,231-byte plan, including the [six radix-eight root slots](../../reference/README.md#correction-to-the-root-response), all stops, repeated addresses, original mask laws and the common opening point. The tests are mathematical diagnostics. The prover does not compute them. Here we use the retry power directly and keep the original [pooled response charge](../law.md) as a separate calculation.

## What to measure

For each physical column $0\le j<512$, let $s_j$ sum its actual image energies in slots 3312 through 5711 and $m_j$ count those slots. Let $L_j,M_j$ sum the two low and two carried middle energies respectively, on the same L2 proposal. Set
$$
 d_j=s_j+L_j+M_j-19264-4816m_j,\qquad
 T_s=\left(\frac1{512}\sum_j(d_j-s)_+^4\right)^{1/4}.
$$
The column definitions and the [retry calculation](opening.md) use the [actual layout](../../law/prefix.hpp). On the selected L2 masks the event C is the union of the five tests.

| Shift s | Test |
|---:|---:|
| 0 | $T_0\le4272$ |
| 1,000 | $T_{1000}\le3314$ |
| 2,000 | $T_{2000}\le2350$ |
| 3,000 | $T_{3000}\le1380$ |
| 4,000 | $T_{4000}\le406$ |

For the raw comparison take one unselected draw at each of L0 and L1 with the original stops. On reaching L2 use one unselected set of all 30 masks, with the very same set in every column. Extend the low and middle residues through L2 failures. Include no L2 point or high digit in C. Take the residual zero if L2 is never reached. Write $\delta=1/65536$, $F=1000421/995000$, $e=205/10^{12}$. [The combined bound](events.md) gives
$$
 \Pr[H_3]\le e+F\left(\delta+\frac1{500}+
       \mathbb E_{\mathrm{raw}} J\right),\qquad
 0\le J\le 1_{\{R_2,\ C^c\}} .
$$
The residual J is a graded charge defined in [events.md](events.md#keeping-the-amount-of-the-excess). One may replace it by the indicator on the right. A raw expectation of **0.001963066** suffices. This question has no separate image charges. All 300 images enter through their observed energies.

## Other sufficient conditions

The [exact calculation](thresholds.log) gives the following choices. In any one row of the table A is the column average of $(d_j-s)_+^4$ at the displayed shift, zero before reaching L2. The third column gives a sufficient upper bound on $(\mathbb E_{\mathrm{raw}} A)^{1/4}$ for the 0.004 target. To retain a cap instead, put $u$ equal to that third column plus 713. The last column bounds the allowed raw expectation of
$$
   \min\left(1,\frac{u^3 A}{(u-713)^3 B^4}\right).
$$
Each test is sufficient on its own. These are targets for unproved averages.

| Shift s | Scale B | Sufficient fourth root | Sufficient capped expectation |
|---:|---:|---:|---:|
| −966 | 8,298 | 1,369 | 0.002605884 |
| 34 | 7,326 | 1,125 | 0.002426120 |
| 1,034 | 6,346 | 879 | 0.002189209 |
| 2,034 | 5,362 | 632 | 0.001864372 |
| 3,034 | 4,367 | 382 | 0.001389121 |

With the actual high pair $h_j$ included, a sixth root of at most **3,331** or eighth root at most **4,197** suffices for the corresponding raw moment of $(d_j+h_j)_+$ over the draw and a uniform auxiliary column. Use zero high energy for an invalid decomposition. All comparisons preserve the original reached mass. There is no conclusion here about later searches or a deterministic setup seed.

## Verification

1. [Signed lists](signs.md) and [rounding at fixed total](rounding.md) give a new price for one L3 proposal. It is smaller than the [earlier price](../../slices/support.md) at **1,351** grid entries. At energy 50,000 it falls from 607,809,318 to 548,110,723 in the original units.
2. [The opening comparison](opening.md) applies all 4,096 attempts at the same conditional history. [The high comparison](high.md) integrates the centered conditional fourth moment over the earlier law. [The last step](events.md) combines the bounds.
3. [GridRounding](../pool/modules/GridRounding.lean) checks the exchange inequalities and [RetryGate](../pool/modules/RetryGate.lean) and [GridRetry](../pool/modules/GridRetry.lean) check the survival and opening implications. [CappedRetry](../pool/modules/CappedRetry.lean) checks the capped fourth-moment split and both numerical thresholds under their stated hypotheses. The sampler identification, construction of the support move, analytic moment arguments and finite programs remain separate.

From the research directory, run `bash pooledcost/check.sh --kernel`. The [driver](../../leanpool/experiment.py) rebuilds both signed tables and the six choices of p in an empty directory. It checks [the one-attempt calculation](reprice.log), [the prices on each interval](opening.log), [the independent arithmetic checks](audit.log) and [all resulting thresholds](thresholds.log) byte for byte. Neither a floating optimizer nor a saved intermediate price file is required. The [search record](sources.md) distinguishes the mathematical leads from the comparisons used here.
