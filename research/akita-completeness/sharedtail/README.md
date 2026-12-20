# How often the L3 tests pass under one shared setup

Fix an admitted root and ordinary query before the [ideal setup and honest draws](../directl3/argument.md#experiment-and-target). Write $R_2$ for reaching the L2 search, $H_3$ for exhausting L3 and $F$ for missing the [improved trial](../middlebound/README.md). Count joint mass on the original probability space. Stopping before L2 contributes zero. Nothing is divided by the chance of reaching a stage.

**The general pass rate remains open.** The estimates below quantify the part of the risk we can now control. The [73,231-byte schedule](../refs/schedule-catalog.tsv#L94), masks, retry count, points and proof format are unchanged.

* For every fixed request, [the first bound](#a-test-that-reads-only-160-images) gives a frequency estimate without reading the 140 designated outputs in its sufficient condition. It uses a second valid offer in addition to the earlier trial. At budget 437,619,668,067 the joint miss costs at most 964 parts per billion (ppb). The probability of exceeding that budget still needs a bound. In fact the six [older maximum-placement prices](../halfrows/placements.log) are all above it.
* [The second bound](#the-original-trial) applies to the original trial itself. It gives both a frequency estimate and a new expectation target for the case where a hard cutoff loses too much. It uses a signed adjustment. The adjusted cost can still depend on all outputs.
* [The block-14 calculation](block14.md) bounds another ten outputs jointly for a class of roots selected by a rank test. This includes the identity example and allows dependencies in the exposed rows. This extension uses a moment of one linear score. It does not supply ten additional independent uniform laws.

## The shared probability calculation

Use the [same local comparisons](../halfrows/README.md#the-price-of-140-images) on one early proposal per fold. Choose the row lists by those rules before seeing the corresponding outputs. There are 23 groups of whole images (132 images) and eight additional images, each with two separately comparable halves. A group with zero source gives zero deviation. Drop other restrictions separately on each **nonnegative** charge. On a nonzero good fiber compare that group to its own full grid of independent uniform balanced digits. For half groups the statistic is an average of two contributions on doubled energies. Use half the scale, threshold and contribution on each half, so the common normalized bound applies twice at half weight.

Use the [earlier selection and field density comparison](../halfrows/README.md#the-price-of-140-images)
$$
 D=\frac{251}{250}\frac{q}{q-99\cdot1280},\qquad q=2^{32}-99.
$$
The largest group uses 1,280 field words. The first factor is for L0 and L1. L2 selection is already in the trial. The rank and activation tests use observations available by L2. We retain their earlier $2^{-76}$ allowance even though it also allowed a later transfer. For a nonzero source, silently identifying an output of all zeros with an inactive image costs at most $140D/16^{512}$ by testing the first half alone. These exceptions together fit $2^{-75}$. No single conditional law given every observation is used.

### A test that reads only 160 images

Let $P$ denote the integer trial total, $K=510361600000$, $t=623/625$, $r=3997/10^6$, $\gamma=200/199$. Use the [cell prices, source compensation and cutoffs](../halfrows/README.md#the-price-of-140-images) defining $T_{140}+D_{140}=V$. They use the actual 160 other images and source bounds. The source estimates must be valid before drawing the prospective L2 proposal. The improved estimates may be used with the split remainder cap 4,710 and its second moment, or any valid offer meeting the [energy comparison](../directl3/images.md#separating-one-cell-from-the-rest-of-a-column). Use the smallest valid source compensation determined from those inputs alone.

Let $X_i$ be the deviation of each designated group's clipped price from its rounded reference mean. On a zero source use zero. Outside the cutoff and rank exceptions, the existing intercept is at most $\alpha(V+\sum_i X_i)$ and the penalty contribution at most $\gamma\beta(V+\sum_i X_i)$ with $\alpha=3/5$, $\beta=37/25000$. We overpay the nonnegative source compensation on the intercept. Therefore either $P<K$ or
$$
 V+\sum_i X_i < L=\frac K{\alpha+\gamma\beta/r}=524988622866.48\ldots
$$
suffices for conditional L3 exhaustion at most $r+t^{4096}$. Let $F^+$ denote missing both offers, including failure of the cutoff needed for the second. The prover runs neither test.

For each group independently choose constants $a_i$ and $s_i>0$ with reference $\mathbb E\exp((X_i-a_i)/s_i)\le\delta$ for every possible placement and zero source. If $\sum_i X_i>\sum_i a_i$, the sum of $s_i\exp((X_i-a_i)/s_i)$ exceeds $\sum_i s_i$ by the exponential tangent inequality. Taking expectations costs $D\delta$ regardless of how the groups overlap. See [allocated](SharedTail.lean). If $v+\sum_i a_i<L$, we obtain
$$
 \Pr[R_2,F^+]\le \Pr[R_2,V>v]+D(\delta+1056\Pr[X>7616]+128\Pr[Y>9000])+2^{-75}.
$$
Here $X,Y$ are the [full and doubled-half reference energies](../halfrows/README.md#the-price-of-140-images). [blind.py](blind.py) optimizes the scales separately, rounding the deviations up to multiples of 10,000 price units and checking every selected threshold by integer arithmetic.

| Upper budget $v$ | Bound on $\Pr[R_2,F^+,V\le v]$ |
|---:|---:|
| 437,619,668,067 | 0.000000964 |
| 467,180,040,903 | 0.001004040 |
| 478,998,301,274 | 0.010040307 |
| 501,045,088,126 | 0.251007416 |

The [first row](blind.log) gives $\Pr[H_3]\le0.003999953+\Pr[R_2,V>437619668067]$. There is almost no slack left for that last probability. This shows the cost of relying on a single cutoff.

### The original trial

Here and below one unit in a probability charge is $10^{-9}$. Let $A$ be the sum of intercepts of the lines attaining the [improved trial](../collective/support.md#a-direct-trial-at-one-history). At a reached history the conditional exhaustion probability is at most $t^{4096}+10^{-9}B$ where
$$
 B=\min\left(10^9,\left\lceil3997000\frac{P-a}{K-a}\right\rceil\right).
$$
Use $10^9$ when $a\ge K$. Take $a$ to be the sum of the floors of the intercepts for $P<K$ and the sum of the ceilings otherwise. Indeed $(K-A)y\le r(P-A)$ for the conditional excess $y$ by the supporting lines. The ratio is decreasing in $A$ below the price threshold and increasing above. See [supportingLine and shiftIntercept](SharedTail.lean). A missing offer can always use the constant price. Use zero for the separately proved zero-root shortcut. In particular $F$ implies $B\ge3997000$.

For each designated image in band $i$ give each of its eight cells of energy $e$ score $w_i(e-4816)$ with $w=(5,3,3,3)$. The coefficients are fixed analysis choices approximating the change in charge per unit energy, with no slope hypothesis. On an all-zero image use zero. Sum by group to get $X_g$ and define
$$
 W=B-\sum_g X_g.
$$
For each group choose $\sigma_g$ one plus the integer square root of the largest grid variance across placements. A whole cell has variance $416\cdot1513/4$ before weighting. A doubled half has twice that variance. Use the split convention above. The scales sum to $S=249693$. The group tangent inequality gives, for $\theta>0$,
$$
 \Pr[R_2,F]\le\Pr[R_2,W\ge3997000-d]+2^{-75}
 + D\,e^{-\theta d/S}\sum_g(\sigma_g/S)\sup\mathbb E_{\rm grid}\exp(\theta X_g/\sigma_g).
$$
The supremum includes the zero source. [frequency](SharedTail.lean) works on the common finite history space, including perfectly coincident events. [score_tail.py](score_tail.py) multiplies the digit factors only inside the relevant local grid.

| Maximum residual, strict | Upper bound on joint mass of a miss below it | Archived entries below it for every placement |
|---:|---:|---:|
| 3,697,000 | 0.499042516 | 60/70 |
| 3,497,000 | 0.137840981 | 30/70 |
| 2,997,000 | 0.000385922 | 21/70 |
| 2,497,000 | 0.000000026 | 21/70 |

[The replay](trial_score.log) maximizes $W$ by taking the cheapest score subset in each block, even for placements ruled out by a given root. Six entries miss even the unbuffered residual cutoff although **all 70 pass the original trial**. The count includes synthetic and repeated entries. It supplies no frequency estimate over setups.

### Charging the average instead

On good histories the positive part $(W-4S)_+$ and the nonnegative group charges $(4\sigma_g+X_g)_+$ cover $B$. For one grid deviation $X$ with zero mean and scale $s$,
$$
 \mathbb E(4s+X)_+ \le 4s+\tfrac s4 e^{-16}\mathbb E e^{-4X/s}.
$$
Apply this after moving the positive part to its reference law. See [shiftedFloor, payResidual and integrate](SharedTail.lean). The total extra reference charge rounds up to 18 ppb. Including $t^{4096}$ and the exception, [the resulting bound](score_tail.log) is
$$
 10^9\Pr[H_3]\le 1004803+\mathbb E[1_{R_2}(W-998772)_+].
$$
A sufficient target for the 0.004 diagnostic is **2,995,197** for the expectation. Its law is still unknown. The [earlier different target](../collective/README.md) uses another statistic and cannot be compared by subtracting the two constants.

## Verification and literature

Run `PYTHON=/path/to/python-with-numpy bash research/akita-completeness/sharedtail/check.sh` from the checkout with its Mathlib packages, Lean 4.36.0 and a C++20 compiler. [Fourteen audited lemmas](axioms.log) check the finite comparisons, the exponential upper bound, the product cap, the two-score implication and terminal arithmetic. The numerical scripts use $\exp(x)\le(1-x/2^{32})^{-2^{32}}$ and round each multiplication upward on a grid of denominator $2^{120}$. [Controls](controls.log) include signed exponent checks, adverse dependence, intercept rounding, packing and endpoint cases. The earlier moment inputs include outward-rounded numerical work. The connection to the honest sampler and the Fourier argument remain written proofs.

[Graphify results](graph.json) record the exact query, claim, snapshot, page and verified digest for each source used. [Efficient Execution Auditing](https://eprint.iacr.org/2024/961), [page 18](http://192.168.1.112:8765/v1/papers/2024/961/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=18), suggested charging a common upper tail. Its sample hypothesis is unavailable here. [Puccetti and Wang, section 4](https://sas.uwaterloo.ca/~wang/papers/2015Puccetti-Wang-STS.pdf#page=31) discuss dependence uncertainty with fixed marginal laws. We used separate nonnegative majorants. The sequential condition on [page 9](http://192.168.1.112:8765/v1/papers/2022/832/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=9) of [Sustained Space and Cumulative Complexity](https://eprint.iacr.org/2022/832) and the independent cores in [Succinct Shortness Check](https://eprint.iacr.org/2026/2146), [page 29](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=29), would require additional hypotheses.
