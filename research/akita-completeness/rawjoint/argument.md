# Raw response energy across honest folds and the two digit planes

[Trace distribution](raw.md) · [selected prefix](selected.md) · [joint concentration](joint.md) · [checks and limitations](review.md)

The fixed [fp32 dense 30-variable profile](../refs.md) still uses **73,231 proof bytes**. The proposed advance is a way of analyzing its existing draws. The prover, verifier, setup, transcript, thresholds and 4,096-attempt budget are unchanged. The general completeness question in [Akita](https://eprint.iacr.org/2026/1983) remains open.

The useful change is to let the allowance for the two response planes vary with the measured raw energy. A single 850,000 limit for the high plane loses some inexpensive histories. The joint calculation moves the earlier 11,850,000 response allowance from a sufficient raw cutoff of 752,500,000 to **964,638,599**. Integrating ten image and partial rows uses a separate bound, with a smaller raw cutoff for the conditional full budget.

## Scope

Take the [one-group, one-chunk direct path](../carry/argument.md#probability-model), common ideal scalar setup with reused addresses, fresh ideal endpoint and challenge labels, initial ordinary point zero and a root fixed before setup. The main class is the [56-entry family](../placement/argument.md#honest-inputs) under [either placement test](../seven/setup.md). A distinct 14-entry example is labeled separately. The model uses coefficient admission through L3. Upper probabilities include reaching the indicated class and selecting a response. They are joint probabilities across setup and honest coins. They cannot be divided by the probability of an unspecified successful history.

Write $W$ for weighted raw energy of the unwrapped L3 response. Write $U,H$ for the weighted energies of its low and high balanced base-32 planes entering L4. The other contributions are 96 image energies, 12 partial openings and a binary suffix of energy at most 49,152. Rows start at zero.

## What the earlier folds imply

For a fixed S3 input and a fixed choice of the twelve supports, $D_0$ is the expected $W$ over the fresh signs before applying the encoding test. The first column of probabilities below is the mass of reaching the first L3 proposal on earlier first draws with **every** support tuple having $D_0>t$. The second is the mass with realized $W>t$ on the first proposal, including proposals that fail. These are lower bounds in the coefficient-only experiment.

| Fixed root placement | Threshold $t$ | All supports above in sign mean | First realized proposal above |
|---|---:|---:|---:|
| 56-entry class | 752,500,000 | 58.00% | 1.79% |
| [Six-block example](layout.json) | 752,500,000 | 95.30% | 2.94% |
| Six-block example | 900,000,000 | 87.76% | 2.71% |
| Six-block example | 996,000,000 | 60.66% | 1.87% |
| Six-block example | 1,000,000,000 | 57.85% | 1.78% |

The [derivation](raw.md) tracks two response planes of Z2 and 154 or 276 T2 images as separate marginals. It uses paired Fourier coefficients and counts of shared setup slots. The [outward bounds](trace.json) include the earlier failure and setup variation allowances. For the six-block example, with probability above 1.87% either the first L3 proposal is rejected or it passes with $H>850000$. The [reverse estimate](../high/rounding.md#5-reverse-implication) controls the mass of the remaining case. The frequency of large $W$ **after** selection on this family still depends on how often these proposals are rejected.

On three [separately reconstructed prefixes](realized.json) every proposal passes. These are moments over fresh L3 challenges at each specified earlier history, rounded up from exact calculations.

| Earlier prefix | Mean $W$ | Standard deviation of $W$ | Mean $U+H$ |
|---|---:|---:|---:|
| Original | 35,481 | 8,900 | 33,748 |
| Dependent | 2,423,893 | 916,008 | 2,274,328 |
| Flat | 69,058,517 | 38,896,198 | 2,483,773 |

On the flat prefix [direct counting](selected.md) gives $2^{-72}<\Pr[W>996000000]<2^{-35}$ after selection. That event forces $H>860952$. Nevertheless $U+H\le5558336$ everywhere on this prefix. The [setup prescription](../high/controls.md) alone has mass below $2^{-48090}$. This example illustrates the cost of a separate high cutoff. It gives no material lower bound on average protocol failure.

## Joint concentration on the 56-entry family

The [two-sided calculation](joint.md#two-tails-at-the-observed-raw-energy) bounds the probability of L3 selection and **either** side failing by $2^{-175}$ in total. It controls the observed $W$ with 19 affine margins on each side of $9815400+W/1024$. These are simultaneous bounds, so looking up the realized $W$ requires no additional probability allowance.

| Raw $W$ | Lower $U+H$ | Upper $U+H$ |
|---:|---:|---:|
| 752,500,000 | 9,501,578 | 11,636,290 |
| 900,000,000 | 9,641,241 | 11,784,883 |
| 964,638,599 | 9,702,445 | 11,850,000 |
| 996,000,000 | 9,732,140 | 11,881,594 |
| 1,100,000,000 | 9,830,613 | 11,986,365 |
| 1,200,000,000 | 9,925,299 | 12,087,106 |

The [certificate](planes.json) has increasing envelopes. A ceiling on $W$ permits the upper lookup and a floor on $W$ permits the lower lookup. No assertion about the mass in either range follows from this table alone.

## What fits in L4

With $I=\{0,3,4,5,6,7,8,9,10,11\}$ and $T_i,P_i$ denoting the energy of eight images and one partial in row $i$, the [ten-row calculation](joint.md#integrating-the-two-planes-alongside-ten-rows) gives
$$
 U+H+\sum_{i\in I}(T_i+P_i)\le 21960000+.000989 W
$$
except for joint mass below $2^{-175}$, including the selection cost. It integrates the raw rounding term together with the other contributions on the same tape. The [remaining allowance](ten.json) at L4 energy 24,950,000 includes the full binary suffix charge. Its comparison with the remaining uniform-grid center is diagnostic only.

| Raw $W$ | Available to rows 1 and 2 | Difference from 2,074,464 |
|---:|---:|---:|
| 752,500,000 | 2,196,625 | +122,161 |
| 850,000,000 | 2,100,198 | +25,734 |
| 860,311,425 | 2,090,000 | +15,536 |
| 964,638,599 | 1,986,820 | −87,644 |
| 996,000,000 | 1,955,804 | −118,660 |
| 1,100,000,000 | 1,852,948 | −221,516 |

**Conditional implication.** If the [weighted exponential moment comparison](joint.md#integrating-the-two-planes-alongside-ten-rows) holds for rows 1 and 2 under the new response weighting, the full nonbinary estimate becomes $24050000+.000989W$. At $W\le860311425$, adding the suffix fits the L4 cutoff. Under the [L4 sampler and correlation assumptions](../single/admission.md), including $F_4\le20500000$, this bounds the mass of L3 selection in that class followed by L4 exhaustion by $2^{-173}$. The remaining moment comparison is unproved, and the mass outside the raw and correlation tests is uncharged.

## Where to continue

First bound the joint law of L3 rejection and the raw quadratic form at the six-block example. The [fixed-history formulas](raw.md#what-survives-a-nontrivial-rejection-rate) show exactly how much a pass-rate estimate would transfer. Then treat rows 1 and 2 jointly with the compensated response and tighten the large-$W$ estimate. At 1.1 billion, even the comparison center exceeds the separate remaining allowance, so simply proving that the last two rows concentrate around it would leave a gap. Arbitrary dense and rank-deficient roots, the other schedules and later folds all need further work.
