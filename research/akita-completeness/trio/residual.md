# The remaining nine rows

Use the [three-row theorem](argument.md). The high-plane test $H\le1,300,000$, binary budget 49,152 and L4 cap 24,950,000 leave
$$
 24,950,000-1,300,000-49,152-14,200,000=9,400,848 .
$$
Call the remaining 72 images and nine partials' energy $V$. The [uniform reference mean](response.json) for these 81 ring outputs is 9,335,089 rounded up. The previous separate row-9 allowance left 11,350,848 for eleven rows, even below their rounded reference mean of 11,409,553. Reference means here use the exact centered field digit counts. They concern independent uniform field outputs only. Rank deficiency alone does not reduce energy, since copying a nonzero row adds all of its energy again.

## Why the new separate cutoff is still too low

There is a rigorous lower bound **in the uniform reference model**
$$
 \Pr[V>9,400,848]>2^{-15}.
$$
This does not imply anything adverse about honest failure probability. The reference outputs need not have the actual law, the components can compensate one another, and an L4 input exceeding a sufficient threshold need not fail a retry.

First use the full grid $[-2^{31},2^{31})$. The lower six digits are independent uniform balanced digits. The top square has multiset $0,1,1,4$ over the four possible lifts of each lower residue. Indeed the centered lower recomposition has absolute value less than $32^6$. For a negative value the lift indices are $-1,0,1,2$, otherwise they are $-2,-1,0,1$. Thus the square of the top digit is independent of all six low digits. Restricting to the centered field removes exactly 99 integers.

Tilt this independent grid law by $e^{tV}/Z$, $t=82/10^6$. Each scalar costs at most 3,080. The probability under the tilted law that any scalar was removed is at most $81\cdot128\cdot99\cdot2^{-32}e^{3080t}$. Under the tilt the variables remain independent. The [directed calculation](residual.py) places the total mean between 9,432,997 and 9,432,998 and the variance below 1,198,678,330. Apply one-sided Chebyshev separately at 9,400,848 and 9,480,600. Subtract both bounds and the removal cost. The remaining tilted mass exceeds 0.1167. On this event the inverse density is at least $Ze^{-9480600t}$. The original uniform field measure only increases the grid probabilities of retained configurations. The [lower certificate](residual.json) gives more than 42,299 parts per billion.

## A sufficient joint condition

There is a concrete remaining mathematical test. This section **does not prove that test for the honest rows**.

Use the submeasure after the permitted replacements in the [main proof](argument.md), at uniform setup and one candidate. Keep the pre-candidate good tests, the endpoint class and challenge band. Let $X=U+T_*+P_*$. At each of the [57 positive tilts](response.json) require
$$
 \mathbb E[1_{\cal A}\exp(t X)\exp(t(V-v_0))]
 \le 2^\ell R(ct)^{1/c}\,\mathbb E[1_{\cal A}\exp(t X)],
 \qquad v_0=81\cdot224\cdot514.5=9,335,088.
$$
Here $\cal A$ denotes those tests and that class and band, including any additional restriction defining the class being charged. Dropping the restriction on the right is also sufficient if the earlier moment bound still applies. $R$ is the full-grid moment of $V-v_0$ multiplied by $(2^{32}/q)^{81\cdot128}$ for field restriction. It includes the exact top-square factor, unlike a deterministic maximum. The $c=1$ condition asks for an exponential moment under this weighting. A conditional uniform domination at cost $2^\ell$ given $X$ and the tests would suffice but is stronger than necessary. For $c=2$ one can instead apply Hölder under the common weighted measure to two internally controlled groups. The calculation does not assume the actual outputs form such groups.

For each band with uniform bound $2^{-b}$ for $X>14,200,000$, we specifically use the certified exponential-moment bound **before** rounding. The uniform excess bound after adding $V$ is at most
$$
 2^{-b+\ell}R(ct)^{1/c}
 \exp[-t(24,950,000-H_{\max}-49,152-14,200,000-v_0)] .
$$
This substitution works because the original per-band numbers come from explicit moment bounds. A standalone tail estimate at one point would not suffice. Keep the original band and endpoint probabilities outside the likelihood transfer, then pay the early multiplier, the L3 candidate count and the same pre-candidate exceptions.

| $H_{\max}$ | $c$ | Allowed factor $2^\ell$ | Covered exhaustion bits |
|---:|---:|---:|---:|
| 1,300,000 | 1 | 1 | 172 |
| 1,300,000 | 1 | 2 | 171 |
| 1,300,000 | 1 | 4 | 170 |
| 1,300,000 | 2 | 1 | 155 |
| 1,200,000 | 2 | 1 | 173 |
| 1,200,000 | 2 | 16 | 172 |

These are [conditional numerical results](combined.json) for one fixed route at a time. The first two-group line fails the target with these tilts. The [program](combined.py) includes the [L4 correlation cap](../single/admission.md), retry term $(971/1000)^{4096}$, allowances of $2^{-204},2^{-200}$ for the separate low and raw-response tests on their classes, and $2^{-237}$ for L3 exhaustion on the histogram class only. The high-plane bounds follow under the [earlier Gram conditions](../images/argument.md) at raw allowances 1,100,000,000 or 1,000,000,000, or can be direct tests. Failures of these conditions and any other uncovered histories still require accounting.

The next mathematical task is to prove a weighted estimate for the nine remaining rows while retaining the effects of the same setup addresses, response digits, partial endpoint and binary suffix. A separate uniform upper-tail bound at 9,400,848 cannot deliver the required rate even in the reference experiment. After these three rows, the supporting rank and position law for general roots and the remaining fold transitions are still open.
