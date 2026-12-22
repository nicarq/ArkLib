# Two means on the reached histories

Use either 198 or 208 assignments, fixed for the calculation. Let C be their adjusted centered sum and R the other 102 or 92 signed scores. Use the [common price comparison](../envelopes/history.md#common-bound) with the original response moment μ. For every one of its 135 lines with slope a and intercept Q it gives
$$
 p(Q-a(B+C+R))\le\mu,\qquad B=19190611/32000000 .
$$
Here p is the point and mask average of the retained attempt weight before L2 selection. It is zero on failures in the integrand. With J the first-passing multiplier, $u=Jp$ satisfies $0\le u\le1$ since p is at most the pass probability. Use $T=200/199$ as the upper bound on J.

## How much mass would require a proof

Use a common retained subset. Pay $2307/10^9$ for the [population exceptions](../population/prices.md), $10^{-9}$ for the [activity exceptions](../activity/scaled.md) and $280/10^9+2^{-76}$ for the [excluded image mass](excess.md#reached-costs-and-omissions). The last allowance uses the full two 140-billionth reserves even though one would suffice for the excluded mass. Pay $T/65536$ for discarded point averages. Put
$$
 w=.004-2588/10^9-2^{-76}-T/65536 > 0 .
$$
With $v=\int u$ on the retained subset, $\Pr[H_3]\le.004-w+v$. The same holds for the intersection with any fixed prefix event if the integrals are restricted to it. No conditional probability appears.

Suppose $v>w$. Apply the [group comparisons](excess.md) with threshold parameter $.0038$ and multiplier one. The thresholds here differ from the [proposal test](tests.md). For one group use
$$
 \int u z_g\le \int u t_g+\int(z_g-t_g)_+.
$$
If $t_g$ is fixed and the last integral is at most f, this costs at most $v(t_g+f/w)$. See [ExhaustionMass.tail and charge](../pool/modules/ExhaustionMass.lean). Zero-fill missing mass for the mean lemma. The same proof holds for a group sum with a fixed upper bound on the sum of the thresholds.

For response blocks the designation is fixed by the request. Maximize the combined quantity $t+f/w$ over disjoint choices in each block and then over the allowed sets of blocks. For the other 150 images maximize the threshold sums over placements, then use the separate cost bounds for each group, including the full absolute error $140\max(1,h)/10^9$ on windows. This permits the window grouping to depend on local observations. The [calculation](weighted_tail.py) gives
$$
 \int u C \le \tau v,\qquad
 \tau=.157045\ \text{for 198},\qquad \tau=.172212\ \text{for 208}.
$$

## Integrating the line

Fix a level s. On the retained histories write $M=\int\mu$ and $E_s=\int(R-s)_+$. Either integral may be enlarged to the original reached law. Multiply the price comparison by J, integrate and use the preceding estimate with $\int uR\le sv+E_s$. We obtain
$$
 [Q-a(B+s+\tau)]v\le TM+aE_s.
$$
Consequently for $D=Q-a(B+s+\tau)>0$, a sufficient condition is
$$
 M+(a/T)E_s\le w D/T .
$$
It contradicts $v>w$. This is [ExhaustionMass.finish](../pool/modules/ExhaustionMass.lean) with the covered integral for c, $B+s$ for b and $TM+aE_s$ for e. [The table](weighted_tail.log) rounds $a/T$ up to millionths and $w D/T$ down to billionths. Use any one line for the whole integral.

For each [activity profile](../activity/README.md) the second part of each table uses its bound on M, retaining that calculation's assumptions. Maximize
$$
 s_*=(Q-TM/w)/a-B-\tau
$$
over the same 135 lines. On the prefix event $R\le \lfloor10^6s_*\rfloor/10^6$ the corresponding excess vanishes. Applying the sufficient condition on that event proves the joint probability bound .004. On the whole experiment a different sufficient condition is $E_{.150}\le w(s_*-.150)$ whenever the right side is nonnegative. This upper allowance is rounded down in billionths. Negative entries give no test. The upper bounds on these remaining means are open.
