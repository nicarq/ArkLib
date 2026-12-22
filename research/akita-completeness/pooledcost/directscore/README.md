# A bound before sampling the opening point

Fix **any** admitted request and ordinary query before the [ideal shared setup](../../historymass/README.md#experiment). Use the original [73,231-byte plan](../../refs/schedule-catalog.tsv#L94), six base-eight slots, shared addresses, fresh labels, masks, point, caps, stops and first successes. Let $H_3$ denote reaching L3 and exhausting 4,096 attempts. For the scores below, measured on the selected earlier values and selected L2 masks, we get
$$
 \Pr[H_3,\ X\le2832]\le .003994927763,\qquad
 \Pr[H_3,\ X+g\le2865]\le .003968493282 .
$$
These are separate intersections. They have no rank, support or local geometry hypothesis. They give no bound of .004 outside the indicated events. This note also gives an upper bound on the **full** probability in terms of one unnormalized raw expectation. Estimating that expectation sharply enough remains open.

## The score

Before the L2 opening point use the 512 physical columns of [the response and images](../balanced/opening.md#physical-columns). In column j take the two low energies $L_j$, two carried middle energies $M_j$ and two high energies $H_j$, each as a pair sum. On invalid decompositions use the same low and carried middle residues, with the high pair zero. Let $S_j$ be the sum of the actual T2 image energies there, counting all 300 images across the columns. There is no enlargement for structural zeros. Put
$$
 x_j=(L_j+M_j-19264)/800,\quad
 r_j=(S_j-4816m_i-194)/(400m_i),\quad
 R(x)=\big((x_+)^2+.32849x_+-.89736\big)_+^2 .
$$
Use $P_i(r)=a_i+b_i r+c_i r^2+d_i r^3+e_i r^4$.

| Columns | $m_i$ | $a_i$ | $b_i$ | $c_i$ | $d_i$ | $e_i$ |
|---|---:|---:|---:|---:|---:|---:|
| 0–79 | 5 | 4717 | 2325 | 550 | 90 | 15 |
| 80–239 | 4 | 1790 | 914 | 262 | 63 | 12 |
| 240–271 | 5 | 1190 | 602 | 128 | 20 | 5 |
| 272–511 | 5 | 1124 | 573 | 122 | 20 | 5 |

Use brackets for the average over j. Define
$$
 X=\langle R(x_j)+P_i(r_j)\rangle,\qquad
 g=750000\langle ((H_j-1000)_+/10000)^4\rangle .
$$
The raw measure uses one prospective proposal at L0 and L1 with all earlier stops and the thirty actual fresh L2 masks. Integrate only on surviving earlier histories, including the full setup. Costs vanish at an earlier stop. The [high-pair bound](../highpair/proof.md) and [the row at 1000](../highpair/curve.csv) give
$$
             \mathbb E_{\rm raw} g\le g_0=750000(306831/10^7)^4 .
$$

## Using the conditional retry power

Fix a reached earlier prefix, including the tape, and the L2 masks. At a given candidate index write q for the probability of one L3 rejection at a passing history, zero on L2 failure. Let $W=q^{4096}$ and $p=\mathbb E_{\rm point}W$. A restriction to an event on common values of the selected and raw experiments, known before the point, may be included in W. It may inspect the setup, earlier proposal values and these masks. This statement does not cover a test of the selected index or rejected tapes.

On the good prefixes and $p\ge2^{-39}$, [the column calculation](columns.md) gives an upper estimate and [the weighted power inequality](../pool/modules/RetryEntropy.lean) gives the lower estimate
$$
 3397p\,p^{1/4096}\le3397\mathbb E_{\rm point}Wq
       \le p(X+g-3397\gamma\log p),\qquad
 \gamma=117655/4194304 .
$$
Apply $\log r\le r-1$ with $r=p^{1/4096}$. For $C=3397(\gamma+1/4096)=403152563/4194304$ and $f(y)=\min(1,\exp((y-3397)/C))$ this yields $p\le f(X+g)$. This step uses the actual conditional mean separately on each mask tuple. It precedes any integration over the masks.

At fixed earlier history let a be the pass probability of one L2 proposal. Sum over candidate indices $i=0,\ldots,4095$ with weights $(1-a)^i$. All the preceding bounds are uniform in i, even if the binary term uses i. The [selection calculation](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) bounds the sum of these weights by $200/199$. The [earlier density](../guards.md) is at most 1.000421 on selected values. Apply these comparisons to the nonnegative upper bounds, after taking the power at the individual successful history. Charge [the selected exception](../balanced/opening.md#the-measure-before-the-point) once. Allow $2^{-39}$ for small point means and put
$$
 F=1000421/995000,\qquad e=205/10^{12}+F\,2^{-39}.
$$
For every permitted event A,
$$
 \boxed{\Pr[H_3,A]\le e+F\mathbb E_{\rm raw}[1_A f(X+g)].}
$$
Taking A to be the whole experiment removes the restriction. In particular $\mathbb E_{\rm raw}f(X+g)\le(.004-e)/F$ suffices.

## Two ways to price the remaining tail

For $b<3397$ set $d=3397-b$ and $a=\exp(-d/C)$. Use $x=X,h=g$ or $x=X+g,h=0$. Convexity of the exponential up to 3397 and the cap beyond it give
$$
 f(x+h)\le a+(1-a)\frac{\min(d,(x-b)_+)+h}{d}.
$$
Use $A=\{x\le b\}$ and the bound on the raw mean of h to get the two intersections. The [table](before_point.log) also gives the sufficient raw mean of $\min(d,(x-b)_+)$ when A is the whole experiment. At $b=1920$ the allowances are **5.210924142** for X and **5.875673927** for $X+g$.

For a square test let $d>2C$, $0<t\le d$, $z=(x-b)_+$, $y=z+h$, and $D=t(2d-t)$. Then
$$
 f(x+h)\le\exp((2C-d)/C)+
               \frac{\min(D,z^2)+2th}{D}.
$$
Indeed up to $y=2C$ use the first term. For $2C\le y\le d$ use $(y-d)/C\le2(1-d/y)\le2\log(y/d)$. Thus the second term only needs to cover $\min(1,(y/d)^2)$. Up to d the difference after multiplying by D, before clipping, is
$$
 z^2+2th-D(y/d)^2=(z-ty/d)^2+2th(1-y/d)\ge0 .
$$
For $y\ge d$ use $z^2+2th-D=(z-t)^2+2t(y-d)$. Clipping $z^2$ at D is safe because h is nonnegative.

At $b=1850$ either of the following single inequalities would prove $\Pr[H_3]\le.004$.

| Raw integrand | t | Sufficient mean upper bound |
|---|---:|---:|
| $\min(2365320,(X-1850)_+^2)$ | 1380 | **7,573.512832** |
| $\min(2393209,(X+g-1850)_+^2)$ | 1547 | **9,519.152644** |

The first row uses $g_0$ in the budget. The second retains the high energy in the tested sum. Neither raw inequality follows from an independent reference grid.

## Verification

[PointRetry](../pool/modules/PointRetry.lean) proves the inverse exponential, chord and square inequalities under the displayed price hypotheses. [ScoreBudget](../pool/modules/ScoreBudget.lean) proves the conditional implication from weighted finite means and checks the endpoint and square budgets. [The exact script](before_point.py) bounds each exponential with nonpositive argument by inverting a positive Taylor sum through degree 96. Use `bash pooledcost/check.sh --kernel` from the research directory for the price and proof checks. The physical comparisons, high-pair estimate and measure transfer rely on the cited written arguments and arithmetic checks.
