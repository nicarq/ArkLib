# One opening-event probability for all fixed image bins

This calculation uses the [locked statement](../Statement.lean) and the fixed ideal experiment. It leaves the [existing response](../law.md), the honest prover and the 73,231-byte plan unchanged.

## Result

For each admitted request and ordinary query fixed before the ideal shared setup, the one-draw test uses the actual image energies and allowances, the low and carried-middle energies on the original shared masks, and one conditional probability common to all 512 columns. There is also a version that needs **no measurement or probability bound on the high inputs**, even their autocorrelations.

With $E$ as in [fourword/residual/envelope.md](../../fourword/residual/envelope.md), $T_{\rm new}$ in ppm as defined below, $D$ unchanged, and the physical hypotheses below,
$$
 10^9\,\mathbb E[1_{R_2}D]
 \le 2.525 + 12\,415\,777\,081\,\Pr_{\rm raw}[E,\ T_{\rm new}>1480].
 \tag{1}
$$
The same construction gives a second bound
$$
 10^9\,\mathbb E[1_{R_2}D]
 \le 2.525 +20799\,\mathbb E_{\rm raw}[1_E(T_{\rm new}-1480)_+].
 \tag{2}
$$
A probability of 8,078 ppb in (1) would suffice for the response alone. It remains unproved. The two image terms in [residualrank/response.md](../../residualrank/response.md) remain separate.

The **hybrid** version permits an additional pointwise comparison. On prefixes with $U_j\le694488,\ R_j\le4425000$ in all columns, its event can be intersected with the earlier weighted signed event (the second constant line of [fourword/residual/envelope.md](../../fourword/residual/envelope.md)). On prefixes also satisfying $R_j\le865000$ in all columns, it can simultaneously be intersected with the prior weighted event using $k'=\min(k,\text{autocorrelation bound})$. These are pointwise comparisons after charging one common penalty. They require no frequency estimate for these prefix conditions. There is a version preserving the prior autocorrelation event on *all* prefixes below.

On the 12 hash-checked captured draws, the hybrid upper comparison is at most **0.147 ppm**. The separate version using worst possible high inputs is at most **1,201 ppm** there. The older weighted signed test is at least 119,626 ppm on those draws and the earlier spectral inverse test had integer ceilings between 1 and 71 ppm. These are finite controls of the calculations, without any conclusion about the frequency of these draws, their original multiplier guards or the raw event. See [baseline.log](baseline.log), [local_cost.log](local_cost.log), [stress.log](stress.log) and the [previous capture comparison](../../fourword/residual/capture.log).

## Physical assumptions

The experiment, selection of values, shared addresses and continuation labels are those of [historymass/README.md](../../historymass/README.md) under “Experiment” and [pooledcost/law.md](../law.md). The direct plan has 73,231 bytes. Use the original $S=512\cdot10^9,\ \alpha=3/5,\ a=\alpha V,\ \beta_0=1480/10^6,\ g_{\rm gap}=S-\alpha\,509958579976,\ \gamma=200/199$, the same centered sum for $x_D$, and the same multiplier $m(x_D)$. Preserve the proposal cap $S-a$, enabled cutoff, stops, coefficient checks and retries. The independent choices in the auxiliary calculation below have no role in sampling.

The following arguments identify the quantities used in the comparison.

* [lowcost/low_charge.md](../../lowcost/low_charge.md) and [reference/profiles.cpp](../../reference/profiles.cpp) give the cell weights $W_j$, their sum $V$, image sums $s_j$, and the binary upper bound $B_j^{\rm bin}=224\,1_{80\le j<272}$. The shape, packing and carries are the corrected [reference/model.py](../../reference/model.py) and [moving/history.hpp](../../moving/history.hpp) with six radix-eight root response digits. The tariff digest is checked by the locked [fourword/residual/certificate.py](../../fourword/residual/certificate.py).
* [fourword/README.md](../../fourword/README.md), [pointcost/all_openings.md](../../pointcost/all_openings.md) and [excess/argument.md](../../excess/argument.md) give the conditional convex comparison of each opening block of eight, outside one common selected exceptional mass at most $204/10^{12}$. The locked supporting declarations include `FourWord.Physical.actual` for the field $q=4294967197$, `FourWord.Energy.block` for a convex test, and `FourWord.Price.test` given the frequency bias, digit injection and size hypotheses. No cross-block independence is used.
* [pairenergy/spectrum.md](../../pairenergy/spectrum.md), [mixedcost/README.md](../../mixedcost/README.md) and [fourword/residual/envelope.md](../../fourword/residual/envelope.md) give the physical 60-cell layout, high response bounds, moments and inverse quote. The high pair in $j$ uses the same sites as $L_{j-2}$ and $M_{j-1}$, with indices reduced modulo 512. Use $U_j,R_j,Q_j$ and $X_j=3(Q_j-\mathbb E_m Q_j)/126976$ there. In particular $\mathbb E_m Q_j\le54.408U_j$, $R_j\le8U_j$. For $x_j=X_j/1000$, write
$$
 K_j=(189/155)(1.774\cdot0.00014 R_j+11),\qquad
 S_j^2=(189/155)^2((0.00014R_j)^2+121).
$$
Then $\mathbb E_m x_j=0,\ \mathbb E_m x_j^2\le S_j^2/10^6,\ \mathbb E_m x_j^4\le(K_j/1000)^4$, on one whole unselected mask set at this prefix. The deterministic bounds $U_j\le860160,\ R_j\le6180000$ use [highcost/high.md](../../highcost/high.md). The true centering is unchanged even when using upper bounds.
* Use [zerorow/README.md](../../zerorow/README.md) for $V\ge7726610880$, [residualrank/response.md](../../residualrank/response.md) and [carry/argument.md](../../carry/argument.md) for selection density $d=1.003291$ through L1. All functions of the prefix used in the comparison are fixed by the projected setup and passing values before the L2 masks. The projection does not condition on the number of rejected proposals.

## Conditional calculation

Fix an enabled reached prefix and all prospective L2 masks, before the fresh opening point. Use the balanced low and carried-middle extension across failures and put $Y_j=L_j+M_j$. The following is a nonnegative upper bound, so a known stop can have zero charge. In proving the point inequality we need only consider coefficient passes.

Choose a nonnegative penalty $G_j(x)$ at the prefix with $\mathbb E_m G_j(x_j)\le m_j$. The profiles below are nondecreasing or have nondecreasing lower envelopes $\inf_{x\ge z}G_j(x)$. Set
$$
 w_j=W_j/V,\quad G=\sum_j w_jG_j(x_j),\quad B=\sum_j w_jm_j,\quad
 C_V=10^6(S/V-\alpha).
$$
We construct $A\in[0,C_V]$ using no high response or opening. Its guarantee at the actual mask draw is
$$
 (10^6/V)\mathbb E_{\rm point}P\ \le\ A+G.
 \tag{3}
$$
This gives $T_{\rm new}=A+B$ and a mask mean bound. Capping $A+B$ after replacing $G$ by its mean is unnecessary.

### Fixed image bins

Put $b_j=s_j+B_j^{\rm bin}+Y_j,\ e_j=\lceil b_j/50\rceil$. A candidate bin $v$ ranges from $e_j$ through $\lceil(b_j+28672)/50\rceil$. Use the increasing convex knots $C^*_k$ of [fourword/grid.py](../../fourword/grid.py), including the final slope extension. If $j<240$, the price for bin $v$ at opening energy $u$ is
$$
 c_v(u)=C^*\big((50v+u+49)/50\big)
$$
with linear interpolation. Otherwise use $c_v=C^*_v$ directly. At the actual bin $v=\lceil(b_j+H_j)/50\rceil$ these dominate the true step prices. Each bin includes the fixed image sum at that column. The allowance stays exactly $3V/5$.

Write $h=(50v-49-b_j)_+$, $r_j=\sqrt{L_{j-2}}+16\sqrt{M_{j-1}}$, and
$$
 z_j(v)=\frac{\max\{126976h-448\cdot83776,\ 3(256\sqrt h-r_j)_+^2\}
            -3\cdot54.408\,\bar U_j}{126976000}
$$
for a prefix bound $\bar U_j\ge U_j$. The neighboring-digit triangle inequality and scalar high inequality in [fourword/residual/envelope.md](../../fourword/residual/envelope.md) give $x_j\ge z_j(v)$ at the actual bin. Thus
$$
 F_j(v)=(W_j/10^6)\inf_{x\ge z_j(v)}G_j(x)
$$
is a lower bound on that column's paid penalty in price units. Set $F_j(e_j)=0$, also a valid lower bound. The implementation rounds this down, including the lower argument $z$ with the original outward square roots.

### A single probability for the pooled hinge

Let $p$ be the true conditional probability that $P>0$ at these masks, over the common opening. It is unknown. For every block price $Z_b$ and threshold $t_b$,
$$
 \mathbb E[1_{\{P>0\}} Z_b]\le p t_b+\mathbb E(Z_b-t_b)_+.
$$
Thus the sum of these bounds, plus $p(N-a)$ for the nonopening price $N$, bounds $\mathbb E P$. So does $p(S-a)$. The same $p$ occurs in every term, even with point-dependent stops. `PooledCost.LocalPrice.common_gate` in [CommonGate.lean](../pool/modules/CommonGate.lean) proves the finite rational statement under the individual price, cap, call-function comparison and uniform-in-$p$ hypotheses. Apply it with $a-N$ for its allowance. The thresholds may depend on $p$, the fixed masks and the candidate high bins. No estimate of the actual $p$ is needed.

For each block and every threshold, compare the *total* price hinge first by the four-word result, before separating increments. The auxiliary vector in one block has eight independent entries $U^*=56\sum_{i=1}^4 d_i^2$ for uniform independent $d_i\in\{-8,\ldots,7\}$. Use density $\rho=(2^{32}/q)^4$, variation $\epsilon=9/(2q^2)$. For any increasing auxiliary variable $Z$ with upper bound $Z_{\max}$, write
$$
 \mathcal L(Z,t;p)=p t+\rho\,\mathbb E_* (Z-t)_++\epsilon(Z_{\max}-t)_+.
$$
For a block $b$, use the reference $Z_b^0=\sum_{j\in b}c_{e_j}(U_j^*)$, and increments $\Delta_{jv}(u)=c_v(u)-c_{e_j}(u)$. The latter are nonnegative and increasing in $u$ by convexity. Take the actual block threshold to be the sum of the reference threshold and the eight increment thresholds. By subadditivity of the hinge **on the comparison grid** and for the maximum term, the block contribution is at most
$$
 \mathcal L(Z_b^0,t_b;p)+\sum_{j\in b}\mathcal L(\Delta_{jv_j},t_{jv_j};p).
$$
Only the original block hinge needs to be convex in the openings. All calculations of increments occur after the grid comparison.

With $L_{jv}(p)=\mathcal L(\Delta_{jv},t_{jv};p)$ for $j<240$, $L_{jv}(p)=p c_v$ otherwise, an upper bound for (3) is given by
$$
 A=\min\left(C_V,\frac{10^6}{V}
   \max\left(0,\sup_{0\le p\le1}
      \left[-pa+\sum_b\mathcal L(Z_b^0,t_b;p)
             +\sum_j\max_v\{L_{jv}(p)-F_j(v)\}\right]\right)\right).
 \tag{4}
$$
Indeed, subtract the actual paid penalty from the upper bound for $\mathbb E_{\rm point}P$ and replace each term by the maximum for the same $p$. Nonnegative payments also justify the separate cap. The inequality uses no independence of high digits from low digits or of columns. Formula (4) can have a much smaller value than applying 512 separate positive parts. A large high candidate is charged its whole penalty while its contribution is restricted to a common opening event of mass $p$.

### Exact evaluation

In [local_cost.py](local_cost.py) the intervals have endpoints $0,1$, powers $2^{-i}$ for $1\le i\le30$ and their reflections. Use a threshold for each reference or increment from the upper quantile at the interval midpoint. For an increment this is the value at the corresponding upper quantile of $U^*$, since every increment is increasing. Its affine line is the difference of the two precomputed lines `single(v)` and `single(e)` using their respective prices at that same quantile. The identity follows because the larger and smaller price curves and their difference are increasing, so the truncated differences use the same upper sites, including any ties. For the reference we round each grid price independently to adjacent bins preserving its mean. Conditional Jensen and convolution, exactly as in [fourword/grid.py](../../fourword/grid.py), give a valid upper bound. The width in ticks (50 ticks per price unit) is the ceiling of the reference range divided by 256, with minimum one. The maximum term uses the physical upper price.

For fixed thresholds, the expression inside the supremum is convex in $p$ on each interval because it is affine plus maxima of affine functions. Checking both ends of each interval, separately even at shared endpoints, suffices. For a candidate whose penalty covers the right endpoint times its maximum full price, one may use its maximum as threshold on the entire interval. It contributes no more than the uncharged baseline candidate there. This justifies both pruning steps. The calculation rounds density up to $1+2^{-23}$, variation up to $2^{-60}$, maintains integer numerators at denominator $2^{62}$ in ticks, and rounds the reference excess upward. No numerical optimization or floating-point equality is used.

## Choosing penalties without selecting on the masks

The simplest unrestricted version sets $\bar U=860160$, $K=(189/155)(1.774\cdot0.00014\cdot6180000+11)$ in every column and
$$
 G_j(x)=1200(1000 x_+/K)^4,\qquad m_j=1200.
$$
This version needs only the true image prices, sums, and low and carried-middle energies. There is no unknown high-input or high-digit event. Smaller valid $\bar U,K$ may be chosen at the prefix. In particular the line `T1` in the stress controls uses $694488,4425000$ for the two high-input caps, which has the earlier T1 exception if applied globally without testing the caps.

The hybrid rule uses each column's actual $U_j,R_j$, or the matching pair $U_j,\lceil R_j\rceil$. Both $8U_j$ and 6,180,000 are integers, so the ceiling preserves both bounds. For a pointwise comparison to an earlier inverse price, keep the same $k'$ in both budgets. The captures compare two versions using the same upward integer bound on $R_j$. A comparison against the exact norm uses that same exact value on both sides. Choose each profile independently of the L2 masks.

1. If $U_j>694488$ or $R_j>4425000$, take the 1200 profile at its actual bounds.
2. Otherwise if $R_j\le865000$, set
$$
 k=14+0.002424 U_j,\quad d=(0.001286U_j-104)_+,\quad
 b=480k/(k+d),\qquad
 a_j=\frac{1480\cdot1580^3}{1600^4}\frac{10^{12}}{b^3},\quad
 s=\min(k,K_j)/1000.
$$
Take $G_j(x)=a_j x_+^4,\ m_j=a_js^4$. This is the autocorrelation option of the old inverse penalty, in units of $x=X/1000$. The old bound $R_j\le8U_j$ gives $K_j\le k$.
3. In the remaining columns use the old signed polynomial
$$
 g_0(x)=31(x^4+4t^3x+3t^4)+460(x+t)^2,\qquad t=27/25.
$$
Let $b_0=1030.168507511536$ be its exact old mean ceiling from $K=1354,\ S=756$, and $b_j^0$ the ceiling from the actual $K_j,S_j$, using the true zero mean of $x$. Set
$$
 G_j(x)=g_0(x)+(b_0-b_j^0)(1000 x_+/K_j)^4,\qquad m_j=b_0.
$$
The additional coefficient is nonnegative on this branch. The mean inequality follows by linearity and the fourth moment (also `LocalPrice.bonus`). The lower envelope evaluates $g_0$ at $\max(-t,z)$, and the bonus uses $z_+$.

On a prefix where every high input satisfies the earlier T1 caps, the hybrid score can be lowered further. Let $A_0$ be the old signed capped pre-budget quote in equation (3) of [fourword/residual/envelope.md](../../fourword/residual/envelope.md) with its second numerical line. For a column in case 2 the key pointwise inequality is
$$
 g_0(\max(-t,x))+a_js^4\le1030+a_j x_+^4.
 \tag{5}
$$
In case 3 the paid polynomial already dominates $g_0$. Therefore one may lower $A$ in (3) to the minimum of (4) and
$$
 A_0+\sum_{j\ {\rm case}\ 2} w_j(1030-m_j).
$$
After adding $B$ the new score is at most $A_0+b_0$. This is a comparison of the *same actual payment* on every draw. When all columns use case 2, the old inverse residual quote $A_{\rm inv}$ can also enter that minimum directly since its payment and budget are identical. Alternatively choose case 2 on every prefix with its actual coefficient and moment and skip the signed minimum whenever its conditions fail. This gives an unrestricted pointwise refinement of the older inverse test. When its budget exceeds 1480 use the original cap for (1) since that event then has conditional probability one.

For (5), `PooledCost.LocalPrice.covered_profiles` in [TwoProfiles.lean](../pool/modules/TwoProfiles.lean) uses $8000\le a_j\le26000$, and one of the following three rows with $v=s^4$.

| Range used | Lower $a_j$ | Upper $s$ |
|---|---:|---:|
| $R_j\le750000$ | 8000 | .241 |
| $750000<R_j\le800000$ | 9800 | .256 |
| $800000<R_j\le865000$ | 10600 | .2754 |

[verify.py](verify.py) checks the coefficient bounds by integer arithmetic over all 860,161 possible $U_j$, using $R_j\le8U_j$, and the norm bounds at the three endpoints. In particular $m_j<150$ in case 2. The proof of (5) replaces negative arguments by zero for the upper bound. For $x\ge0$ it uses $x\le3u/4+x^4/(4u^3)$ and $x^2\le u^2/2+x^4/(2u^2)$. Compare at the lower coefficient in the row when $v\le x^4$, at 26000 otherwise. The four rational choices $u=.3595,.335,.325,.2361$ are checked in Lean.

The accepted `PooledCost.LocalPrice.simultaneous` in [CommonPayment.lean](../pool/modules/CommonPayment.lean) formalizes this simultaneous minimum and its mask average when all columns meet the bands. Use the original raw mask law for `w`, the 512 column weights for `v`, and the normalized conditional point charge for `price`. The pre-budget `localQuote` can already be the pointwise minimum of (4) and the earlier inverse quote. The fourth-moment inputs are one per column on that same mask law. `PooledCost.LocalPrice.prefix_transfer` then supplies the physical scaled mean hypothesis of `Transfer.trajectory` given the stated normalization.

## Integration and a conditional alternative

Let $p_m=\Pr_m[A>c]$ at a fixed prefix, for $0\le c\le1480-B$. On the low event (3) gives price at most $c+G$ in ppm. On the other event use $C_V\le C_V+G$. Consequently
$$
 D\ \le\ \frac{\gamma m(x_D)}{g_{\rm gap}}\frac{V}{10^6}
       \Big[(C_V-c)p_m-(1480-B-c)\Big]_+.
 \tag{6}
$$
This retains the entire conditional mask average before the credit. `PooledCost.LocalPrice.raw_mask` and `raw_rate` in [GateTransfer.lean](../pool/modules/GateTransfer.lean) use unscaled price inputs and the accepted `Mask.two_levels`. With $c=1480-B$ the event is $T_{\rm new}>1480$. For the transfer, first restrict the reached law and its raw majorant to enabled histories with positive multiplier. The omitted histories have zero contribution to $D$. Reindex this submeasure, keeping the same original masses, then pad the finite proposal lists with zero-mass outcomes if required. This gives the proposal-mean premise at every retained history outside the charged exception. The multiplier bound five and physical floor give the coefficient in (1) after the early transfer $d$. `LocalPrice.probability` checks the arithmetic with the looser exception ceiling $216/10^{12}$ and constant 3 ppb. For the opening exception alone use the locked `Mask.integrate` ceiling $2.525$ instead, or its identical arithmetic with the $204/10^{12}$ exception. Jensen after (3) gives (2) by the locked `Transfer.trajectory`. The earlier T1 comparison is unnecessary when using the actual caps to select the rule. If one wants the signed intersection without testing the caps, charge the earlier T1 exceptions from [fourword/residual/envelope.md](../../fourword/residual/envelope.md) and use 3 ppb in place of 2.525. The combined exceptional mass is at most $216/10^{12}$ by [verify.py](verify.py).

For example, where all columns use case 2 and $V\ge480\cdot10^9$, the credit covers the entire conditional comparison if $\Pr_m[A>10]\le2828632/10^9$. This follows from (6) with $B\le150$. At the universal floor alone the corresponding threshold is $20102/10^9$. These are sufficient conditional thresholds. Neither is an estimate of the actual distribution.

## A count form allowing arbitrary placement

[histogram.py](histogram.py) keeps the images of each of the three captures fixed, and tests entire boxes of possible energy arrays. For a baseline $y_0$ use $r_j\le17\sqrt{28672}$ everywhere. Bound all columns by $Y_j\le y_0$ except at most $n$ positions where the bound is $y_1\ge y_0$. The reference block calculation is made only at $y_0$. For a raised column the change from the reference bin at $y_0$ to the one at $y_1$ uses the same single-quantile line difference as the high increment. Thus both candidate contributions are relative to the same reference. The endpoint sum increases by at most the sum of the $n$ largest nonnegative differences there, independently at each endpoint. No fixed position selection, averaging over hypothetical image arrays or independence is required. Because a larger $Y$ gives an upper price at the same actual high energy, it suffices to use the box endpoints.

For instance, at the 56-row captured prefix, using the case 2 penalty and baseline 19,264, all these alternatives certify $A+B\le1480$ for that **box comparison**.

| Upper $y_1$ | 22,000 | 23,500 | 25,000 | 28,000 | 32,000 | 40,000 | 57,344 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Allowed number anywhere | 375 | 139 | 77 | 39 | 20 | 7 | 2 |

The maximum physically possible $Y_j$ is 57,344, so two positions in this last comparison need no low or middle control. In the 1200 version with completely unrestricted high inputs, baseline 18,400 and the same fixed images, the corresponding counts are 29, 18, 12, 6, 3, 1 and 0. Such box comparisons may enter the minimum for (3) only with the same charged penalty. A box or a synthetic control is not asserted to occur. The observed draws need not be inside these boxes to satisfy the direct calculation.

### A strict comparison on energy arrays

Keep the actual images and high-input summaries in each of the three captures. Set $Y_{272}=32000$ and every other $Y_j=19264$. These are **arbitrary substituted energies**. Each pair can have its prescribed value using 125 sites of weight two and square 64 for 16,000, or 75 such sites and one site of weight two and square 16 for 9,632. This makes no claim that all these low and middle digits arise simultaneously from any mask in those histories.

For column 272 of the older inverse event use $v=640$. The minimum required high energy is zero, so the positive fourth penalty vanishes. The old price ratio includes the eight-integer interval containing the actual floor image average. Its denominator is at most $W_{272}$, and its numerator covers the true level $C(s_{272}+32000)$. Thus even this column alone gives the lower bound
$$
 \min(C_V,10^6(C(s_{272}+32000)-3W_{272}/5)/V).
$$
The three lower bounds rounded down are respectively 3,016, 2,960 and 2,436 ppm. The new upper scores from (4) at the very same arrays with $r_j\le17\sqrt{28672}$ are 0.020, 0.053 and 0.147 ppm. This gives strict inclusion for those diagnostic arrays even against the older small-autocorrelation test. It gives no probability lower bound. See [boxes.py](boxes.py) and [boxes.log](boxes.log).

## Checks and remaining problem

Run `bash check.sh --kernel` in `pooledcost`. The [driver](../../leanpool/experiment.py) recreates the corrected captures, checks all 12 digests and the original opening quotes, and verifies all six arithmetic logs. [verify.py](verify.py) includes a separate evaluation of the interval endpoints and the independent convolution for the opening comparison.

[CommonGate](../pool/modules/CommonGate.lean) bounds the single event shared across the intervals. [GateTransfer](../pool/modules/GateTransfer.lean) covers the prefix and raw transfers. [TwoProfiles](../pool/modules/TwoProfiles.lean) and [CommonPayment](../pool/modules/CommonPayment.lean) check the shared payment under their stated conditions. Identification of the physical law, the four-word comparison and the bin construction remain written arguments.

The unresolved step is an integral over actual earlier images and the shared low and carried-middle responses at each prefix. The deterministic high-input version requires no further high-input estimate. The unrestricted probability in (1), the excess in (2) and the distribution of the conditional probabilities in (6) remain open.
