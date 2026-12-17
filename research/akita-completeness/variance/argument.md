# Conditional variance for the L3 retry bound

## Probability space

Use the [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) with one group, 30 variables and no offloading. Fix an admitted honest root and ordinary query independently of the setup and coins. Use the [uniform field tape interpretation](../fullrank/review.md#why-the-setup-comparison-is-exact-here) at the pinned sampler, independent ideal outputs at fresh labels and the same word at every reuse of an address. The field has order $q=2^{32}-99$. This is the ideal experiment.

Consider the history before the L2 nonce search. The [earlier calculation](../harmonics/argument.md#charging-a-pass) fixed the whole setup. We expose only enough of it to fix the earlier products and choices, the physical input $S_2$, and the still visible inner images. Denote this observation by $Z$. The remaining independent uniform setup directions must preserve these data. The set of such directions can depend on previously exposed values. It must be chosen without reading their hidden values. The [ordinary and paired exposures](../reference/argument.md#3-a-way-to-expose-less-setup-for-any-root) are examples. The [two-direction refinement](projection.md) works with either.

Write $I$ for reaching the L2 search and $J$ for reaching L3 and exhausting all 4,096 L3 coefficient attempts. If $I$ is determined by the observation, work on reached observations. In particular, retaining the inputs and all relevant earlier response products preserves their earlier coefficient decisions for fixed earlier proposal tapes. If an additional stopping condition can read hidden directions, extend the unused draws and discard its indicator in the joint upper bound. Conditioning on that condition could bias the directions. All statements about conditional moments below require the stated free uniform law.

At each completed setup, for each column $j$ let $a_j,b_j$ be the fixed price and expected penalty bound from a valid [second and fourth power certificate](../powers/argument.md#from-moments-to-rejection). Let $A=\sum a_j$, $B=\sum b_j$, $K=509440000000$, $\kappa=200/199$ and $\tau=(199/200)^{4096}$. For $p_0$ the probability of $J$ with this setup and earlier history fixed, put $p=(p_0-\tau)_+$. The [earlier price inequality](../harmonics/pairs.md#proof) gives
$$
 0\le p\le1,\qquad (K-A)p\le\kappa B . \tag{1}
$$
It uses one common L2 proposal across all response rows, the first passing proposal, one shared opening point and fresh L3 attempts. The binary cells cost at most 224 each regardless of their dependence on the hidden setup. No assumption on nonce success after freezing part of the L2 proposal is used.

## Grouping by the physical image

Let $R=\mathbb F_q[X]/(X^{128}+1)$. For each $a<10$ the setup row acts on all 30 input blocks $b$. After exposure the hidden part of image $u=10b+a$ is
$$
 T_u=t_u+\sum_{j\in F_a} S_2[b,j]\,U_{a,j}\quad\text{in }R.
$$
Here $U_{a,j}$ are independent uniform free slots conditional on $Z$, and $t_u$ is an offset. For the basic exposure $F_a$ consists of the sixteen small slots of each retained big address. The file [access.py](access.py) uses just the big addresses containing the original certified pivots. An unlisted image is fixed because the [exposure scan](../reference/profiles.cpp#L130) checked every nonzero multiplier for an available address. For the paired exposure the free coordinates are the left members of the sum pairs. The right members preserve earlier products and lie outside these output rows.

An available image has a nonzero short multiplier. Each such multiplier is a unit by the [two-factor calculation](../pivots/argument.md#1-which-units-are-available). For two available images from the same output row, look for a nonsingular two-by-two minor separately in each of the two CRT components. Given the other entries, the two chosen inputs solve for any target pair. The choices may differ between components. The CRT coordinates of a uniform ring element are independent and the solutions recombine, so the image pair is uniform on $R^2$. See [twoCoordinates, independentPivots and uniformImage](RowPairs.lean). An unproved pair remains a possible covariance term.

The eight digit planes of image $u$ occupy slots $3312+8u+d$, $0\le d<8$. Reducing modulo 512 puts them in group $g=(414+u)\bmod64$ at columns $8g+d$. An output index $a$ occurs at most once per group. In fact two image indices in the same group with the same $a$ differ by a multiple of 320 and lie between 0 and 299. See [bandIndex and uniqueOutput](RowPairs.lean).

Consequently the available images in one group form a uniform tuple of size $n_g\le5$. For two different groups it suffices to check **one pair per common output row**. The different output rows use independent free coordinates, so successful checks give a jointly uniform union of these two tuples, even when the entire collection has much smaller rank. This implies independence of arbitrary functions of the two groups under the actual field law. Within a group the eight planes of an image are generally dependent.

## Choosing a price without consulting a hidden value

Fix the menu of options as in [the harmonic calculation](../harmonics/policies.py). On each column remove all available image cells. Retain the fixed image cells, the 224 binary cap where applicable and the earlier opening center and moments. The previous [moment formulas](../harmonics/joint.py) give offers with center $u$, cap $t$ and bounds $v,w$ for the second and fourth powers. All of them are functions of $Z$.

For choosing the type of offer, ratio and cut, temporarily add $4816n_g$ to $u$, round up to a multiple of 50 and minimize $a+125b$ on this menu. Freeze these choices. This nominal value is a design choice only. When the actual hidden cell energies sum to $e$, price with the actual center $50\lceil(u+e)/50\rceil$ and recompute the fixed price and the upper slope for that ratio and cut. At or past the end of the table the saturation price suffices. The numerical certificate is for this precisely specified local policy. If an offer cannot be constructed on some other input, the trivial upper bound one is always available.

This rule differs from choosing an entire policy with the completed setup. The prices of one group here depend only on its own available images once $Z$ is fixed. A joint optimization across columns after seeing the hidden images could destroy pairwise independence.

## The digit grid and the field law

A uniform image consists of 128 independent field words. Their eight balanced radix-16 digits give an injection into the full grid. Inside a group with $n$ available images, let $P$ denote the product grid law, $Q_g$ the true law, and $\rho=dQ_g/dP$. Then
$$
 0\le\rho\le(2^{32}/q)^{128n}\le D_n=\frac q{q-99\cdot128n},
 \quad E_P\rho=1,\quad E_P(\rho-1)^2\le D_n-1.
$$
The second inequality follows by the binomial series or Bernoulli's inequality applied to $(1+99/q)^{-128n}$. Use the density once for all eight columns jointly.

Under $P$ the eight columns are independent. The energy of the hidden cells at one column has counting polynomial
$$
 \left(\sum_{x=-8}^7 t^{x^2}\right)^{32n}
 \left(\sum_{x=-8}^7 t^{2x^2}\right)^{96n}
$$
of mass $2^{512n}$. This follows from the squared packing identity. The [integer recurrence](../reference/prices.py) computes its cumulative counts. [integrate.py](integrate.py) buckets energies by the rounded price center, including all tail mass.

For either price sum $F$ in a group, let $m=E_P F$, $v=E_P(F-m)^2$, $q_4=E_P(F-m)^4$. Then
$$
 |E_{Q_g}F-m|\le\sqrt{(D_n-1)v},\qquad
 (2-D_n)v-\sqrt{(D_n-1)q_4}\le\operatorname{Var}_{Q_g}F\le D_n v. \tag{2}
$$
For the mean, apply Cauchy–Schwarz to $(\rho-1)(F-m)$. The upper variance follows by comparing around $m$. For the lower variance apply the same difference bound to $(F-m)^2$ and subtract the squared mean shift. Under $P$, $v$ is the sum of the eight variances. The group fourth moment is the sum of the individual centered fourth moments plus six times the products of variances over unordered distinct pairs. See [GroupMoments.lean](GroupMoments.lean). The lower calculation is used only for $A$ and only on records with all group pairs certified.

Sum the mean intervals over groups. If all group pairs pass, the true variances add exactly by pairwise independence. Otherwise the upper bound adds $2\sqrt{v_g^+v_h^+}$ for each unordered uncertified group pair, once regardless of how many projections failed. Here $v_g^+$ is the group upper bound in (2). This use of Cauchy–Schwarz permits even identical images. The [control test](controls.py) checks a repeated row and recovery after adding one pivot.

## Allowing the penalty to vary

Use any joint law satisfying (1). In particular this can be the law conditional on $Z$, or a mixture over earlier prefixes. Take $a\ge E A$, $b\ge E B$, $s^2\ge\operatorname{Var} A$ and $t^2\ge\operatorname{Var} B$ with $s,t\ge0$. Write $h=K-a$. Return 1 when $h\le0$. Otherwise let $r=(A-a)_+$ and $Y=\kappa B$. Since $hp\le Y+rp$, applying this inequality twice gives
$$
 h^2p\le hY+rY+r^2p\le hY+rY+r^2.
$$
Now $E r^2\le s^2$ and $E r\le s/2$, since the positive part of $A-E A$ has half the first absolute centered moment. Center $B$ and apply Cauchy–Schwarz to get $E[rB]\le s(b/2+t)$. It follows that
$$
 \boxed{\Pr[J\mid Z]\le\min\left(1,\tau+\frac{\kappa b}{h}
            +\frac{s^2+\kappa s(b/2+t)}{h^2}\right).} \tag{3}
$$
The code uses the tighter unrounded variance upper bound for the standalone $s^2$ and rounds standard deviations up for the cross term. [PriceVariance.lean](PriceVariance.lean) checks the second-order inequality, one-sided expectation and cross term. In `correctedPrice` the penalty variable already includes $\kappa$. The proof never divides by the random quantity $K-A$ and allows arbitrary dependence of $A$ and $B$.

## What remains over earlier prefixes

Use billions of price units here. For any fixed root and query, the following four bounds under the honest law given $I$ would suffice to put the conditional probability of $J$ at or below 1%.
$$
 E A\le350,\quad E[A+101B]\le496,\quad
 \operatorname{sd}(A)\le4,\quad\operatorname{sd}(B)\le0.2. \tag{4}
$$
Indeed $159.44\le h=509.44-E A\le509.44$ and $100\kappa E B\le h-13.44$. Use $\tau\le10^{-6}$ and (3). The last arithmetic is [chargeUnits and percent](PriceVariance.lean) and the tail is [retryTail](../harmonics/PairBudget.lean). The unconditional probability of the joint event is then at most $\Pr(I)/100$. The 1% target is a diagnostic chosen for this investigation.

The remaining variation is explicit. Let $\mu_A(Z)=E[A\mid Z]$ and $V_A(Z)=\operatorname{Var}(A\mid Z)$ under the reached law. Then
$$
 \operatorname{Var}(A)=E V_A(Z)+\operatorname{Var}(\mu_A(Z)).
$$
Use [mixture](PriceVariance.lean) and likewise for $B$. For any center fixed before $Z$, the larger squared distance to the endpoints of a conditional mean interval bounds the squared distance to the true mean at that observation. This permits interval estimates without replacing a variance by the variance of upper bounds.

For example, it would suffice to bound the expected conditional variances by $2.04^2$ and $0.013^2$, and the standard deviations of the conditional means by 3.44 and 0.199, respectively, in addition to the two mean conditions. Both squared sums fit (4). The saved examples satisfy the within-observation limits separately. They give no proof of the expectations or of the variation between observations.

Alternatively apply (3) at each earlier observation and average the capped result directly. This gives $\Pr[J]\le E[1_I\Lambda(Z)]$ in the reached experiment, where $\Lambda$ is the right hand side of (3). Neither approach permits averaging the 13 chosen observations as if they came from one honest root.
