# One bound for the remaining 160 images

Use the [fixed-request experiment](../directl3/argument.md#experiment-and-target). Fix any admitted honest root and ordinary query before the ideal shared setup and fresh honest draws. Keep every address reuse, opening, retry budget and challenge law. The [direct 30-variable fp32 schedule](../refs/schedule-catalog.tsv#L94) still uses **73,231 bytes**. No argument here applies to witnesses chosen after setup.

**The remaining distribution estimate is open.** The earlier [140-image calculation](../halfrows/README.md) needed a bound on the probability of crossing a joint price threshold. We can now pay for the size of the excess, use the total energy of each physical column, and include the source moments in the same quantity. The 160 images can have arbitrary dependence. Under the same local comparison, activation, ideal sampler and first-passing hypotheses as in that calculation,
$$
  \Pr[H_3]\ \le\ 0.001146142+\mathbb E[1_{R_2}J].
$$
$H_3$ is reaching L3 and exhausting all 4,096 attempts. $R_2$ is reaching L2 before the nonce search. The expectation uses the original subprobability, with zero cost for stops before L2. For the **0.004 L3 diagnostic**, the remaining sufficient target is
$$
  \mathbb E[1_{R_2}J]\le 0.002853858.
$$
Here $J$ includes the response and opening costs. A uniform estimate at this value for every fixed request would settle that diagnostic. It would leave L4, subsequent folds and the other abort events to check. This result is a reduction with a written application to the protocol. Lean checks the constituent inequalities.

## What the checks establish

The table records the original calculations. The [later middle-digit comparison](../middlebound/README.md) covers the six remaining histories on the conditional trial. It leaves the joint expectation target open.

| Test | Saved entries clearing its own threshold | What is included |
|---|---:|---|
| [Separate image prices](prefixes.log) | 61/70 | Image contribution only |
| [Pool by physical column](prefixes.log) | 70/70 | Same image test with the saving $G$ |
| [Joint price $J$](combined.log) | 59/70 | Images, response and opening, worst residual assignment |
| [Conditional trial](support.log) | 64/70 | Actual columns including response and opening, no row assignments needed |

The first three rows compare the charge on one input with an **expectation budget**. They give no individual exhaustion guarantee. The last row is a separate conditional certificate given the archived moment inputs. It uses the trial test on 63 entries and [the zero-root argument](../blockcover/budget.md#a-necessary-distinction) on one. The [old column calculation](../columnlaw/exact/exact.md) reached 60 against a different sufficient test. The trial includes all those entries plus `classzero2_s0`, `few-extreme_s0` and the two appearances of `scatter6`. Five `classzero0` entries and `classzero3_s0` remain outside it. This says nothing about their actual failure probabilities. The [earlier source analysis](../columnlaw/exact/exact.md#result) flags the width bound on the first middle harmonic in this family.

The archive includes repeated and synthetic histories. There are 68 distinct arrays of 2,400 image energies, with all 35,840 physical column sums checked against [the previous inputs](../columnlaw/exact/fixtures.json.xz). The constants were informed by six earlier histories. The two image-only rows use the same constants and assignments. The checks maximize over every residual set of the prescribed cardinality within each block, even impossible assignments. On `sparse1_s0`, the largest post-pooling image charge, the upper deviation falls from 15,491,558,969 to −1,383,671,829 price units. The charge falls from 0.002928892 to 0.002598181 rounded upward. None of these counts estimates a probability over setup and coins.

## From the L2 history to an affine inequality

Let $U=10^9$, $S=512U$, $t=623/625$, $K=tS$, $\alpha=3/5$, $\beta_0=37/25000$, $\gamma=200/199$ and $\beta=\gamma\beta_0$. At a reached L3 history denote rejection on one proposal by $q$. Use $x=0$ for L3 alone. To include an L4 mark, take $0\le x\le1-q$ as in [recursive transport](../halfrows/transport.md#application-to-l3-and-l4). Write
$$
 z=q^{4096}+\left(\sum_{i=0}^{4095}q^i\right)x,\quad
 Z=\mathbb E[1_{R_3}z],\qquad X=\mathbb E[1_{R_3}x].
$$
At the L2 history let $y$ and $u$ be the conditional expectations of $1_{R_3}(z-t^{4096})_+$ and $1_{R_3}x$ respectively on the selected law. Thus $Z\le t^{4096}+\mathbb E[1_{R_2}y]$. We use [`truncatedMark` and `proposalCost`](../halfrows/HalfRows.lean) with $0\le y\le1$. For each column choose nonnegative $V_j$ and a penalty $L_j\ge0$ with raw mean at most $M_j>0$ such that on every pass
$$
 C(E_j)\le V_j(\alpha+\beta_0 L_j/M_j).
$$
Here $C$ is the [signed-tail price](../slices/support.md#exact-comparison-for-the-signed-tail). A deterministic bound needs just the intercept. Sum over the physical columns. Retain the event multiplier on the intercept, drop it on the nonnegative penalty, and pay $\gamma$ on that term alone by [first-passing transfer](../directl3/argument.md#experiment-and-target). With $V=\sum_j V_j$ this proves
$$
 (K-\alpha V)y\le\beta V+S u. \tag{1}
$$
The same shared prospective draw drives every column. The penalty and price choices must be made before seeing that draw. [The joint price construction](support.md) needs no source cap common to different histories. Even the constant $C\le S$ gives a fallback.

## Charging the 160 images together

Use the [four bands and the convex integer cell prices](../directl3/images.md#separating-one-cell-from-the-rest-of-a-column), denoted by $P_i(e)$. Use the entire interval $0\le e\le14336$. For column $j$ let $m$ be its number of image cells, $i$ its band and $e_1,\ldots,e_m$ their actual energies. Set
$$
 I_j=\sum_{r=1}^m P_i(e_r),\quad
 W_j=\min\left(I_j,m P_i\left(\left\lfloor\sum_r e_r/m\right\rfloor\right)\right),
 \qquad G=\sum_j(I_j-W_j).
$$
Both prices bound the old column comparison. For the second, if $a$ is the floor average, the original price grid uses $u_*+m(a+1)$, an upper bound on the reference center including those images. For the first, use convexity before rounding up. The saving $G$ is nonnegative on each history.

Use the [same root and local observation rules](../halfrows/README.md#the-price-of-140-images) for 132 whole outputs in 23 groups and eight more by their two halves. Denote the 160 other outputs by $A$. For a residual image $r$ in band $i(r)$ use the reference allowance $8\mu_{i(r)}$ from [the residual column of the means table](mixture.log). Write
$$
 R_0=\sum_{r\in A}\left(\sum_{a=0}^7 P_{i(r)}(e_{ra})-8\mu_{i(r)}\right),
 \qquad R=R_0-G+\sum_j(V_j-W_j)=R_0+V-\sum_j I_j .
$$
This identity credits the saving exactly once and permits a negative source adjustment. The image-only diagnostic uses $R_0-G$. For the joint bound use $R$.

Let $d_i$ be the centered prices of the 23 whole groups and the eight split groups, using the rounded full-grid means in [mixture.log](mixture.log). A half contributes half its centered price on twice its energy. Budget one additional price unit per split cell by [the rounded half inequality](../halfrows/README.md#the-price-of-140-images). On a known zero branch use deviation zero since the actual price is below the allowance. The maximal total allowance is 509,958,579,976, bounded by $M=510U$. On the local good sets
$$
 V\le M+\sum_i d_i+R .
$$
This is [`conservation`](Pooling.lean) and [`reprice`](Joint.lean). The known prices can be used as quantities to subtract even when their original source caps fail. Equation (1) is applied to $V$.

## Integrating the comparison

Set $g=K-\alpha M$, $h=\alpha/g$, $p=\beta M/g$, $c=\beta K/(\alpha g)$ and
$$
 F(v)=p+c(v+4v^2/3)+5v^8/4 .
$$
[`reciprocal`, `average` and `collective`](Collective.lean) use $g>0$, $0\le c\le13/2000$, $p\ge c/5$ and the hypotheses of (1). They require no positivity of $K-\alpha V$. Choose the [fixed weights](mixture.py) before any images are seen. Each of the 31 groups and each of the 160 residual positions gets one plus the integer square root of its largest reference second moment bound, normalized across all 191 positions. In a block order residual slots by band then row. Maximize across every possible band assignment. Split the eight half-group weights equally between their halves and split their deviations the same way.

Write $\lambda=32574022025/46095619198$ for the total weight of the 160 slots, and $w_i$ for the other weights. Raise $R$ to at least $-\lambda/(4h)$ in the upper bound on $V$. Then [`knownAndRemaining`](Joint.lean) gives
$$
 J=\min(1,\lambda F(\max(-1/4,hR/\lambda))),\qquad
 y\le\sum_i w_i F(h d_i/w_i)+J+5Su/g .
$$
[`increasing`](Pooling.lean) proves monotonicity on this interval since $c\ge3/500$. The cap uses nonnegativity of all other terms. No conditioning on $J$ is used to evaluate the known prices.

For the known terms, first discard unrelated restrictions using nonnegativity. Then apply each group's own local comparison, keeping its exposure rules. Multiply the bounds by $(251/250)q_f/(q_f-99\cdot1280)$ where $q_f=2^{32}-99$. These are the earlier L0 and L1 selection and full-field to digit grid factors. The [rank reserve](../halfrows/README.md#the-price-of-140-images) costs at most $2^{-76}$. There are no energy cutoffs to charge. On the independent grid within one comparable group, [mixture.py](mixture.py) computes the mean rounded up, then the absolute values of its signed centered moments rounded up through order eight. Binomial convolution bounds the absolute moments of the sum in the sense $|\mathbb E D^k|$. Apply the density comparison to the nonnegative polynomial **before** expanding. No independent law across groups enters. The known sum, rank reserve and $t^{4096}$ together are at most 0.001146142. Finally
$$
 Z\le0.001146142+\mathbb E[1_{R_2}J]+12.526816 X.
$$
For the specified L4 mark the [previous implication](../halfrows/transport.md#application-to-l3-and-l4) gives $\Pr[H_3\lor H_4]\le\eta+(1-\eta)Z$ with $\eta=646/10^6$. $X$ needs its own bound.

## Two sufficient distribution tests

* **One scalar.** Put $D=1_{R_2}\min(250,(R/U)_+)$ and $a=hU$. By [`clipped` and `poolMoments`](Trial.lean), the expectation of $1_{R_2}J$ is at most
$$
 \lambda p+ca\mathbb E D+\frac{4ca^2}{3\lambda}\mathbb E D^2+
       \frac{5a^8}{4\lambda^7}\mathbb E D^8 .
$$
The cap works since $\lambda(5/4)(250a/\lambda)^8\ge1$. For instance, $\mathbb E D\le5$, $\|D\|_2\le25$, $\|D\|_8\le55$ suffice, giving at most 0.002783523 for this term. These are unproved targets on the actual joint distribution.
* **One image at a time.** The [alternative comparison](local.md) uses a separate source correction. With its additional projection hypothesis the image part costs at most 0.002759411 even if different images are perfectly dependent. This hypothesis has yet to be verified on arbitrary roots. It is unnecessary for the first test.

## Replay

From the ArkLib checkout run `bash research/akita-completeness/collective/check.sh` with Lean 4.36.0, built Mathlib packages and Python 3.10 or later with NumPy. Set `PYTHON` to the executable if needed. It builds the research files outside the production tree, checks the [axioms of 31 new and four reused lemmas](axioms.log), and compares the four arithmetic logs and the joint price log. [checks.py](checks.py) compares all supporting lines on toy inputs and independently checks selected production grids by exact fractions. [pack.py](pack.py) accepts the same staged directory as [the fixture builder](../columnlaw/exact/fixtures.py) and a fresh output filename. The compressed [image inputs](cells.json.xz) are included for replay.

The Lean results verify algebraic reductions, weighted averaging, clipping, finite moment comparison and dependence on at most 32 words. The protocol correspondence, packing, numerical bounds and local fiber arguments combine written reasoning and computational checks. The response replay inherits the [earlier moment inputs](../columnlaw/exact/exact.md), including their outward-rounded calculations. There is no end-to-end Lean theorem for arbitrary honest execution here. See [the Graphify record and interpretation](local.md#literature-search).
