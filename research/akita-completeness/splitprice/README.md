# Joint L3 pricing with zero, one or four split images

Fix the admitted input and ordinary query before the [shared ideal setup and honest draws](../historymass/README.md#experiment). Keep the [73,231-byte schedule](../refs/schedule-catalog.tsv#L94). Write $H_3$ for reaching and exhausting the L3 coefficient search and $R_2$ for reaching L2. Use the [original pooled response](../residualrank/response.md) with the same $V,u,x_D,D$ as in [the credit calculation](../signed/credit.md). Write $D_* = 10^9\mathbb E[1_{R_2}D]$.

Suppose blocks 0 through 28 each have the joint comparison of ten whole outputs. In block 29 use ten singletons. The first $n$ have separate comparisons on the first and last 64 words, the others have whole comparisons. For $n=4$ these are the laws in [wide29](../signedcopies/wide29.md) when the tests hold. The $n=1$ line requires whole comparisons also at positions 1, 2 and 3. For $n=0$ every output has a whole comparison. No joint law of the two halves or of different groups is assumed.

Require these local upper comparisons on nonnegative functions for each fixed passing L0 mask, before L1 selection, on a common retained submeasure. Allow a structural zero group as in [the earlier reserve](../repairclass/README.md#the-same-300-outputs). Budget $5\cdot10^{-12}$ of selected mass for all image exceptions including the zero-half omission. For example $4\cdot10^{-12}+2^{-63}+2^{-90}+2^{-2000}$ fits. An additional selected failure mass $e$ adds $10^9 e$ to the joint bounds and $10^9 e(5\gamma S/g)$ to the separate response bounds.

| Split count $n$ | Baseline $B_n$ in ppb | Bound |
|---:|---:|---|
| 0 | 3,692,690 | $10^9\Pr[H_3]\le B_0+D_*$ |
| 1 | 3,695,278 | $10^9\Pr[H_3]\le B_1+D_*$ |
| 4 | 3,703,077 | $10^9\Pr[H_3]\le B_4+D_*$ |

## Repeated rows at all twenty periods

Take the [rank-six separate pairs](../fiveactive/README.md#combining-with-the-300-images) and any fixed ordinary query. At the first eighteen periods use $n=0$ and $R=267920$. At periods 36 and 40 use [the cyclic strip estimates](../cyclic29/README.md) with $n=1$. In both cases [the first 280 outputs](../signedcopies/body.md), [block 15](../signedcopies/point15.md) and the last-block arguments apply on affine fibers at fixed L0 masks. All their lost mass, including any bad-mask exceptions, stays on the original selected budget. The separate opening tests and the zero-half exclusion fit as in the [five-pair calculation](../fiveactive/README.md#combining-with-the-300-images).

| Periods | Original response in ppb | Joint probability |
|---|---:|---:|
| 1–10, 12, 14, 16, 18, 20, 24, 28, 32 | 267,920 | 0.003960610 |
| 36 and 40 | 271,307 | 0.003963555 |

For signed repetitions under [the sign-period proof](../signedcopies/sixteen.md), the $n=4$ baseline applies at every ordinary query. Its remaining response term still needs its own estimate. The $n=0$ baseline likewise applies under [the original periodic or interval conditions](../signedcopies/tail29.md). Both statements use the same fixed-mask affine comparisons.

## Reusing response estimates

For $n=0$ keep the existing response estimate. For a positive split count additionally require the hypotheses of the response estimate being used, with only its image comparisons replaced as above. Let $R$ be its published **response** price in ppb computed with the whole singleton laws, the [fiveactive profiles](../fiveactive/costs.py) and the [original sorted weights](../signed/quote.py). This includes additive opening corrections confined to columns 96 through 111 that use those same weights or their deterministic maxima. Keep the earlier response exception budget including its $5\cdot10^{-12}$ image allowance. Use $C$ from the appropriate column.

| $n$ | Pairs general | Pairs even | Three templates general | Three templates even |
|---:|---:|---:|---:|---:|
| 1 | 356 | 270 | 63 | 41 |
| 4 | 1,438 | 1,090 | 253 | 167 |

| $n$ | Original response $D_*$ at most | Joint $10^9\Pr[H_3]$ at most |
|---:|---:|---:|
| 1 | $1.010414R+240+C$ | $B_1+R+1+C$ |
| 4 | $1.040720R+580+C$ | $B_4+R+2+C$ |

The joint column bounds the response contribution inside the exhaustion calculation directly. The larger multiplier in the middle column is needed for the original $D$ by itself. For $R=292500$ and separate pairs with general support, the two joint totals are 3,988,135 and 3,997,017 ppb. The outputs in [the replay](split.log) are uniform bounds on the changes to the prices. The input and query hypotheses for the original profiles still apply.

## Selection and digit law

At L0 the [coefficient pass](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) depends on the fixed root and masks alone. Write $p$ for its probability. After dropping unrelated stops, the first passing mask has measure bounded by its raw passing measure divided by $p$, by the geometric sum. This is a probability law independent of the shared setup. Integrate each image comparison for **each such mask** against this normalized law. At L1 pay the full factor $1/(1-1.5\cdot10^{-9})$ before dropping the pass wherever allowed by the local comparison. The retained image terms therefore have a common grid factor
$$
 d=(1-1.5\cdot10^{-9})^{-1}(2^{32}/q)^{1280}\le1.000030,
 \qquad q=2^{32}-99 .
$$
This uses the full eight-digit grid of at most 1,280 uniform words per group. We retain the original transfers on exceptional probabilities, response profiles and all tests that average over L0 masks.

Use the [physical cell price](../directl3/images.md#separating-one-cell-from-the-rest-of-a-column) $p_i(e)$ in band $i$. A whole grid cell has 32 weights one and 96 weights two on squared digits. At a split cell the two logical energies $A,B$ each have 16 weights one and 48 weights two. By [packing and convexity before rounding](../halfrows/README.md#the-price-of-140-images),
$$
 p_i(A+B)\le \tfrac12[(1+p_i(2A))+(1+p_i(2B))].
$$
Use one side at a time with its eight digit planes independent on its grid. Average the two side sums on the actual prefix. The term one covers rounding. It cancels on centering.

## The baseline

Let $Q_b$ be the whole sum or the average of the two side sums for group $b$, with the prices just given. Let $\mu_b$ be its exact grid mean, one side for a split. Set structural zero sums to their means. Then $V\le\sum_b Q_b$. The [credit guard](../signed/credit.md) uses its original centered quartic upper prices. In blocks 0–5, 10 and 11 use two half prices on every cell, jointly on the whole grid. At each new split singleton apply convexity to its quartic at $A+B$, then use the two side laws separately by the triangle inequality. Thus a split singleton costs the norm of one eight-cell side sum, with no independence between the sides. All other groups use their usual whole grid. The resulting 24th norms of the positive part of $x_D$ are at most 0.219395 for one split and 0.227616 for four. For zero splits the [old bound](../repairclass/README.md#the-same-300-outputs) of 0.216700 also suffices for guarding. The baseline calculation uses the actual recomputed norm bound for each count. Charge $x_D>0.79$ by Markov.

Set $\mu=\sum_b\mu_b$, $g_0=S-\alpha\mu$, $x=\alpha(V-\mu)/g_0$, $p_0=\gamma\beta_0\mu/g_0$, $c_0=\gamma\beta_0 S/(\alpha g_0)$. For zero, one and four splits the means round up to 509,242,679,597, 509,364,681,215 and 509,730,686,069. In all three cases $g\le g_0\le1.05g$ and $2p_0>c_0$. On the guard,
$$
 S-\alpha V\ge g(1-x_D)\ge0.21g\ge g_0/5.
$$
By the [same chord and first-pass comparison](../repairclass/README.md#converting-the-original-multiplier) the conditional joint cost is at most
$$
 (1-g_0/(5S))^{4096}+p_0+c_0x/(1-x)+u/(S-\alpha V).
$$
The last term is at most $D$. Use [the reserve polynomial](../repairclass/README.md#a-convex-price-for-each-group) $f(y)=y+y^2+y^3+y^4+y^5+5y^6$. Weight each group by $1+\lfloor\sqrt{\lceil\mathrm{Var}(Q_b)\rceil}\rfloor$ normalized to sum to one, taking the variance on one grid side for a split. At weight $w_b$ the nonnegative contribution is
$$
 w_b\left(p_0+c_0 f\left(\frac{\alpha(Q_b-\mu_b)}{g_0 w_b}\right)\right).
$$
Apply Jensen first across groups and again within each split to average the two individual polynomial prices. This gives an upper bound even when the half laws are completely dependent. A structural zero contributes only $w_b p_0$, covered by the grid mean. Apply the grid factor once per contribution, then add the guard, image and retry costs.

## Two inverse denominators

For the original $D$, restrict additionally to $x_D\le0.46$. Charge failure at $5\gamma S/g$ times the 24th moment tail. This costs 240 or 580 ppb. For the joint estimate keep $u/(S-\alpha V)$ instead and restrict to $x_V=\alpha(V-M)/g\le0.50$. Charge its complement at one for the event. Bound the positive part of $x_V$ as in [the image guard](../signed/README.md#image-costs-on-the-prefix), with the rounded **whole** centers on all cells. They still sum to at most $M$. Use $1+p_i(2A)$ minus the whole center on a split side and average as above. The 24th norms are at most 0.205367 and 0.213524, giving tails of at most 1 and 2 ppb.

For each guard compute the even norms through 24 and apply the [481-interval upper quantiles](../signed/quote.py) to the positive part, with the relevant cap. Write $r$ for the original response reciprocal list and $r'$ for the new credit list capped at the old 0.8. On every interval the 0.46-capped list is at most $1.010414r$ or $1.040720r$, respectively. The 0.50-capped image list is at most **both** $r$ and $r'$. Thus the joint route can reuse $R$ unchanged apart from the split cells and the tail. Existing nonnegative exception charges remain sufficient since $5\gamma S/g>1$.

For the [sorted response integral](../signed/README.md#combining-dependent-prices), retain the same credit $\beta_0 V$ before bounding with $W_j(Z_j-1)_+$. Only columns $j<8n$ change one price each, since $(3312+29\cdot80)\bmod512=0$. They lie in band zero and miss the weak opening columns. Replace the one cell by the average of its two side prices before sorting, bounding each separately. If $w$ is the previous whole quantile and $h$ the new one-side quantile including the extra unit, the extra weight is at most $(h-w)_+r'$ on each interval. This subtraction is between the two **sorted upper lists** after the integration bound, never between actual random variables. Multiply by the original sorted fourth-power excess and $10^9\gamma\beta_0/g$, integrate and sum over the $8n$ affected cells to get $C$. The other four cells in those columns keep their old price. The extra weak opening calculations use only unchanged cell prices, so the same reciprocal ratios suffice.

## Replay

Run `bash check.sh` with Python 3.11 or later. Set `SRC` to the research archive root if the directory is elsewhere. The script regenerates the tariff in temporary storage, checks the price and denominator calculations and compares the two logs. [The control](control.py) independently convolves whole and doubled-half grids, uses cumulants for the reserve, expands exponential generating functions for the guard moments and inverts the column positions by search. [The main replay](split.py) uses the existing response profiles only on the affected columns. The probability comparisons and applications to the sampler are written arguments.
