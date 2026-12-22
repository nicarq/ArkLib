# Pricing the original multiplier

Use the experiment and notation in [the report](README.md). Integrals below are over the reached subprobability, including the original early selection. Write
$$
 p=\gamma\beta M/g,\qquad c=\gamma\beta S/(\alpha g),\qquad
 h=\alpha/g,\qquad L(x)=p+c(x+4x^2/3).
$$
The original centered sum is $x_D=h\sum_i z_i$. We use the no-merge charges and the placement rules in `general/README.md`, `collective/mixture.py`, `halfrows/README.md`, `residualrank/README.md` and `residualrank/response.md`. Keep the original weights $w_i$ with sum one, including splitting a half-group's weight and price together.

## All positions together

Write $A$ for the sum of uncapped image quotes. At $x=x_D\le .8$ the existing reserve inequality gives
$$
 c x\le (1-x)(A-p).
$$
For $.8<x<.99$ use the tangent of the sextic from `general/README.md` at $.8$. Its slope is nonnegative, as is that of $L$ here. At $.8$ the same reserve comparison applied to $L(.8)+H(.8)$ gives at least $p+4c$. Thus $A\ge p+4c$ on this interval. For all three branches of $m$ we obtain
$$
 c\,m(x_D)\le c-p+\min(A,p+4c).
$$
Capping at one leaves this upper bound intact, including separate caps on nonnegative terms followed by the sum cap. On exceptions we may take the price equal to one. The clipped reserve and multiplication by arbitrary nonnegative weights are proved in accepted `ImageReserve.clipped`, `price` and `weighted`.

Let $A_*$ be the aggregate quote capped at one on the current good event and one outside it. The comparison budgets giving the previous image reference bounds also bound this integral. Indeed on each good prefix $A_*$ is at most the sum of the known nonnegative charges, the capped total of missed charges and the other individually capped charges. A comparison on a successful branch uses only its own nonnegative charge, dropping other stops first. Outside the good event use the already counted exception. The retry power included in the old reference only enlarges the bound. Use either line
$$
 \int A_*\le B,\qquad
 B=0.003899691+\mathcal L_T+\Delta_{104}
 \quad\text{or}\quad
 B=0.003899826+\mathcal L_{20}+\Delta_{104}.
$$
The later line uses the 36 extra comparisons in `interiors/price.md` and `twolive/README.md`. Thus
$$
 \int m(x_D)\le k(B)=\min\{5,1+(B-p)/c\}.
$$
If $B\le .004$, then $k(B)\le1.052$. In this case [the conditional integration](energy.md#integration) gives $\int D\le 2.724124496$. The two image costs in $B$ still need their own proofs.

## The shifted tail

For $v\ge0$ let
$$
 R(v)=\mathbb E_{\rm initial}[( (P-\beta V)/S - v )_+]
$$
using one raw proposal per level through L2, keeping the same setup and charging zero on stops. Thus $R(0)$ is exactly the old $D_0$. At any prefix the conditional $U/S$ is at most $v$ plus the prospective conditional mean of this shifted positive part. Multiply by the actual multiplier on the constant and bound it by five on the tail. Under the first-success comparison through L1 with density $\lambda$ this gives, for each $v$,
$$
 \int D\le \frac{\gamma S}g\left(v k(B)+5\lambda R(v)\right).
$$
The inequality holds simultaneously for all cutoffs. The infimum may be taken outside the integral. The same identity with any upper bound on the multiplier integral is proved by accepted `ShiftedTail.integrated`. Its `reserve` theorem uses the image comparison directly, and `diagnostic` and `narrower` check two numerical implications after the early transfer.

For the earlier reference with both image costs zero and $\lambda=1.003291$, any one row below suffices to cover 100,309 ppb. For the later reference with both unresolved costs zero, using $\lambda=1.000421$ from `pooledcost/guards.md`, the last column suffices to cover 100,174 ppb. Each entry is a **sufficient cutoff**. No tail estimate of these sizes is known here.

| $10^9v$ | Earlier $10^9 R(v)$ at most | Later $10^9 R(v)$ at most |
|---:|---:|---:|
|0|8006|8018|
|10000|5942|5948|
|20000|3878|3878|
|30000|1814|1808|
|35000|782|773|
|38000|162|152|

[cut.py](cut.py) also checks both choices of transfer for both budgets. The shifted test can help for costs spread over many proposals. A rare large cost may still require nearly the original slope five.

### Why one cannot simply replace the multiplier

For an illustration on arbitrary arrays only, in block 29 let the first output be 128 identical field words with digits $(-8,-8,-8,-8,-8,-8,-8,-7)$ in ascending order. Give the second output digits $(-8,-8,0,0,0,0,0,0)$ and all eight others the field word one everywhere. Assign the other blocks their structural-zero convention. For this array all 80 nontrivial prices are in band zero. Price every column with other energy 60,000 on one artificial enabled pass. [obstruction.py](obstruction.py) checks the original quartics, pooled tariff and thresholds. They give $x_D=0.894442789399\ldots$, $V=10732018835$, $U>0$ and $m=5$. Mix 1/10,000 of this array with a zero array of $U=0$ and $m=1$. The mean multiplier is 1.0004 and the multiplier weighted by $U$ is five. No feasibility as a physical history or actual probability is claimed.

## Separating the 176 covered images

Let $K$ consist of the known 132 whole and eight split images of `halfrows/README.md`, and the 36 remaining positions of blocks 23 through 28 covered by `interiors/price.md`. The residual set $J$ has 124 positions, including all of 15 and 29. Use the actual designation of rows. The nominal weight of $K$ is $w=20567920217/46095619198$.

For $v_i=h z_i/w_i$ each local quote is at least $w_iL(v_i)$. This holds also for the corrected residual quote since its sextic and seven times its correction are nonnegative. The identity
$$
 L(y)\ge p-3c/16+2c\,y_+
$$
follows by completing the square about $\pm3/8$. Let $a$ be the sum of the $K$ quotes capped at one, and use one on the paid exceptional set. Put $q_*=w(p-3c/16)$. Whenever $a<1$,
$$
 a\ge q_* + 2c\sum_{i\in K} (h z_i)_+.
$$

Recomputing the $K$ reference terms only with the constants of `residualrank/response.py` and the weights in `collective/mixture.py` gives at most 1,736,086 ppb including the two respective grid densities and early selection. Allow another 140 ppb. This covers all earlier reserves at $2^{-76},2^{-159},2^{-91}$ and the full later comparison and exception cost $139788128\cdot10^{-15}$ from `interiors/price.py`, including unused terms for the end blocks. Thus
$$
 \int a\le .001736226.
$$
This uses the same comparisons on the same good fibers as the full image estimate. It does not request a new moment guarantee on the 36 images. The exact weight and totals are checked in [reserved.py](reserved.py).

For a residual band $i$ let $\pi_i(e)$ be the quartic with its rounded full-cell reference mean subtracted, with coefficients, scaling and means from `collective/mixture.py` and `pooledcost/certificate.py`. For each of the eight planes write $e$ for the weighted digit energy. Let
$$
 Z=\sum_{j\in J}\sum_{\rm planes}(\pi_{i(j)}(e))_+ .
$$
One may assign zero on structural-zero positions and everywhere $a=1$. The positive part handles the allowed zero-price choices. In particular it is unsafe to assume every residual quartic at zero is nonpositive.

Since $m(x)\le1+5x_+$,
$$
 m(x_D)\le1-\frac{5q_*}{2c}+\frac{5a}{2c}+5h Z .
$$
At $a=1$ this is automatic. The intercept is nonnegative. Integrating without any pass denominator gives the master bound
$$
 \int m(x_D)\le
 1+5\left(\frac{.001736226-q_*}{2c}+h\int Z\right).
$$
The constant inside parentheses is below .049414. The exact computation always retains the rational constants. Accepted `ResidualProjection.quadratic`, `point` and `average` give the algebraic steps. Combine with `NarrowEnergy.energy` for the actual charge. Below are three ways of certifying the remaining integral.

## A test using only squared deviations

Set $y=e-4816$. For bands in order 0,1,2,3 the intercepts and slopes
$$
 A=(56271646,27774593,11902741,10903321),\qquad
 B=(388,207,296,292)
$$
give $(\pi_i(e))_+\le A_i+B_i y^2$ on every integer energy. The option sets for the 124 slots follow by sorting the actual ten bands in each block and allowing every prior designation of the required size.

| Possible bands | Number |
|---|---:|
|0|20|
|1|21|
|2|4|
|3|66|
|0 or 1|5|
|0 or 3|4|
|2 or 3|4|

For a slot $j$ take the maxima of $A$ and $B$ separately over its possible bands. Denote the second maximum by $B_j^*$. Then
$$
 \int Z\le 24239882408+\int\sum_{j,\rm planes} B_j^* y^2,\qquad
 \sum_{j,\rm planes}B_j^*=297912.
$$
Here the squared term can be set to zero on the branches excluded in defining $Z$. A weighted average at most 500000 therefore gives $\int Z\le173195882408$, $\int m\le3.769034171$ and $\int D\le8.992255406$. This is a test on the actual reached law and tolerates different errors in different slots.

## A pairwise projection criterion

This version concerns the 128 scalar field words of each unresolved image, each of which supplies one digit per plane. Work on its own raw comparison fibers before selection, with its designation, band and test already determined and stops dropped only against nonnegative upper bounds. On every retained nonzero fiber require uniform scalar words. Partition them into classes with pairwise independence across classes. For affine words of a uniform field vector this requires nonzero linear parts and allows a class for each projective direction. No restriction on constant offsets is needed. The same setup can be used in all images.

Let $w_i$ now be the digit weights, 32 ones and 96 twos. Write $B=\sum_C(\sum_{i\in C}w_i)^2$, including diagonal terms. For $q=2^{32}-99$, $\rho=2^{32}/q$ and $\epsilon=(85/2)99/q$, each centered digit square $X_i=d_i^2-43/2$ has $|\mathbb E X_i|\le\epsilon$ and $\mathbb E X_i^2\le\rho\cdot1513/4$. Indeed the full digit grid has zero mean and second moment $1513/4$ for this quantity, and the 99 omitted words cost at most $85/2$ apiece for the mean. For $y=\sum_i w_iX_i$, within a class apply Cauchy, and across classes use the product of the two means. Thus
$$
 \mathbb E y\le224\epsilon,\qquad
 \mathbb E y^2\le\rho\cdot(1513/4) B +224^2\epsilon^2.
$$

[paired.py](paired.py) checks all energies for a tighter upper $a_i+b_i y+c_i y^2$ on the positive quartic. In order, the triples are
$$
 (9618240,120274,376),\;
 (5313800,65200,200),\;
 (1600176,43158,291),\;
 (1695001,44112,287).
$$
Use this nonnegative polynomial as a whole to remove stops. Substitute the conditional means above before maximizing over the possible bands, multiply by eight for the planes and 1.000421 for early selection, then round up per image. The script also rounds the final multiplier and response upward separately.

| Upper on $B$ | Integral of $Z$ at most | Multiplier integral at most | Response integral at most |
|---:|---:|---:|---:|
|416|49930722392|1.974127020|4.851448819|
|1000|114237336377|2.910518141|7.011680070|
|1600|180305775441|3.872563812|9.231095739|
|1670|188013759991|3.984802474|9.490027567|

The first line only needs pairwise independent words on each indicated fiber. For a reached union of missed comparisons of mass $\delta$, restrict the calculation to the complement and add $5\delta$ to the multiplier bound. The affine intercept is nonnegative and the restriction is removed against nonnegative costs. Testing only the rows selected after seeing prices would not provide this hypothesis.

## Alternative rank criteria

These are independent sufficient tests on the same local fibers. Use the full field alphabet and actual canonical digit injection on every word. A uniform basis of $r$ coordinates has a comparison to the balanced grid at density $\rho^r$. No independence of the eight planes within one field word is asserted.

**Fixed words allowed.** Suppose the image on its retained fibers has an affine law of dimension at least 119. Keep any 119 basis coordinates and allow the nine remaining words to be completely arbitrary. For a basis contribution $e_0$ and missing weight $W$ the plane energy lies in $[e_0,e_0+64W]$. The positive quartic is convex on the integer grid by the second differences checked in [duplicate.py](duplicate.py). Use the larger endpoint. For an upper bound move every missing weight to a site of weight two. If a lost weight-one site is exchanged with a retained weight-two site of digit square $x$, the old subinterval $[2x,2x+64]$ lies in $[x,x+128]$. This is a direct coupling on the comparison grid. [rank.py](rank.py) uses 32 ones and 87 twos for the retained grid, maximizes the two endpoints per energy, and applies density and early selection. The resulting bounds on $\int Z,\int m,\int D$ are 176542972653, 3.817772324 and 9.104693124.

**No constant words.** Dimension at least 97 suffices by a separate comparison. On an affine fiber choose $r$ basis words and let $W$ be the total weight of the nonbasis terms. At fixed basis values apply Jensen to replace all nonbasis terms by $W$ times one such digit square, averaging over its index with probabilities proportional to weight. If $W=0$ this is omitted. For each chosen dependent word choose a basis word with nonzero coefficient in it. With the other basis words fixed, these two words are individually uniform. Apply Jensen again to their two weighted terms, replacing the digit squares by a common one with the sum of their weights. Averaging now gives the same cost as a single uniform word at that weight, independent of the other basis words. This works for an arbitrary affine relation and the other coordinates can be used in that relation.

On the independent grid one may move weight from a smaller coefficient to a larger one for an upper bound. Conditional on the other words, convexity and averaging the two orders of the pair proves this. Equivalently the symmetrized convex function is increasing in distance from the balanced split. Thus the worst sorted weights are one of weight $2(129-r)$, 32 ones and $r-33$ twos. They majorize the collapsed weights because their first entry is maximal, the remaining entries are at most two, and every entry is at least one. The last phrase applies to the candidate weights being bounded as well. [duplicate.py](duplicate.py) checks all ranks from 97 through 128. The worst upper bounds are 182304389290, 3.901666328 and 9.298234527 respectively.

These projection tests do not require simultaneous independence across positions. The unknown part is providing the requisite separate fiber comparisons, or controlling their aggregate violations, for the actual remaining positions.
