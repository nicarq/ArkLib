# Averaging the middle harmonics over the earlier draws

## What is being averaged

Use the [same physical rows and carried middle digit](../shortspan/modes.md#physical-rows). At a reached L2 prefix let $\mathbb E_B$ refer to **one fresh proposal**. All outputs use the same support and signs in each block. Let $\|\cdot\|_2$ be the second norm over the earlier shared tape and actual first-passing draws. Extend each quantity below by zero off arrival at L2 and the [good row event](rows.md). This is an unnormalized restriction. There is no division by the probability of the row event.

For $m=2,4$ expand the $m$th power of the first harmonic $A$ as in [four first harmonics](../harmonics/argument.md#four-first-harmonics). An occurrence carries an output index $i$, weight $w_i$ and a formal sign, with multiplier $w_i/2$. Among ordered tuples discard those with a pair of equal indices and opposite formal signs. For each remaining tuple take the signed sum $v$ of its rows. Retain only the twelve blocks from [the layout](rows.md#layout-and-scope). Define
$$
 \ell(x)=1-|\cos(\pi x/128)|,\qquad
 \Phi(v)=\exp\left(-\sum_{b,s}\rho_s\ell(v_{bs})\right)
$$
on those blocks, with $\rho_s=.245$ for shifts 0–120, $.190$ for 121–125 and zero otherwise. Let $S_m$ be the sum of these $\Phi$ values with the indicated sign and output weights. Each summand is nonnegative. Dropping the other blocks can only increase the character bound, by the [colex calculation](../powers/argument.md#two-facts-about-the-colex-law).

The cancellations give
$$
 \mathbb E_B A^2\le683(416+S_2),\qquad
 \mathbb E_B A^4\le683^2(3\cdot416^2+3\cdot832S_2+S_4).
$$
Here $S_m$ denotes the sum for degree $m$, distinct from the physical witness of the same subscript elsewhere. Two complete cancellations have three matchings of mass $416^2$. For one cancellation there are six choices of the pair, leaving a noncancelling pair. The remaining sum is charged directly. No minimum over signed pair costs is used. The formal signs expand cosines. The common support and actual signs enter the character expectation separately.

For the remainder $R$ use the [same parity-grid calculation](../shortspan/modes.md#first-three-frequencies). Let $D$ be the nonnegative sum of the following residual bounds, with the same output weights and the twelve-block $\Phi$.

* At equal indices allow masses 23 and 466 for $2x$ and $3x$.
* At distinct indices allow masses 45, 21, 21 and 10 for the pairs $(2,2),(2,3),(3,2),(3,3)$, with the two relative signs averaged.

The squared remainder has constant coefficient at most 38 and its first harmonic contributes a nonpositive expectation. Keep the [previous high-mode exception](../shortspan/modes.md#a-fourth-moment-over-the-earlier-draws) of $10^{-6}$ jointly over all columns. Outside that exception $\mathbb E_B R^2\le38\cdot832+1400+D=33016+D$, and $R_+\le7520$. We now prove, for each column,
$$
 \boxed{\|S_2\|_2\le117,\qquad\|S_4\|_2\le244000,\qquad\|D\|_2\le67.}
$$
These norm estimates do not imply that every realized sum is below its norm bound. The [price argument](prices.md) uses the norms directly.

## How many factors use a digit

The independent coordinates on a local fiber are raw field words in the selected T1 products. Each physical coefficient uses a singleton $X$ or one of $X+Y,Y-X$ made from balanced logical digits. Within a cell a raw word enters at most two physical coefficients. For an occurrence of one output index, rotating through all shifts visits any physical coefficient once. At one shift, two outputs of the same packed pair use the joint law of the two underlying digits. An offset at row 33 can translate a field word before taking its digit. A translate of a uniform field word remains uniform. We count the uses of the original word even if its translates differ.

For nonnegative functions of independent coordinates, if each coordinate enters at most $d$ factors, then
$$
  \mathbb E\prod_i f_i \le \prod_i(\mathbb E f_i^d)^{1/d}.
$$
Integrate one coordinate at a time, applying Hölder to the affected factors with ones as padding. The updated factors are the conditional $d$-norms, and subsequent integrations average their $d$th powers. This proves the inequality by induction. The argument applies after removing the indicators of later stops on each nonnegative local comparison.

For $m$ occurrences define an effective multiplicity $h$ as follows.

| Root case | Early $h$ | Late $h$ | Justification |
|---|---:|---:|---|
| Periodic, response rank at least eight modulo two-periodic vectors | 2 | 2 | Cauchy–Schwarz on the two groups, then at most $2m$ uses per raw word within either group |
| Repeated bands or two types | 3 | 1 | At most three appearances per template for each occurrence on the early side. All ten late products are distinct and independent of the three template products on the local fiber |

For a phase involving $m$ occurrences put $d=2mh$. In the periodic case the second norm first uses the fourth norm of each group. Within a group the per-coordinate count is $2m$, giving a site moment of order $8m=2d$. In the repeated case the early and late factors depend on disjoint independent coordinates conditional on the fixed observations, so one can apply the two bounds separately. In either case each site contributes at most
$$
 \left(\mathbb E\exp(-2d\rho_s\ell(v_{bs}))\right)^{1/(2d)}
$$
to the second norm. The residual modes use the number of distinct output indices in place of $m$.

At a given site there are at most $2m$ independent field words. Replace their balanced digit strings by independent uniform full strings. The density penalty for that site is at most $(2^{32}/q)^{2m}$ **inside** the displayed root, including for translated words. Within one site a word is never used at different translates. The two sides in a block use different templates, and the word map within one cell has no duplicates before packing. The power of $2^{32}/q$ per site after taking the root is at most $1/2$. There are $12\cdot126$ sites. Including first-passing transfer, a common norm multiplier is bounded by
$$
 \sqrt{(251/250)(2^{32}/q)^{3072}}\le10023/10000 .
$$
This deliberately overcounts the density. It needs no joint grid law on different translates.

## A finite one-site check

At a shift, count each singleton occurrence as one unit and each paired occurrence as two, including repetitions. Let $n$ be the resulting count for a term of $S_m$. After combining equal logical inputs, let $c_i$ be the positive absolute values of the nonzero integer coefficients. Then
$$
 1\le c_i\le m,\qquad \sum_i c_i\le n\le\min(2m,\sum_i c_i^2).
$$
Indeed repetitions of one physical index have the same sign in the noncancelling tuple. For a pair with signed multiplicities $a,b$, the transformed weights have squared sum $2(a^2+b^2)\ge2(|a|+|b|)$. The singleton inequality is $a^2\ge|a|$. See [phaseNorm and repetitions](Rotation.lean). Distinct output indices at one shift refer to different physical coordinates even at a wrap.

Enumerate all sorted lists with entries at most $m$, sum at most $2m$ and squared sum at least $m$. Use the larger allowed $n=\min(2m,\sum c_i^2)$. The [site checker](averages.py) finds the worst expectation over all coefficient signs. With independent uniform $X_i\in[-8,7]\cap\mathbb Z$ it checks at $\rho=.245$
$$
 \mathbb E\exp\left(-2d\rho\,\ell\left(\sum_i\pm c_iX_i\right)\right)
 \le\exp(-2d\rho n a_{m,h}).
$$
For $\rho=.190$ the same rate follows by concavity of $x^{190/245}$. The entries below are millionths.

| $m$ | $h=1$ | $h=2$ | $h=3$ |
|---|---:|---:|---:|
| 2 | 6,075 | 5,846 | 5,636 |
| 4 | 5,347 | 4,707 | 4,227 |

The calculation convolves the exact symmetric laws of $2X_i+1$ and handles the offset $-\sum_i\pm c_i$ separately. It uses [interval cosine losses](../shortspan/mode_bounds.py), the upward-rounded repeated squaring from that check on the left and $(1-x/2^{22})^{2^{22}}$ rounded down on the right. The [controls](controls.py) compare direct integer sums and include a strict loss from replacing shared inputs by independent copies. Increasing 4,227 to 4,228 fails the computed comparison.

For $D$ do the same calculation without a weight $n$. Use rates $.024$ for one index and $.041$ for two, with $d=2h$ and $4h$ respectively. At a single index enumerate coefficients $(k)$ or $(k,k)$, $k=2,3$. For distinct indices include all independent combinations of these lists and the shared-pair case $(|k-l|,k+l)$ with zeros removed. All [219 comparisons](averages.log) pass.

## Adding the costs

Within one block an occurrence crosses at most 32 singleton sites. Its total weighted count is at least $2(121\cdot.245+5\cdot.190)-32\cdot.245=53.35$. Thus, by the second-norm triangle inequality with total formal coefficient weight at most $448^m$,
$$
 \|S_m\|_2\le 1.0023\cdot448^m
   \exp[-53.35m(7a_{m,h_{\rm early}}+5a_{m,h_{\rm late}})] .
$$
The summed residual uses $121\cdot.245+5\cdot.190=30.595$ per block, giving
$$
 \|D\|_2\le1.0023\left[
 832\cdot489 e^{-12\cdot30.595\cdot.024}
 +199872\cdot97 e^{-12\cdot30.595\cdot.041}\right].
$$
The [outward-rounded bounds](averages.log) imply the three stated limits. They apply to the common distribution before the L2 search, including the selection of earlier successful nonces.
