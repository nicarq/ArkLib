# Integrating over the earlier folds for specified input families

Use the [same reached event and final test](README.md#which-probability). This argument bounds $B$ for each fixed input under the hypotheses below. It does not average over inputs or assume a random rank. It uses neither of the conjectured estimates in [the pair target](pairs.md#an-integrated-target).

## Input hypotheses

Take either of the following routes with all the indicated conditions.

* [Periodic and repeated inputs](../unseen/argument.md#claim-and-scope). Use the [three moment cases](../shiftprice/README.md#statement) for the period and column multiplicity, including the response anchors and the ordinary-query restriction for the two-type example.
* [Local span](../localspan/proof.md#inputs). Require activity and tail span and either the two local tests or the earlier combined deficit at most 42. For the sharper bound require all [57 marked rows](../localspan/README.md#what-is-bounded). This includes [examples of every rank](../localspan/examples.md). Without any marks credited we give a separate bound.

We use three consequences of the earlier arguments.

1. [Whole blocks 0 through 28 and the last six images of block 29](../response/prices.md#the-spanning-class) admit separate uniform field or zero comparisons. Split the first four images of block 29 into four singletons. For the first route, project the [two pairs](../unseen/argument.md#claim-and-scope). For the second route, use the [full marginal comparisons](../localspan/proof.md#full-marginal-with-a-reused-multiplier). Use the earlier one-proposal fibers for each separate group. A fixed subset inherits a comparison by projection. For a comparison in total variation, couple the group to its reference on its own fibers and charge disagreement **before** using exponential moments. Extend all couplings jointly by sampling each auxiliary variable conditionally on the original history. Their joint law need not be a product after the history is forgotten. On agreement use the actual group. Drop the other restrictions when integrating a nonnegative function of its reference. This avoids multiplying a variation error by the maximum exponential price.
2. At $R_2$ let $N_j$ denote the energy of the six response cells and the opening if present, excluding compression. Put
$$
 c_j=20334+\begin{cases}
 14336&96\le j<120,\\
 4816&j<240\text{ otherwise},\\
 0&j\ge240 .
 \end{cases}
$$
   Define $\delta_j=(N_j-c_j)_+$ on a raw L2 pass and zero on rejection. The [coupled signed bound](../shiftprice/joint.md#the-raw-high-contribution) uses $20334=9632+9632+1070$. It gives $\delta_j\le |Y_j+O_j|$ on good passing proposals. Use the actual carried middle and the [paired block version](../pairedlaw/kernel.md#keeping-whole-blocks-together) on the local route. The outer second norm of the conditional fourth moment is at most $G_j$ under the earlier good submeasure on $R_2$. Its integral is at most $G_j$ by Cauchy–Schwarz since the submeasure has mass at most one. [Recalculation](moments.py) gives [these maxima](moments.log).

| Route | Maximum $G_j$ | Common ceiling $G$ |
|---|---:|---:|
| Periodic and examples, $(3,11)$ | 8,858,784,231,247 | $12\cdot10^{12}$ |
| Periodic, $(3,3)$ | 9,115,758,255,048 | $12\cdot10^{12}$ |
| Periodic, $(7,11)$ | 11,931,089,520,916 | $12\cdot10^{12}$ |
| Local or global, both sides credited seven rows | 11,600,102,685,844 | $12\cdot10^{12}$ |
| Local or global, neither side credited | 188,031,351,025,758 | $190\cdot10^{12}$ |

3. The previous [periodic](../shiftprice/prices.log) and [local](../localspan/proof.md#probability-ledger) exception charges fit within two parts per million. Include the cutoff of 7,616 on each of 2,400 T2 cells and the earlier rank, projection, sign-ball, opening and variation costs. The [arithmetic](aggregate.py) reserves $4.2\cdot10^{-7}+(251/250)/5864384+10^{-9}+2^{-39}+2^{-77}+2^{-30}$ plus at most $1.01\cdot2400\Pr[X>7616]$, where $X$ is the independent grid cell. The separate cutoff is at most 22,907 parts per trillion. We do not condition the group comparisons on having reached L3. When using the fourth moment, transfer through L2 once, by $200/199$. When using the images, the whole [first-success comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) costs 1.009. These bounds apply to different summands.

## Deterministic separation

The [layout](exterior.py) has 90 mandatory and 36 further designated images. The fixed choice takes the listed 36 positions before seeing any draws. The full comparisons above justify their use in the [original six tests](../historymass/columns.md#charging-the-designated-cells-under-the-reached-law) on the corresponding good sets. The adaptive bound allows all choices at their prescribed block quotas. This is only a bound on failure of the tests. Using the resulting floors also requires the original restrictions on how the positions were chosen, or the separate uniform comparisons for a prespecified subset.

In one column let $t$ be the number of T2 cells, $m$ the number designated and $n=t-m$. Put
$$
 u=c_j+224{\bf1}_{80\le j<272}+\mu t,\qquad
 \bar E_j\le u+\delta_j+\sum_{i\ {\rm retained}}(X_i-\mu).
$$
Here $0\le\delta_j\le76000$ by the individual cell cap of 14,336. For the fixed choice let $d=h=m$. For the adaptive case use the mandatory count $d$ and the largest local count $h$ ignoring quotas across columns. The $t-d$ candidate cells include all retained ones. There are 174 images in the fixed calculation and 210 candidates in the adaptive one.

Write $s=(u,t,d,h)$, $\sigma=10^6$ and use the [positive integer coefficients](aggregate.py) $\lambda_s$. With $P_m(x)$ from [the one-proposal calculation](pairs.md#the-one-proposal-calculation), let
$$
 H_m(x)=\max_{g=0,50,\ldots,76000}
 \left\{\left\lceil\frac{512\sigma}{K}
   \left(1+P_m(u+(t-m)(x-\mu)+g+50)\right)\right\rceil
 -\left\lfloor\frac{\lambda_s\sigma g^4}{10^{16}}\right\rfloor\right\}.
$$
Use $x=16,66,\ldots,7616$ rounded up from the cell energy. Use $\beta_s=0$ for the fixed case, which always has $n>0$, and $\beta_s=\max_m H_m(\mu)$ for the adaptive case. Define $D_s(x)$ to be the smallest nonnegative integer such that
$$
 \beta_s+(t-m)D_s(x)\ge H_m(x)\qquad(d\le m\le h).
$$
For $n=0$ this is already true because $H_m$ is constant. The prices are nondecreasing. For $n>0$ use convexity of the **unrounded** exterior function at $n$ arguments, each replacing all retained energies by one of the retained energies. Their average restores the actual sum. One extra original price unit covers the ceiling. Round $\delta_j$ down to $g$ for the penalty and use $g+50$ for the price. Average the inequalities for the $n$ retained cells and include any other candidates by nonnegativity. For $n=0$ use just the base inequality. This proves
$$
 \frac{512\sigma A_j}{K}
 \le\beta_s+\sum_{i\ {\rm candidate\ in}\ j}D_s(X_i)
      +\lambda_s\sigma\delta_j^4/10^{16}.
$$
[Independent interpolation](checks.py) verifies all 9,541,233 grid inequalities. This separation allows arbitrary dependence between the image cells, the raw contribution and the choice of positions.

## Averaging on one common event

Let $E$ be the joint event of reaching L3 and failing the last test outside the exceptions. For the adaptive bound allow any legal choice to fail. Suppose $\Pr(E)\ge p_0$. The conditional mean of the last term summed over columns is at most
$$
 \frac{200\sigma G}{199\cdot10^{16}p_0}\sum_j\lambda_{s_j}.
$$
This uses the raw integral above. No conditional fourth moment given success has been assumed.

The candidate cells form 25 groups after omitting the nine mandatory blocks and splitting block 29. For group $b$ let $W_b$ sum the candidate prices with the inputs clipped at 7,616. Clipping does not change the price on $E$. On the group's own comparison, field words embed in the full grid with density at most $q/(q-99\cdot1280)$. The density times 1.009 is less than 1.01. Zero branches cost no more. For any $a>1$, Jensen and the comparison give
$$
 p_0 a^{\mathbb E[W_b\mid E]}
 \le \mathbb E[{\bf1}_E a^{W_b}]
 \le 1.01\prod_{i\in b}\mathbb E_{\rm grid} a^{D_{s_i}(\min(X,7616))}.
$$
Only cells within this single reference group use a product law. For each group choose $a=1+z/10^8$. [Exact dyadic checks](aggregate.py) round the product up and $a^{U_b}$ down to prove that the right side is at most $p_0 a^{U_b}$. Floating point only proposes $z$. Sum the resulting conditional means, all on $E$. The test failure requires more than $512\sigma$ after normalization.

| Choice | $p_0$ | Sum of bases | Sum of $U_b$ | Fourth-moment charge | Total, limit 512,000,000 |
|---|---:|---:|---:|---:|---:|
| Fixed, sharper ceiling | 0.04 | 0 | 352,622,648 | 153,648,242 | 506,270,890 |
| Adaptive, sharper ceiling | 0.125 | 318,725,368 | 75,444,122 | 110,144,322 | 504,313,812 |
| Fixed, no marks credited | 0.55 | 0 | 325,359,654 | 176,928,278 | 502,287,932 |

All [three sums](aggregate.log) contradict the required lower bound. Add the two parts per million for excluded histories to get the stated bounds. These estimates remain above the desired 0.4%. [Matched marginal laws](obstruction.md) show why tighter one-column information by itself need not close that gap.
