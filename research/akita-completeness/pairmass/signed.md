# Signed responses before nonce selection

## One common draw

Use the [joint experiment](../harmonics/argument.md#experiment-and-event). Fix the actual pre-L2 history, including $S_2$, all $T_2$ images and reused setup addresses. Extend unused draws. In each of 30 blocks independently choose a uniform support among the first $2^{98}$ colex ranks of weight 31 out of 128. Given the supports the same 930 independent signs drive **every** column. The ten opening coordinates are fresh and shared across all 30 blocks. All expectations on this page are before conditioning on a pass.

Let $N=512$. Physical cells $r,r+512$ form one pair. Its 256 logical coefficients have weights 1 on indices divisible by four and 2 otherwise, of sum 448 and squared sum 832. Pair $r$ enters columns $3r,3r+1,3r+2$ modulo $N$ for the low, middle and high digits. Use subscripts of the **output** column for the following variables, with this permutation applied separately to each plane.

* $X=\sum w_i(x_i^2-22+p_i)$ uses the low digit and its parity.
* The exact [middle expansion](../harmonics/argument.md#splitting-the-middle-digit) is $9632+A+R$ with $A$ the first harmonic and $|R|\le7520$. Its phase depends on parity.
* $Z$ is the [centered high proxy](../residue/argument.md#raw-quadratic-forms), including the multiplier $3/126976$, or zero when capped.
* $D$ is the [projected opening deviation](../excess/argument.md#charges-before-the-point), zero outside the first 240 columns.

With the [prior centers and moment bounds](../score/digits.md#what-the-column-certificate-means), put $Y=X+A+Z+D$ and $g=Y+R$. On a pass, non-image energy is at most $u+g$. In particular the sign of $R$ can be retained until after computing the sum over columns. Unconditionally $\mathbb E R^2\le v$ and $\mathbb E Y^4\le w^4$.

## A bound uniform in the linear weights

For real weights $s$, write $\bar f=N^{-1}\sum_j f_j$ and $L^2=\overline{s^2}$. The following deterministic checks at the given history suffice for
$$
 \|\overline{sR}\|_2\le47L,\qquad
 \mathbb E(\overline{sg})^2\le(288^2+157665p/512+1)L^2 < 304^2 L^2
$$
where $p\le30$ is an opening multiplicity. The final strict comparison of constants is understood before multiplication by $L^2$.

Partition the **physical pair indices** by residue modulo 32 into groups of 16. Apply each plane's permutation to the weights. Require bounds on the diagonal second moments of $X,A,R,Z$ of 350000, 285000, 32000 and 1600 respectively. For any two distinct indices in a group require absolute raw cross moments at most 200 separately in $X$, $A$ and $R$. For $X$ versus $A$ allow any two indices, including the same index. Require the one-row low squared distance at least $900000000$ and the leading squared norm at most $36000000$ in the [weighted distance](../harmonics/argument.md#mixed-moments-with-the-low-pair). Then
$$
 |\mathbb E X_j A_l|\le42\cdot27\cdot448^2
 e^{-(30000-6000)^2/4096000}<1 .
$$

Use $2|s_i s_j|\le s_i^2+s_j^2$ inside each 16-term sum. Its mean square for a given plane is at most $(\text{diagonal}+15\cdot200)/16$ times the average of $s_i^2$ there. Jensen between groups preserves the bound. The two unrestricted mixed terms together cost at most $2L^2$ by Cauchy. Hence
$$
 \|\overline{s(X+A)}\|_2^2\le ((350000+285000+30\cdot200)/16+2)L^2,
 \qquad \|\overline{sR}\|_2^2\le(32000+15\cdot200)L^2/16.
$$
Take roots at most $201L,47L$. Add $40L$ for $Z$ by the triangle inequality. For $D$ use the [shared-point calculation](shared.md#linear-weights). Independence of that point from the masks gives a cross term at most $2\cdot288\cdot.001 L^2$. Rounding the additional constant up to one covers this and the small off-class cost. See [quadraticSum, pairCost and groupedRates](PairMass.lean).

### Certifying cross moments

[The lag calculation](lags.cpp) checks all 3,840 within-group pairs. For each of the four physical cell combinations, translate the first row to lag zero and sum over all 128 relative lags. The orbit weight is 416 for lags divisible by four, 384 otherwise. Simultaneous translation permutes shifts within each input block. A common sign on a site is harmless and individual wrap signs exchange the two relative signs. Use the [earlier translation bounds](../residue/argument.md#rotations) and the [colex character loss](../harmonics/argument.md#loss-for-signed-rows).

* For $X$ take the minimum parity count of the two rows and their XOR, each after deleting a heaviest circular interval of 14 shifts. Every nonconstant label pair has an odd combination after removing their largest common power of two. The loss coefficient $.018$ is below $.239\cdot.076$. Multiply the attenuation by $42^2$.
* For $A$ use $683(\Phi(x+y)+\Phi(x-y))/2$, where $\Phi$ is the colex attenuation of the full signed rows.
* For $R$, the pair of second frequencies costs $45(\Phi(2x+2y)+\Phi(2x-2y))/2$. For any frequency at least three against the remaining frequencies, the two mass bounds are 30 and 37. Use [partner elimination](../residue/argument.md#middle-digits-and-the-mixed-term) on whichever row has frequency at least three and add both directions. Pairs counted twice only increase the upper bound.

The phase and elimination routines come from [the reconstructed headers](../slices/reconstruct.sh). The summands use integer upper bounds in billionths. The half weights use the even orbit weight before division. [Checks](charges.py) verify the row indices, lag coverage, spectral gaps, diagonal bounds and the physical grid. [Results](charges.log) give maxima of 1, 95 and 5 in the three cross calculations on the six cases.

## The signed part of the price

Use [the last exterior price](../exteriorlaw/pairs.md#the-one-proposal-calculation), threshold $K=1665790164192$, center 51500. Choose a branch maximizing the rounded price at zero for each column. Use the right derivative of that branch's continuous price, multiplied by $N/K$, as $s_j$. This is just a chosen linear coefficient. The argument does not rely on it being a derivative of a rounded maximum. For $L\le98\cdot10^{-6}$ the variance of $\overline{sg}$ is below $.0009$. Subtracting its nonnegative diagonal variances gives the same upper bound on the ordered off-diagonal sum in that normalization. For the six prefixes the second-moment upper bounds are 541 to 575 ppm. This applies to the signed linear part alone.

[The unconditional calculation at a prefix](tail.py) retains the rest of each clipped price. In units of 50 times its original value subtract the chosen slope times $g$. On each interval of width 100 price the upper endpoint and subtract the slope at the lower endpoint. Include both signs. Below $-60000$ there is no mass, since $X\ge-9856$, $A\ge-27\cdot448$, $R\ge-7520$, $D\ge-9520$ and $Z\ge-3\cdot448\cdot930\cdot16^2/126976$. After positive clipping the residual cannot increase. Use the [concave upper envelope](../exteriorlaw/pairs.md#evaluating-a-monotone-cost-from-two-moments) with $|g|\le|R|+|Y|$. Its abscissa lower bound at the beginning of the interval applies even when the two signs partly cancel. At proposed raw event probability $t$, charge the residual using the two moments divided by $t$ and the linear part by its second norm divided by $\sqrt t$. A total below $50(K+1)$ excludes that probability. Transfer through selection by $200/199$ once. The [conditional results](tail.log) cover all choices simultaneously.

## A limitation of signed covariance

[The exact finite example](uncorrelated.py) uses the actual six pre-search price tables and one feasible 126-image selection. It tests the information in $u,v,w$, the remainder cap and the signed cross moments alone. It assigns an artificial law to the moment variables and makes every proposal pass. It supplies no honest execution.

Put $p=1/249$. Partition the 512 columns into groups of nine, padding the last group with a dummy. With probability $p$ choose one member of each group independently and uniformly, giving it multiplier 1 and its eight peers $-1/8$. On a disjoint event of the same probability give each whole group an independent fair sign times $1/8$. Otherwise use zero. Each multiplier has mean zero. Within a group the cross expectation of two different members is $-p/64+p/64=0$, and between groups it vanishes by conditional centering. Set
$$
 R_j=7480\lambda_j,\qquad Y_j=\lfloor6.87w_j\rfloor\lambda_j .
$$
The common second moment is $9p/64$ and the fourth is $p((1+8/4096)/9+1/4096)$. Thus these proxies meet the prior moment and magnitude bounds. Use non-image energy $u_j+\lfloor R_j+Y_j\rfloor$. Every pair of distinct columns has zero signed covariance, even for the separate proxies.

Sort columns by the increase in their final price from the low setting to the high one. Use consecutive groups of nine in this order. On the first event the total price is at least the sum of all low prices plus the smallest increase in each complete group. The dummy costs zero. [Exact evaluation](uncorrelated.log) gives a total greater than $K$ in all six examples. For the [earlier clipped variables](../exteriorlaw/pairs.md#the-variance-of-two-columns), the same baseline and moment ceilings therefore imply
$$
 C/K^2 \ge .63^2/249-.00051>.001083 .
$$
Indeed the sum exceeds its mean by at least $.63K$ throughout that event and the diagonal variance costs at most $.00051K^2$. This explains the change to squared responses. The example does not obey all the stronger spectral and marginal tests on the next pages.
