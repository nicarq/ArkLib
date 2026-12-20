# Centering the first middle harmonic under shared masks

Use the [raw L2 experiment](../harmonics/argument.md#experiment-and-event). Fix the history before the proposal. Each of 30 independent blocks draws a weight-31 support from the first $2^{98}$ colex ranks. Conditional on the supports the 930 signs are independent and fair. The same signs drive every response row. We never condition on nonce success to take a moment.

For one middle pair, write $a_i$ for the 256 negacyclic rotation rows of length 3,840 with entries in $[-16,16]$. They come from two cells of 128 rows each. Let $z_i$ be the signed sum on the selected sites. Each side has weights $1,2,2,2$ repeated, with sums of weights and squares 224 and 416. Write $W=448$, $W_2=832$, $W_3=1600$. By the [parity-grid decomposition](../harmonics/argument.md#splitting-the-middle-digit), the first harmonic of the middle energy is
$$
 A=-\beta\sum_i w_i\cos(\theta z_i+\delta_i),\qquad
 \theta=\pi/128,\quad 26.1\le\beta\le\sqrt{683},\quad \delta_i\in\{0,\theta\}.
$$
The phase depends on response parity, fixed by the supports since each sign is odd. We use the [archived lower bound](../columnlaw/exact/harmonic_mean.py) $\gamma\le-\mathbb E A$.

## The mask comparison

For a single support $S$ take comparison rates $p_j$ from this table. The last column prices the quartic error in the cosine bound.

| Sites | $p_j$ | $b_j$ |
|---|---:|---:|
| 0–120 | .2455 | 7 |
| 121–122 | .2400 | 7 |
| 123–125 | .2050 | 7 |
| 126 | .0900 | 12 |
| 127 | 0 | 0 |

For every forbidden set $D$ the certificate gives
$$
 \Pr[S\cap D=\varnothing]\le\prod_{j\in D}(1-p_j).
$$
Position 127 is never selected. Within any one band move a forbidden site to a larger available index. Among supports avoiding the old set, those now disallowed contain the larger site. Exchange it with the smaller one. Colex rank decreases and the new support contains the smaller site, so it is distinct from all unchanged supports. Thus the largest avoidance probability for fixed counts occurs at the right ends of the bands.

For each of $122\cdot3\cdot4\cdot2=2928$ counts, [envelopes.py](envelopes.py) uses the [disjoint colex families](../columnlaw/exact/colex.py). A family with fixed sites $T$ and $k$ free choices below $n$ contributes zero if $T$ meets $D$ and otherwise $\binom{n-|[0,n)\cap D|}{k}$. Compare the sum divided by $2^{98}$ with the product by integer cross multiplication.

For $0\le f_j\le1$ both expressions below are affine in each separate coordinate. Their comparison at all Boolean vertices is exactly the avoidance inequality on the zero set. The [`corners`, `productAffine` and `avoidance` lemmas](Avoidance.lean) therefore give
$$
 \mathbb E_S\prod_{j\in S}f_j \le \prod_j (1-p_j+p_j f_j).
$$
For integer $|t|\le64$, use $f_j=\cos(\theta t)$ and
$$
 1-p_j+p_j\cos(\theta t)\le
 \exp\left(-p_j(301150t^2-b_jt^4)/10^9\right).
$$
[`productLoss`](Middle.lean) combines these inequalities. The rational check uses $333/106<\pi<355/113$, the degree-20 upper Taylor polynomial for cosine at the lower angle and the degree-13 lower Taylor polynomial for the exponential at the negative loss. All arguments use $|t|$. Multiply across independent blocks.

## Second and fourth moments

Expand cosines using independent auxiliary signs on their phases. These auxiliary signs only index a sum. Integrating the actual response signs conditional on the supports gives the product of site cosines at the signed row sum. At orders up to four, all site cosines are nonnegative. For an upper bound replace the parity phase cosine by one.

Use the [three-matchings decomposition](../harmonics/argument.md#four-first-harmonics) with a different loss for each site. In one block, for two signed entries $x,y$ use
$$
 L_j(x,y)=p_j[301150(x+y)^2-b_j(x+y)^4]/10^9,
$$
$$
 P_j(x,y)=p_j[301150(x^2+y^2+6xy)-8b_j(x+y)^4]/10^9 .
$$
By [`Harmonic.pairLoss` and `matchingExp`](../harmonics/Harmonic.lean), the sum of the six pair costs $P$ is at most three times the four-row loss. After summing sites, the four-row exponential bound is at most the mean of the three products of pair exponentials. This is a deterministic comparison before summing the indices.

For $L_1,P_1$ sum $\exp(-\sum_j L_j)$ or $\exp(-\sum_j P_j)$ over all ordered pairs and both relative signs, weighting by $w_i w_k/2$. Exclude the opposite-sign pair at identical indices. These cancellations are counted separately. With $v,q$ denoting bounds for $\mathbb E A^2,\mathbb E A^4$, use
$$
 v=683(W_2/2+L_1),\qquad
 q=683^2\left(3(W_2/2)^2+3W_2L_1+P_1^2\right).
$$
The first fourth-moment term covers complete pairings, the second covers any one cancelling pair, and the last bounds the remaining terms by the three matchings. The algorithm rounds up and keeps the smaller of the new and old valid bounds.

[pairs.cpp](pairs.cpp) sums each lag over all 128 translations. For initial output indices $0,d$ translate both by $i$ and translate the loss array by the same amount. Negacyclic wrap changes a common site sign and may change an entire row sign. The even cost and summation over both relative signs preserve the result. The diagonal exclusion is unchanged. The table of rates is always applied at the actual support sites. The reader rejects a negative total pair cost, so on such an input one must use the earlier fallback.

Costs have denominator $10^{13}$. For upper exponentials floor the argument $x\ge0$ on the $1/32768$ grid and cap it at 24. At $u=x/2^{14}$ on this grid use $e^{-u}\le1-u+u^2/2$, then square 14 times with upward rounding at scale $2^{54}$. The final value is rounded up at scale $10^9$. The maximum absolute signed 64-bit loss accumulator is bounded by $2\cdot3840\cdot2455(301150\cdot2048+96\cdot32^4)<2^{63}$. All fixed-point squarings and index scaling use 128-bit intermediates.

## Keeping the uncancelled triples

Write $T$ for a sum of three signed entries at one site. Conditional on the support and the three auxiliary signs, each site contributes a positive cosine because $|T|\le48$. The total parity phase is at most $3\theta$ in magnitude, so
$$
 \beta^3 \cos(\delta_{\rm total})\ge17730,\qquad
 \cos(\theta T)\ge e^{-l(T)},\qquad
 l(T)=\frac{301200000T^2+31000T^4+9T^6}{10^{12}} .
$$
The [rational check](envelopes.py) multiplies the degree-22 lower cosine polynomial at the upper angle by the degree-18 lower polynomial for $\exp(l)$, verifying a product of at least one. It also checks the phase coefficient. All summands of $-\mathbb E A^3$ are nonnegative.

On triples having a cancelling pair and a distinct singleton, keep the [earlier contribution](../harmonics/argument.md#moving-the-center) $844000\gamma$. We now also keep triples with **no** equal-index opposite-sign pair. For a fixed ordered choice of sides, each output index has measure $w_i$ and each auxiliary sign probability $1/2$. Let $r$ count the indices from the right side. The retained mass is at least
$$
 n_r=224^3-c_r\,208\cdot224,\qquad c_0=c_3=3,\quad c_1=c_2=1 .
$$
Indeed each possible same-side pair has cancellation mass $416/2$ times the singleton mass. A union bound suffices. No triple counted in the earlier contribution is retained here.

To bound the total loss on this measure, first include every triple. At a site let $x,y,z$ be the three entries before auxiliary signs. The averages of $T^2,T^4,T^6$ over the auxiliary signs are
$$
 \sum x^2,\qquad
 \sum x^4+6\sum_{i<j}x_i^2x_j^2,\qquad
 \sum x^6+15\sum_{i\ne j}x_i^4x_j^2+90x^2y^2z^2 ,
$$
where each sum runs over the three slots. [`signSecond`, `signFourth` and `signSixth`](Middle.lean) check these identities. Summing over all ordered indices, including repetitions, factors each monomial into one weighted sum per slot. This factorization concerns the auxiliary index sum only.

Subtract a lower bound for the quadratic part of the discarded triples. With three indices on one side, fix the singleton $i$. The three disjoint choices of a cancelling pair on an index distinct from $i$ have mass $(3/2)(416-w_i^2)\ge618$. With two indices on one side and the singleton on the other the corresponding factor is 208. The site sum collapses to the signed singleton. See [`cancelledEnergy`](Middle.lean). The discarded fourth and sixth powers are nonnegative and can stay in the upper estimate.

At site $j$ output position $i$ reads input $i-j\bmod128$ up to sign. The weight-one input positions are therefore congruent to **$-j$ modulo 4**. Group the loss by $j\bmod4$ after summing all rotations. For this lower exponential estimate we use actual marginal inclusion counts, separate from the avoidance rates. For site $j$ each family contributes $\binom{n-1}{k-1}$ when $j<n$, the entire family if $j$ is forced, and zero otherwise. Summing these probabilities over each residue and rounding up at scale $10^6$ gives $(7838266,7833807,7735531,7592398)$. Only linearity is used to integrate the sum of the site losses.

Let $V_r$ bound this integrated total loss on the retained measure as calculated in [shifted_cosine.py](shifted_cosine.py). For total mass at least $n_r$ and loss integral at most $V_r$, the tangent to $\exp(-x)$ at $V_r/n_r$ gives the lower bound $n_r\exp(-V_r/n_r)$ on the integral of the exponential. [`retained`](Middle.lean) proves this without assuming the mass is exactly $n_r$. Thus
$$
 -\mathbb E A^3\ge844000\gamma+G,\qquad
 G=\left\lfloor17730\sum_{r=0}^3\binom3r n_r\exp(-V_r/n_r)\right\rfloor
$$
is valid, and we can replace $G$ by a smaller integer. The replay uses $(1-x/2^{16})_+^{2^{16}}\le e^{-x}$ at $x=V_r/n_r$ with downward rounding at scale $2^{56}$ on the base and each square.

## The shifted mixed term

For $B=A+s$ with $s\ge0$ use [`centeredFourth`](Middle.lean) and [`shiftSecond`](../harmonics/Harmonic.lean) to get
$$
 \mathbb E B^2\le v+s^2-2s\gamma,\qquad
 \mathbb E B^4\le q+s^4-4s^3\gamma+6s^2v-4s(844000\gamma+G).
$$
The low proxy $X$ and the first middle harmonic still use the same signs. Let $T_3$ be the [existing upper bound](../score/cubic.py) for $\mathbb E X^3A$ based on the [three-index distance](../score/digits.md#the-cubic-cross-term). In $X^3$ the frequency labels sum to zero at every index only for three copies of one index. The conditional constant coefficients are 7,104 and 3,072 on the two parity grids. The remaining absolute bound is at most $T_3/(27W)$, since omitting the middle harmonic removes its mass $27W$ and replaces its norm bound by zero in the distance inequality. The resulting attenuation can only decrease. Hence
$$
 \mathbb E X^3 B\le T_3+s(7104W_3+T_3/(27W)).
$$
[`lowCubic`](Middle.lean) combines these bounds. Round up, take the minimum with Cauchy–Schwarz and retain the [previous bounds on the other mixed terms](../harmonics/argument.md#mixed-moments-with-the-low-pair). Combine with the existing high-digit and common opening inequalities using the same nine candidate shifts $\lfloor f\gamma/8\rfloor$, $0\le f\le8$.

For each chosen pair the [reader](records.py) uses the low distance at $r+171\bmod512$ and physical column $3r+1\bmod512$. It checks that the old joint moments recomputed with the archived distance equal the saved inputs. The new offers enter the [same trial](../collective/support.py) alongside the old ones. The quoted price is the smaller valid bound at the fixed history. The new test makes no selection using a prospective nonce outcome.
