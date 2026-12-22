# A correction for sampling 31 distinct positions

Use the [two-tail sum](../rotations/support.md) for the original twelve rows and 128 rotations. Fix a knot E, a tilt, an angle and one rotation. For a physical entry of magnitude j let $x_j=(r_j-1)_+$, where $r_j$ is the same rounded factor used there. Thus $x_0=0$ and $0\le x_j\le\min(G,g j^2)$. A row of actual magnitudes $a_i$ has $u_i=x_{a_i}$. Write $n=126$, $h=31$, $v_i=1+u_i$ on positions 0 through 125 and
$$
 M_k(v)=\binom nk^{-1}\sum_{|T|=k}\prod_{i\in T}v_i,\qquad
 t=\frac1n\sum_i u_i,\qquad V=\frac1n\sum_i u_i^2-t^2.
$$
We retain an explicit multiple of the population variance V in the exponent. This matters when a moderate total energy is distributed across entries of very different sizes.

## The colex extension

First bound the expected product of the $r_{a_i}$ on the actual support by
$$
 M_h(v)\exp\left(\frac{3h}{5n}u_{126}\right).                         \tag{1}
$$
To see this, expand the product with each factor replaced by $1+u_i$. Index 127 never appears. For terms that do not contain 126, apply the [same initial-set inclusion counts](../rotations/support.md#the-colex-endpoint) to each monomial. The sum is at most $M_h(v)$, since the inclusion probability of a fixed k-subset under an ordinary h-subset is $\binom hk/\binom nk$.

For terms containing 126, let $d_k$ be the same increasing sequence in that calculation. Write $m_k=M_k(u)$. The sum of these terms is at most
$$
 \frac{h}{n}u_{126}\sum_{k=0}^{h-1}d_k\binom{h-1}{k}m_k .
$$
Here $m_0=1$ and $m_{k+1}\le t m_k$ by the elementary symmetric inequality proved below. When $t>0$, the ratio $m_k/t^k$ decreases. Under the binomial law on $h-1$ trials with success probability $t/(1+t)$ the covariance of this ratio with $d_k$ is nonpositive. Indeed for two independent copies the product of the two differences has nonpositive sign, and its expectation is twice the covariance. The same conclusion at $t=0$ follows by retaining only $k=0$. We have $t\le a=14336g/n\le.3$ and the binomial mean of $d_k$ is at most $3/5$ by [the earlier check](../rotations/colex.py). Also $\sum\binom{h-1}{k}m_k=M_{h-1}(v)\le M_h(v)$ because $v_i\ge1$. This proves (1) using $1+y\le\exp y$.

## Successive symmetric means

Write $e_r$ for the unnormalized sum of products on r positions. For $1\le r<h$ draw an r-subset with weight proportional to its product, and let $\pi_i$ be the inclusion probabilities. Put $e_k^{ij}$ for the sum on deleting i and j. Then
$$
 \sum_i\pi_i=r,\qquad
 (n-r)\frac{M_{r+1}}{M_r}=\sum_i v_i(1-\pi_i),
 \qquad
 \pi_i-\pi_j=(v_i-v_j)e_{r-1}^{ij}/e_r\quad(i\ne j).
$$
The first two identities count selected positions and ways to add a position. In the difference, subsets containing both cancel. By summing pairwise differences,
$$
 \sum_i v_i\pi_i-\frac rn\sum_i v_i
 =\frac1n\sum_{i<j}(v_i-v_j)^2\,e_{r-1}^{ij}/e_r .
$$
These identities after clearing denominators give $M_{r+1}\le M_1 M_r$ for **any** nonnegative entries, including when the sum at level r is zero. When every entry is at least one they also give $M_{r+1}\ge M_r$. [FinitePopulation.upper and lower](../pool/modules/FinitePopulation.lean) prove the two unnormalized statements on any finite set.

Now use $1\le v_i\le1+G$, the mean at most $1+a$ and $n=126$. Define
$$
 H_r=1+a+\frac{2rG}{125}+\frac{r(r-1)G^2}{126\cdot125}.
$$
For every distinct pair we have
$$
 \frac{e_{r-1}^{ij}}{e_r}\ge \frac{r(n-r)}{n(n-1)H_r}.                 \tag{2}
$$
In fact $e_r=e_r^{ij}+(v_i+v_j)e_{r-1}^{ij}+v_iv_j e_{r-2}^{ij}$ with the last term zero at $r=1$. On dividing by $e_{r-1}^{ij}$ use the preceding two inequalities on the remaining positions to get at most
$$
 \frac{n-r-1}{r}\left(1+\frac{na}{n-2}\right)
      +2(1+G)+(1+G)^2\frac{r-1}{n-r}.
$$
Multiply this by $r(n-r)/(n(n-1))$. The constant term becomes one, the coefficient of a is at most one, and the coefficient of G is $2r/n\le 2r/125$. This proves (2).

Since $\sum_{i<j}(v_i-v_j)^2=n^2V$, we have
$$
 \frac{M_{r+1}}{M_r}\le 1+t-\frac{r V}{125 H_r}.
$$
[FinitePopulation.penalty](../pool/modules/FinitePopulation.lean) proves the cleared inequality with $k=r-1$ directly from the entry, mean and cardinality bounds. Apply $1-y\le\exp(-y)$ after taking out $1+t$ and use $t\le a$. In the sum of $r/H_r$ apply convexity of the reciprocal with weights $r/465$. The weighted means of $2r$ and $r(r-1)$ are at most 41 and 445. This gives
$$
 M_h(v)\le (1+t)^h\exp(-cV),\qquad
 c=\frac{465}{125(1+a)(1+a+41G/125+445G^2/(126\cdot125))}.
$$
All weights, bounds and the endpoint check are included in [finite.py](finite.py).

## Averaging the omitted positions

Put $m=gE/(12n)$, and define
$$
 \begin{aligned}
 F(t)&=h\log(1+t)+ct^2,&
 L&=h/(1+m)+2cm,\\
 S_j&=(Lx_j-cx_j^2)/n,&
 T_j&=S_j-\frac{3h}{5n}x_j .
 \end{aligned}
$$
On $[0,a]$ the function F is concave by $h\ge2c(1+a)^2$. Use its tangent at $m\in[0,a]$ for each row. On that row (1) is at most
$$
 \exp\left(F(m)-Lm+\sum_{i=0}^{127}S_{a_i}-S_{a_{127}}-T_{a_{126}}\right).
$$
The sum includes every entry, so is unchanged by rotation. The last two subtractions account for the position never selected and the position with smaller inclusion weight.

Let D be the sum of these subtractions across the twelve rows. The entries $S_j,T_j$ are nonnegative by enumeration. Thus $0\le D\le d=12(\max S_j+\max T_j)$. For $\beta=(1+d/2)/(1+d+d^2/2)$ the chord of $\exp(-D)$ gives
$$
 \exp(-D)\le1-\beta D ,
$$
using $\exp(d)\ge1+d+d^2/2$, with equality at $D=d=0$. Every entry visits each endpoint once on the 128 rotations. Consequently their average product is at most
$$
 (1+m)^{372}\exp\left(12(cm^2-Lm)+
 E\max_{1\le j\le16}\frac{S_j-\beta(S_j+T_j)/128}{j^2}\right).
$$
Here we used $1-\beta\mathbb E D\le\exp(-\beta\mathbb E D)$, $S_0=T_0=0$, and the checked nonnegativity of all the net scores to use the upward energy bound E. The averaging concerns upper bounds for a common mask law, without any independence between rotations.

## Implementation

For the first seven angle indices take the smaller of this expression and the two previous bounds. For all other indices retain the earlier bounds. Use the [previous two-tail factor and rounding](../rotations/grid.md#computation-at-each-knot). All calculations of c, m, L, S, T and $\beta$ are rational. For the final exponential at argument x use $(1-x/2^{32})^{-2^{32}}$, verified to have positive base and rounded upwards on the $2^{-74}$ mesh. The bound follows from $1-y\le e^{-y}$ for both signs of y. Every tilt belongs to the original simultaneous test. At a structural zero take the same earlier shifted level. We use the old bound below 34,000 and above 122,500, and the better valid bound at every intermediate knot. The resulting [table digest](finite.log) is checked again when [pricing the columns](prices.md).
