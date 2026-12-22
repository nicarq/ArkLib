# A fourth moment for the high pair

Work on the [raw measure before the point](opening.md#the-measure-before-the-point). Set the high pair h, the comparison variables and the corresponding integrands to zero on earlier stops and the charged exceptional prefixes. On good prefixes set h to zero for an invalid high decomposition but keep the raw signed sums even through L2 failures. All statements comparing h to those sums use this convention.

At physical column j use the 60 packed cells at $171(j-2)\bmod512+512k$ for $0\le k<60$. Let U be their total energy and R the [norm of their summed negacyclic autocorrelations](../../pairenergy/spectrum.md#autocorrelation-of-a-set-of-cells). Let Q be the weighted sum of squared unwrapped integer responses on the two channels together. Use the [actual colex means](../../mixedcost/README.md) and the [rescaling to the high digit](../../fourword/residual/envelope.md). At a fixed prefix before the L2 masks,
$$
 \mathbb E_m Q\le54.408U,\qquad
 \left\|\frac{3(Q-\mathbb E_m Q)}{126976}\right\|_{4,m}
 \le\frac{189}{155}(1.774\cdot0.00014R+11).
$$
The right side includes the fluctuations of the support-dependent trace. The center is the true conditional mean before selection.

Take $U_0=520800$ and put
$$
 Z=\frac3{126976}(Q-54.408 U_0)_+ .
$$
The [scalar high inequality](../../highcost/high.md#the-high-center-and-its-conditional-fourth-moment) gives
$$
 126976h\le3Q+448\cdot83776,\qquad h\le966+Z .
$$
The next estimates give $\|Z\|_4\le713$ over the prefix and its masks at every j. This also holds with j uniform.

## Contributions to U and R

Both U and R are subadditive and each cell satisfies $U\le14336,\ R\le\min(8U,103000)$ by [the projection cap](../../highcost/high.md#a-cap-on-one-packed-cell). Enumerating the [physical types](../carried/physical.md) gives either $(8,8,8,6,28,2)$ or $(8,8,8,7,27,2)$ in the order used below. Nonnegative terms may drop unrelated restrictions before each comparison, so a different cell may use a different observation of the same setup.

| Type | Fourth norm bound used for R | Reason |
|---|---:|---|
| L1 low | 88,972 | The [short signed bound](../carried/middle.md) gives $\mathbb E U\le7168$, so $\mathbb E R^4\le103000^3\cdot8\cdot7168$. |
| L1 middle | $8\cdot8550$ | The eighth moment below gives $\|U\|_4\le224(2122058)^{1/4}\le8550$. |
| L1 high | $8\cdot1078$ | The [high scalar inequality](../../highcost/high.md) and the sign eighth moment $105(31\cdot110\cdot16)^4$ before splitting give $\|U\|_4\le1078$. |
| E1 | $8\cdot8463$ | A fixed coordinate has magnitude at most four. For the [nonconstant case](../carried/physical.md), with $q=2^{32}-99$, use $224[(2^{32}/q)(4074001/2)+11\cdot8^8/q^4]^{1/4}$. The second term pays for a zero slope. |
| T1 through 108 | 9,381 | The live comparison is applied to each half separately. Inactive sources vanish. |
| Remaining cells | 103,000 | Use the cap. |

For a live T1 cell the [local comparison](../../shifts/argument.md) has digit-grid density at most $201/200$ even with the older selection factor $251/250$. Convolving the 32 weights one and 96 weights two in [high.py](high.py) gives $\|(U-5800)_+\|_4\le81$. For R use the [spectral moment bound](../../highcost/high.md), with $\sigma=352/7$ and $m_n=n!\sum_{j=0}^n\binom nj(28/\sigma)^j/j!$. Its upper fourth moment is
$$
 (201/200)(16\sigma)^4(m_4+126\cdot2m_2+63\cdot24+63\cdot62\cdot4).
$$
Taking the larger sum for the two count patterns gives $\|R\|_4\le2261183$. For U, charge 25 full caps and 28 occurrences of 5,800. When there are only 27 T1 cells there are only 25 cells outside T1 and the eight high cells. Thus $U_0$ covers the baseline in either count pattern. Sum the eight high norms and at most 28 upper excess norms. By the triangle inequality,
$$
 \|Z\|_4\le
 \frac{189}{155}(11+1.774\cdot0.00014\cdot2261183)
 +\frac{3\cdot54.408}{126976}(8\cdot1078+28\cdot81)<713 .
$$

## The L1 middle digit

At fixed S1 and fixed supports write $z=\sum\varepsilon_i a_i$ with at most 3410 independent fair signs and integer $0\le a_i\le4$. Put $V=\sum a_i^2$ and $y(z)=d((z-d(z))/16)$ for the balanced low function d. When $V\le2440$, use $|y|\le|z|/16+1/2$ and $\mathbb E z^8\le105V^4$. This gives $\mathbb E y^8\le(1.79\cdot50/16+1/2)^8<1901416$.

On the remaining range through 54,560 use the [short cosine argument](../carried/middle.md) with $f(z)=y(z)^8$. Write $c(j)=\cos(\pi j/128)$, $b_k=256^{-1}\sum_{i<256} f(i)c(ki)$, $P_k=\prod_i c(ka_i)$. The law of z is symmetric, the Nyquist coefficient vanishes by summation and $\mathbb E f(z)=b_0+2\sum_{k=1}^{127}b_kP_k$. For each certified negative $b_k$ at $k<16$ use $P_k\ge c(4k)^{V/16}$. This follows by integrating the increasing ratio $\tan(t)/t$ on $(0,\pi/2)$ to see that $\log(\cos t)/t^2$ decreases. At every other mode use the weighted arithmetic-geometric mean
$$
 |P_k|\le\sum_{a=1}^4 \frac{n_a a^2}{V}|c(ka)|^{V/a^2},
$$
where $n_a$ counts the occurrences of magnitude a. Use the same weights across all modes before maximizing over a. [digit_grid.py](digit_grid.py) bins V in steps of 40 and uses the directed [cosine intervals](../coupled/middle/angles.py). For negative contributions round the base down and the exponent up at the bin's upper end. For absolute contributions round the base up and exponent down at the lower end. The [replay](thresholds.log) gives 2,122,058 as a uniform upper bound. There is no assumption that one bin or one amplitude is typical.
