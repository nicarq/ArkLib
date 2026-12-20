# Prefix averages for the high cells

Use the [two sets of masks](masks.md#two-sets-of-masks). For a fixed column and any event of mass p at the selected prefix we need upper bounds on the means of $1_G a,1_G b,1_G(h-296)$, and on the second, fourth and sixth powers of $1_G a$. These events may use all prefix data, including the image prices and the actual placement of reused setup entries. Use $\tau=201/200$ for the early selection and digit density on the relevant projection. There is no product of costs from different marginal comparisons.

## The old set

Use [the old-cell bounds](../earlierenergy/earlier.md) with their [sharper dense estimate](../earlierenergy/earlier.md#sharper-dense-e1-spectral-option). At $v=171(j-2)\bmod512$ the layout uses positions $v+512k$ with $k=0,\ldots,31,58,59$. At mass p let $\bar a$ and $296+\xi\bar U_o$ be the two outputs on the actual layout in [old_cells.py](../earlierenergy/old_cells.py), with the dense option from [dense_e1.py](../earlierenergy/dense_e1.py). They bound the conditional averages of $1_G a$ and $296+\xi 1_G U_o$.

## The new set

The 26 new high cells have $32\le k\le57$. They lie in distinct T1 rows through row 108, since increasing k by one increases the row by four. Each reads 128 native words. On the [rank branch](../middlecost/openings.md#exact-input), drop unrelated restrictions on nonnegative functions, then replace these words with complete balanced digit strings. This costs at most $\tau$ including the early first-pass factor. The new estimates use only this marginal. They never require a joint uniform grid on all three planes.

On the independent digit grid, $U_n$ is a sum of squared digits with 32 weights one and 96 weights two per cell. Its mean and variance are
$$
          \mu=26\cdot4816,\qquad V=26\cdot416\cdot378.25=4091152 .
$$
Each centered summand has absolute value at most 128. For $0<t<3/128$ the log moment generating function of the centered sum is at most $Vt^2/(2(1-128t/3))$. Indeed use the exponential series with $k!\ge 2\cdot 3^{k-2}$ at $k\ge2$, then $\log(1+x)\le x$ and independence. Apply Jensen on an event of mass p with $\ell\ge\log(\tau/p)$. Choosing $t=\sqrt{2\ell/V}/(1+(128/3)\sqrt{2\ell/V})$ gives the upper mean
$$
                  \bar U_n=\mu+\sqrt{2V\ell}+128\ell/3 .
$$
The program takes $\ell=j/16$, where j is the first positive integer with $(1+1/16+1/512+1/24576)^j\ge\tau/p$.

### Maximum over the conjugate pairs

Let $B_z=\sum_{\rm new}|x(z)|^2$, where z runs through one representative of each of the 64 conjugate pairs. For each z take the squared length of the 52-vector of real and imaginary coordinates. We bound its s-th moment separately, so the maximizing frequency may depend on the inputs.

A centered logical digit is a sum of independent signs with coefficients $1/2,1,2,4$ and variance $85/4$. Any even moment of an affine real form in these signs is bounded by the same moment after replacing the signs by independent standard normals. Expand at each sign, retaining only the even powers, whose moments can only increase. This also works for an even power of a Euclidean norm. Project onto an independent standard Gaussian vector and take the scalar even moment, which is the norm power times the same positive constant in both cases.

For this Gaussian comparison the physical packing rows are orthogonal with squared lengths one or two. At a fixed z, positions $j,j+64$ in a physical cell contribute orthogonal unit vectors to the complex evaluation since $z^{64}=\pm\mathrm i$. They have equal packing variance. There are sixteen pairs of length-squared one and 48 pairs of length-squared two. The resulting real coordinates are independent with variance $112\cdot85/4=2380$. The mean vector is unchanged. Its squared length at frequency z, divided by 4760, is denoted by $\lambda_z$. By Parseval and the packing weights of the mean $-1/2$,
$$
                 \sum_z\lambda_z=26\cdot64\cdot56/4760=\lambda .
$$

The comparison law of $B_z/4760$ has moment series $(1-t)^{-26}\exp(\lambda_z t/(1-t))$ by completing the square. All coefficients are nonnegative in $\lambda_z$. For the maximum $Z_n$ use $Z_n^s\le\sum_z B_z^s$ and $\sum_z\lambda_z^k\le\lambda^k$ for $k\ge1$. The resulting upper mean on an event of mass p is
$$
  \bar Z_n=\min_{s=4,6,\ldots,80}
   4760\left[\frac{\tau\,s!}{p}\left(
         64\binom{25+s}{s}
          +\sum_{k=1}^s \binom{25+s}{s-k}\frac{\lambda^k}{k!}
     \right)\right]^{1/s}.
$$
Cauchy on that same event now gives
$$
             b_p=\kappa\sqrt{(2\bar U_o+\bar U_n)\bar Z_n},
        \qquad h_p=296+\xi(\bar U_o+\bar U_n).
$$
The square root in the first expression applies to the product of the two means. No assumption on a conditional law of the new cells given the old cells is used.

## Subsets of reached prefixes

In event bounds we only need $0<p\le1/8$. For a larger p use the upper mean at $1/8$, since the average on the largest p fraction of any nonnegative variable decreases with p. Split atoms uniformly when a fraction of an atom is needed.

An event may overlap G in mass $s\le p$. For power-moment estimates one may extend the nonnegative variable by zero and use the full denominator p. Constant terms can also be extended by their upper bounds. For the exponential estimates of $\bar U_n$ and the [old middle terms](../earlierenergy/earlier.md#exponential-moments-for-the-middle-cell), first apply the estimates on that overlap using s. Each upper bound $s\log^r(C/s)$ is increasing in s up to p when $C\ge1$ and $r=1/2,1,2$, by $\log 8>2$. The middle projection uses the square of the log bound on the mean peak, prior to the Cauchy step. Thus p is valid in place of s for these **unnormalized** bounds. Minimize over exponents and apply the caps after this argument. At zero overlap all the restricted terms vanish.

## Powers of the old spectral bound

Use the descending [grid](../highcost/high.py) from 1 through $2^{-60}$ consisting of $j/(16\cdot2^k)$ for $j=16,\ldots,9$ and $0\le k<60$, then the final endpoint. Let $a^\downarrow$ denote the decreasing arrangement of $1_G a$ on the unit interval. For consecutive grid points $p>q$ with $p\le1/8$, the upper bound at q on the mean of the largest q mass gives $a^\downarrow(t)\le\bar a(q)$ at almost every $q<t\le p$. On the first $2^{-60}$ mass use the deterministic cap $34\cdot103000\kappa$. Denote the resulting step bound by A. For $j=1,2,3$ and any grid mass $p\le1/8$ take
$$
                    d_j(p)=\left(p^{-1}\int_0^p A(t)^{2j}\,dt\right)^{1/2}.
$$
The decreasing arrangement maximizes the integral over sets of that mass. This proves the powers required for [the combined norm](masks.md#the-combined-norm-at-a-reached-event).
