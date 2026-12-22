# The first knots from one physical site

Use the raw masks at a fixed S2 and the notation of [the four-position argument](method.md). The calculation below bounds the same channel hinge. It does not require another active input in the column. All loops referred to here are in [scalar.py](certificate/scalar.py) and [scalar.cpp](certificate/scalar.cpp). The code uses the exact colex rows, the directed cosine table at scale $R=10^{14}$ and rational exponential bounds of the earlier argument.

## Fourier signs and rotation

Jensen gives
$$
 b(t)\le \mathbb E_{i,m} g_t(z_i),\qquad g_t(x)=(2f(x)-t)_+,
$$
where the probability of position i is $w_i/224$. Since all actual mask signs may be negated, use the even part on the 256-cycle. Its cosine coefficients are $b_0=\sum_x g_t(x)/256$ and $b_k=\sum_x g_t(x)c(kx)/128$ for $1\le k<128$. The endpoint at 128 vanishes by direct summation. Write $-B$ for a negative upper bound on $b_1$. At harmonics 2 through 4 any negative coefficient can be dropped because all factors in the support product are nonnegative. For each other harmonic start with the absolute coefficient.

At each harmonic k choose a sign $\sigma_{bk}$ in each block by the sign of $\sum_{j<128}c(kx_b(j))$, taking plus on ties. This is a choice on the full block, common to all translations. Let $\phi_{bki}$ be the raw characteristic of block b at translation i and $\widetilde\phi_{bki}=\sigma_{bk}\phi_{bki}$. The latter is the expected product using the oriented cosines as factors because every support has odd size 31. Its first 126 entries have oriented sum at least $-2$.

The reverse term of the colex proof is now bounded across 30 blocks by $30e^{-.383\cdot124/2}\le2\cdot10^{-9}$. For arbitrary translations the oriented product is at least $-.019633$. Indeed on a vertex of auxiliary signs with at most 63 negatives among the first 126 entries, the lower bound $-.019633+2\cdot10^{-9}$ holds on each block by the table. A product of numbers of absolute value at most one is bounded below by the same nonpositive number, by taking one negative factor if the product is negative. If a block is outside those vertices, use its reverse bound times the unit bounds on the rest.

There is a stronger averaged statement
$$
 \mathbb E_i\left(-\prod_b\widetilde\phi_{bki}\right)_+\le .001052.
$$
To prove it, draw each auxiliary sign on its physical site once, independently, and translate the resulting deterministic signs together. Cosines are even so negacyclic wrap does not affect this construction. This gives the correct multilinear identity for each i separately and the positive part is convex. On translations with any reverse block, use the preceding sum of reverse bounds. Alternatively set each individual reverse block to zero at its reverse translations and add back the absolute cost of the discarded product.

For a fixed sign word in one block let h be its total count of negative signs. A non-reverse translation requires $h\le65$. Let $A_h,B_h$ bound the negative part of the colex sum divided by $2^{98}$ when there are $h$ or $h-1$ negatives in the first 127, split by whether site 126 is positive or negative. There are h translations with this site negative. Thus the weighted mean of the negative part is at most $A_h+h B_h/112\le .00105199$. This vanishes for $h\le3$. At $h\ge4$ each retained factor has absolute value at most $1/2$, checked on all the rows. Discard the nonnegative factors of size at most one to bound the negative part from above. The weighted mean bound on the remaining product is the same by PooledCost.RareSignLoss.product in [RareSignLoss.lean](../pool/modules/RareSignLoss.lean), using the half bounds and nonnegative weights. Adding the reverse cost proves the assertion. This argument uses no invariance of the colex law.

## Rates and a conflict of signs

In units of $W=491$ take the shift weights
$$
 Wv_s=(491\text{ repeated }121\text{ times},465,465,380,380,380,200,0).
$$
Define $T_i=\sum_{b,s}v_s x_b(i-s)^2$ and
$$
 L_{ki}=\tfrac{491}{2000}\sum_{b,s}v_s(1-\sigma_{bk}c(kx_b(i-s))).
$$
The profile $(509,535,535,620,800)/1000$ has $\alpha=.000606$ as checked by the vertex table. By the product upper bound in [SignedBlockProduct.lean](../pool/modules/SignedBlockProduct.lean) and $1-u\le e^{-u}$,
$$
 |\prod_b\phi_{bki}|\le\alpha+(1-\alpha)e^{-L_{ki}}+2\cdot10^{-9}.
$$
Use this estimate on the five fixed harmonics 18, 36, 54, 92 and 110, and as needed below. For the other harmonics use the two-orientation signed estimate in the locked file pooledcost/coupled/middle/README.md. The code checks the factors $.617^h.763^b$ on both orientations of the exact colex vertices. The shift weights $v_s$ do not exceed the weights in that estimate. Thus the upper bound is $e^{-L'_{ki}}+10^{-9}$, where $L'$ replaces $491/2000$ by .185 and takes the better sign in each block. This covers the earlier multiplicative cost $1+10^{-12}$.

The coefficient of harmonic 18 is negative at every knot used. Consider two cases separately at each i.

1. If $L_{18,i}\ge2$ or $\prod_b\sigma_{b,18}=1$, the contribution at 18 is bounded by $|b_{18}|(\alpha+(1-\alpha)e^{-2}+2\cdot10^{-9})$. This also covers the fixed-site negative error .019633. Leave all other costs in place.
2. Otherwise $\prod_b\sigma_{b,18}=-1$ and $L_{18,i}<2$. Keep the harmonic 18 cost, and remove from this case any $k$ in $\{55,37,73,19,91,109\}$ with $\operatorname{sign} b_k\ne \operatorname{sign} c(7k)$. The removed costs are paid separately below.

For a removed mode, if the product of its orientations differs from the coefficient sign, its positive contribution on any subset of translations averages to at most $.001052|b_k|$ over all translations. Otherwise there is an incompatible block. If $c(7k)>0$ it has $\sigma_{bk}=-1$. If $c(7k)<0$ it has $\sigma_{bk}=-\sigma_{b,18}$. Writing $s=\sigma_{b,18}$, let $q(s)$ be $-1$ or $-s$, respectively. For every nonnegative integer u,
$$
 L_{ki}\ge \frac{\sum_s Wv_s}{2000}
    \min_{\substack{0\le x\le16\\s=\pm1}}
      (1-q(s)c(kx)+u(1-sc(18x)))-2u.
$$
This follows by adding $uL_{18,i}$, retaining just the incompatible block and using the smallness of $L_{18,i}$. The largest lower bound from $0\le u\le64$ is inserted into the exponential upper. The two possible products of orientations form a dichotomy for the entire channel. Pay the larger of this last bound and .001052 times the absolute coefficient outside the maximum of the two cases. In particular one cannot use the averaged negative error as a pointwise error.

## Common mixtures of physical packets

At each i split each block into the 32 singletons and 48 disjoint pairs of the packing. Each singleton has magnitude at most 8. Each pair has two magnitudes $a,b$ of the same parity with $a+b\le16$. They differ in position by a nonzero multiple of 32. At most one of the pair sees a shift 121 through 127. Retain both orders of these magnitudes. For the ordinary packet list use the physical weights $(1,v)$ with $Wv$ one of $491,465,380,200$. Include all singletons of magnitude at most 8 with any nonzero weight, whose rate is independent of that weight. The only additional packets needed are singletons of magnitudes 9 through 16 when the other member is at shift 127. Call them exceptional. Their total weighted energy is at most $30\cdot256=7680$.

For each packet with positive weighted square energy e, take the rate
$$
 r_{k}=\frac{\lambda_k}{e}
  \min_{\sigma=\pm1}\sum_{\text{packet sites }j}v_j(1-\sigma c(kx_j)).
$$
Here $\lambda_k$ is .2455 or .185 from the appropriate bound above. Taking the minimum separately only lowers the loss. The rates are rounded down in $10^{-10}$ units. The weighted losses are now averages of packet rates times total energy, using the same weights for every k. By convexity of a sum of positive multiples of exponentials it suffices to use one ordinary and one exceptional packet, selecting the two types in proportion to their weighted energies within their classes. If the exceptional energy is zero, just the ordinary list is needed.

For $T_i\ge10000$ and lower endpoint $l$ of its bin one may use $l$ in the positive exponential costs, holding the exceptional energy fixed. The ordinary contribution is decreasing with its energy. Maximizing over the exceptional energy by convexity gives the two endpoint prices $0,7680$ for that energy. The program checks all such choices and both harmonic cases, tabulating the sum before the negative first mode and the separate fees. The positive exponents are rounded down to a multiple of $10^{-4}$ and clipped at 30. Their exponentials are rounded up recursively at scale $R$. The checked coefficient sum after normalization is below 1000, so the largest sum of products prior to division is below $1000R^2 10^6$, within signed 128-bit range.

## The negative first harmonic

Write $p_s$ for the exact inclusion probability. For an amplitude a choose $\ell_a\ge-\log c(a)$ by checking $e^{-\ell_a}\le c(a)$ with directed bounds. The floating logarithm only starts the integer search. Improve the direct Jensen lower bound by first exposing the number sampled in each pair within a complete colex layer. For a pair with both sites free and exactly one selected, the two choices are fair and independent between such pairs. The logarithmic improvement over the geometric mean is at least
$$
 \log\frac{c(a)+c(b)}{2\sqrt{c(a)c(b)}}\ge
 \frac12\left(\frac{c(a)-c(b)}{c(a)+c(b)}\right)^2=\eta_{ab}.
$$
This is $-\log(1-x)/2\ge x/2$. Keep the improvement only on the first three layers $(126,31),(122,30),(121,29)$. If at most one site s is exceptional in the shift weights and the other is below 121, the contributing probability is at least
$$
 P_s=2^{-98}\sum_{n>\max(120,s)}2\binom{n-2}{k-1},
$$
using those three layers. Unexposed sites retain their usual Jensen cost. Consequently the full first mode is at least the exponential of minus the sum of the $p_s\ell_a$, plus the sum of the $P_s\eta_{ab}$ inside that exponent. All cosines in this lower estimate are positive.

Put $a_0=749/10^7$. For regular shifts the program checks
$$
 (\max p)(\ell_a+\ell_b)-P_0\eta_{ab}\le a_0(a^2+b^2)
$$
for every admissible pair, and $(\max p)\ell_a\le a_0a^2$ for the singletons. With one exceptional site s carrying amplitude a, use the extra cost
$$
 d_s(a,b)=(p_s\ell_a+(\max p)\ell_b-P_s\eta_{ab}-a_0(v_s a^2+b^2))_+.
$$
A singleton uses its own one-site expression without the pair credit. The code uses a lower bound for the credit. Let $q_i$ be the sum of these excesses divided by $a_0$. Summing the maxima on each of the seven shifts separately gives $q_i\le D\le3770$. Also
$$
 \mathbb E_i q_i\le \gamma_1\mathbb E_i T_i,\qquad
 \gamma_1\le .004180569410 .
$$
Indeed for each fixed pair the two original positions agree modulo four. At any exceptional shift, each may be the affected site at the same physical weight. Sum both possible excesses in the numerator, use the entire weighted pair energy across all 128 translates in the denominator, divide by $a_0$, and test the four possible start residues. The same check covers the singletons.

Thus the negative contribution is at most $-B e^{-a_0(T_i+q_i)}$. Subtracting $c_0(q_i-\gamma_1T_i)$ increases its average, where $c_0=10^{-5}$. On a bin of upper endpoint h a valid pointwise bound for this modified quantity is
$$
 -B e^{-a_0 h}+c_0\gamma_1 h+D(Ba_0 e^{-a_0h}-c_0)_+.
$$
Use $1-e^{-u}\le u$ at $u=a_0 q_i$.

When $T_i<10000$ instead use the signed carry estimate of pooledcost/carried/middle.md. The variance is at most $.246(T_i+3565)$ since $7680\sum_s(p_s/.246-v_s)_+\le3565$. Twice the signed carry estimate on each site gives $2(.246(10000+3565)+2427/8)/256$. Add $c_0\gamma_1 10000$ for the same correction. For larger $T_i$ use bins of width 125 up to 120000, followed by a final bin ending at 430080.

Since $U-18254\le T_i\le U$, in each U-bin it suffices to take the worst intersecting T-bin. The scalar output is in units of $1/(224\cdot10^6)$. The exact uniform upper numerator at zero is 9833414917, hence
$$
 \mathbb E_m M(p)\le 9833414917/(2\cdot10^6)=4916.7074585 .
$$
No exceptional setup mass is required at this step. The same sign-reversal and averaging argument gives the other four knots in [the log](certificate/scalar.log).
