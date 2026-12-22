# A different cutoff for each group

Use the [five classes and reference scores](../bridge/README.md#what-to-measure) with the [designated row adjustment](../rotations/README.md#removing-the-198-covered-images). Let $z_g$ be the sum of the actual adjusted centered scores in group g. Use one group for each of the 23 whole comparisons, one for each of eight additional split images and one per remaining covered image. The remaining covered images are the 36 windows and 32 single response comparisons, including the [ten additions](geometry.md#combining-the-eight-blocks). Thus 99 groups cover $132+8+36+32=208$ images. Local choices inside windows use the [existing observations](../../halfrows/pairs.md#choosing-the-rows). All choices in response blocks use the root alone.

Set $m=2568200/94351$. Choose the nonnegative thresholds $t_g$ below with parameter $p=241/10^6$. We prove
$$
 K=m\sum_g(z_g-t_g)_+,\qquad
 \int\min(1,K)\le.000208194.
$$
The integral is on the original reached L2 subprobability. The parameter p selects a threshold separately for each type and placement. It has no role as a claimed tail probability. For any subset J, even chosen after the next proposal, let $c$ be any number at least $1/m+\sum_{g\in J}\min(z_g,t_g)$. Then
$$
 1+m\left(\sum_{g\in J}z_g-c\right)\le K .
$$
This is [CappedGroups.subset](../pool/modules/CappedGroups.lean). One can replace the minimum by $t_g$ throughout to avoid measuring the group scores.

## Whole groups and split images

Use the [independent reference planes](../bridge/comparison.md#the-tests) for a single local comparison. Write the grid variable as $Z=X-u$. Here X sums $b_i(E)/(512m_i)$ on the group's planes and u sums $\nu_i/(512m_i)$ on those planes. For a split image apply the convex quartic upper bound `HALF` at twice each half energy. By convexity and monotonicity of the positive part, the actual positive excess is at most the average of the two excesses computed on the halves. Price each half separately with X using that quartic at doubled energy and u unchanged. The two grid laws coincide. This argument uses no independence of the halves on the real draw.

Use the exact grid mean and the identity from [CappedGroups.identity](../pool/modules/CappedGroups.lean),
$$
 \mathbb E(Z-t)_+ = \mathbb EZ-t + \mathbb E(u+t-X)_+.
$$
Round each nonnegative summand of X to its adjacent multiples of $1/D$, $D=100000$, with probabilities preserving its mean and fresh independent rounding for each summand. This is only an auxiliary distribution. Conditional convexity increases the last expectation by [CappedGroups.interpolation](../pool/modules/CappedGroups.lean). For integer $j=D(u+t)$ only indices below j enter that expectation.

[gridtail.py](gridtail.py) bounds every bucket probability upward in units of $2^{-64}$, on each plane and after every convolution. Keep indices 0 through 5999. Higher indices cannot later contribute to a retained bucket because the rounded summands are nonnegative. To convolve integer vectors, evaluate both at $2^{136}$ and multiply. The product of their coefficient sums is checked below $2^{136}$, so the base digits are exactly the convolution. Divide each coefficient by $2^{64}$ rounding up.

With resulting integers $w_i$, use the first j with $\sum_{i\le j} w_i\ge(1-p)2^{64}$. The script checks that such a j exists inside the retained range, that $t=j/D-u$ is nonnegative and that the following bound is nonnegative,
$$
 M=\mathbb EZ-t+\frac{\sum_{i<j}(j-i)w_i}{D 2^{64}} .
$$
All earlier cumulative sums are added once. The first moment is taken from [the exact grid](../bridge/groups.py) before any rounding. This avoids a separate estimate of any omitted upper tail.

## Individual image tests

For each such image the [quadratic and squared correction](../bridge/comparison.md#the-tests) give $z_g\le v+e$, $e\ge0$. Use the grid moments through degree six of v. For a cubic $H(y)=a+by+cy^2+dy^3$ and a chosen x set
$$
 t=x-H(x)/(2H'(x)),\qquad P(y)=\frac{H(y)^2}{2H(x)H'(x)} .
$$
[onetest.py](onetest.py) requires $H(x),H'(x),t>0$, $d\ge0$, and $c+d(t+2x)\ge0$. For $y\ge t$, the difference of H from its tangent at x is $(y-x)^2(c+d(y+2x))\ge0$. Using $(H(y)-H(x))^2\ge0$ gives $P(y)\ge y-t$. Below t use nonnegativity. Therefore $(z_g-t)_+\le P(v)+e$ by [CappedGroups.hinge](../pool/modules/CappedGroups.lean).

To generate a candidate, invert the moment matrix $(\mathbb E v^{i+j})_{0\le i,j\le3}$ over the rationals. Apply the inverse to $(1,x,x^2,x^3)$ to obtain the coefficient vector. Bisect on the billionths grid in $[0,.01]$ using the comparison $pH(x)<1$. This proposes x only. The pointwise inequalities and all prices are checked directly. Neither optimality nor monotonicity of this search is required.

For $M=\mathbb E_{\rm grid}(P(v)+e)$ use the signed polynomial coefficients. The test has total degree at most twelve in plane energies. Use the [absolute spectral bounds](../bridge/comparison.md#comparison-on-the-original-output-law) with the absolute value of every coefficient. Specifically, put $u=1/(512m_i)$ and take $(g,L_j,E,L_e,N_e)$ from [norms](../bridge/allowance.py) for the unscaled quadratic and correction. For $P(y)=\sum p_jy^j$ use
$$
 M=\sum p_j\mathbb E v^j+uE,\quad
 N=\sum |p_j|(ug)^j+uN_e,\quad
 L=\sum |p_j|u^j L_j+u L_e .
$$
These bounds include both the constant term and the correction. A structural zero contributes nothing to the original positive excess since its adjusted score is nonpositive. On such a zero there is no need to charge the value of the square at zero.

## Reached costs and omissions

Use $d=1.000421$, $\rho_n=q/(q-99n)$ and the [existing transport and window estimates](../bridge/comparison.md#comparison-on-the-original-output-law). Before multiplying by m, each whole or split comparison costs $d\rho_{1280}M$. An individual response image costs
$$
 d\left(\rho_{128}M+2^{-97}N+2\cdot(913/10^7)L\right).
$$
The [bias comparison](geometry.md) is for each fixed character and row. The choices are fixed before sampling and require no additional factor. Use $d\rho_{128}M$ for each window and the shared window allowance below. For a fixed slot take maxima over placements separately for each of $M,N,L$, retaining the original placement event in the constant-frequency comparison. Absolute errors allow ten possible rows.

For the 36 window slots use the original normalized weights $\omega_j$ and primes for separate maxima over placements. Define
$$
 h=\max\left\{\frac{10d\sum N'_j}{30537415881180805870269},
 \max_j\frac{N'_j}{2^{75}\omega_j},
 \max_j\frac{2L'_j}{48\omega_j}\right\}.
$$
After multiplication by m the added allowance is
$$
 (140/10^9)(1+\max(1,mh))+2^{-76}.
$$
The first 140 billionths and $2^{-76}$ pay excluded mass on the clipped integral. The rest pays absolute errors on retained histories. As in the earlier comparison, drop unrelated restrictions only on nonnegative tests.

## Combining placements

[basket.py](basket.py) lists the classes of every physical image. In blocks 12, 13 and 16–22 use all ten as one group. In 23–28 try every choice of four whole images and its six complementary positions. For the threshold sum use disjoint classes. For the mean take the maximum whole payment and the six individual slot maxima separately.

In each of blocks 0–5, 10 and 11 enumerate every choice of the whole group, the split image among the rest and enough distinct singles to reach six or eight. The assignments are fixed by the request, so one may maximize their summed payments over disjoint placements. Take the maximum over all eight choices of the upgraded member of each pair. Use a separate maximum for the threshold sum. For a subset of the response groups record its size in images, allowing the whole group only as a unit. For each possible number of included singles take the largest thresholds. Combine lists by maximizing over splits of the total size, with and without the whole and split groups. This gives the [59 cutoff bounds](basket.log) including $1/m$, each retaining all 150 nonresponse images. For the original 198 one can also require exactly six images per response block, giving a smaller cutoff than the maximum at that size.

The selected row of the [fee table](basket.log) has 25,348, 68,867, 112,836 and 1,145 billionths for nonresponse whole groups, windows, response blocks and the added allowance, each rounded up. The total rounded once is 208,194 billionths. Other choices of p are separate schedules, each with its own cutoffs and fee.
