# A gain on one side with arbitrary offsets

Use the [law, notation and layout](README.md#law-and-geometry). This section proves the ordinary coverage and two extra packet-average estimates. See `gains.py`, `support.py` and their logs.

## The L2 mask

Fix **all** S2 input cells. For a physical cell take residues modulo 16. Call a position nonbinary here when its residue is outside $\{0,8\}$. Call a set of positions marked when it is neither all 0 nor all 8. These are tests in a bound, with no effect on the proof. A colex layer has all $k$-subsets of shifts $0,\ldots,n-1$ and a fixed set of $31-k$ shifts. Starting with $2^{98}$ slots, $k=31$, take the largest $n$ with $\binom nk$ no greater than the remaining slots. Subtract this many, force shift $n$ in subsequent layers, and decrease $k$. Stop at zero. The first layer is $(126,31)$.

* If one cell has both residues 0 and 8, for each scalar output pair the supports interchanging precisely those two reads when both corresponding shifts are free. The signs and arbitrary offsets can be coupled so that the results differ by 8 modulo 16. The two squared digits sum to at most 64, for gain at least 64 over the pair. There are $\binom{n-2}{k-1}$ such pairs per output with both shifts free. Summing the output weights of eligible scalars gives at least $(224-4(128-n))_+$ since at most two translates of the complement are lost and each scalar has weight at most 2. Summing over layers and dividing by $2^{98}$ gives gain over 2559.
* Select $1\le d\le4$ nonbinary positions of a single cell. If $t$ of them are read by free shifts, freeze everything except their signs, retaining arbitrary offsets. Reduction modulo 8, reflection and absorption of signed eights into the offset reduce their amplitudes to $1,2,3,4$. The worst gains $64-\mathbb E d(z)^2$ for $t=0,1,2,3,4$ are $g_t=0,14,14,20,20$. These follow by enumerating all multisets and all 16 offsets. With $s$ selected positions in the free range use
$$
 A_s=\sum_{j=0}^s\binom sj\binom{n-s}{k-j}g_j .
$$
For every used layer $n>16$, direct verification gives $A_s\ge sA_d/d$. The weighted sum of $s$ over output positions is at least $d(224-2(128-n))$. Thus the lower estimates are $2^{-98}\sum_{n>16}(224-2(128-n))A_d$, respectively greater than 753.81, 1326.83, 1779.43 and 2149.98. In particular 2149 times $d/4$ always works.
* Suppose every cell has at least four positions different from 8. Unless one of the preceding cases already gives 2149, every cell has at most three positions different from 0. Indeed a cell with residue 8 and no 0 would have at least four nonbinary positions. For each block and fixed scalar the first complex character averaged over signs is the product of cosines of the selected entries. In the first colex layer its support average is nonnegative. It is multilinear in at most three cosines in $[-1,1]$, and testing the vertices amounts to checking
$$
 \sum_j(-1)^j\binom tj\binom{126-t}{31-j}\ge0\quad(0\le t\le3).
$$
The other layers have mass below $1/8$, so each block factor is in $[-1/8,1]$. Their product is at least $-1/8$ by mask independence at fixed S2. The 16-point inequality $d(z)^2\le32(1-\cos(\pi z/8))$ now bounds every scalar mean by 36 and gives more than 2149 gain.

Consequently at **fixed** S2
$$
 G(p)\ge2149\min\left(1,\min_b\#\{i:(Px_{bp})_i\ne8\bmod16\}/4\right). \tag{1}
$$
Indeed if the inside count is $1,2,3$, that cell either has both 0 and 8 or contributes that many nonbinary positions. Also if four disjoint sets within a single physical cell include $D$ marked sets, then $G(p)\ge2149D/4$. A marked set either has both residues or supplies a nonbinary site. A logical singleton with value outside $\{0,-8\}$ marks its physical singleton. A logical site with such a value in a pair marks the set of the two physical outputs. If both outputs were 0 or both 8 modulo 16, solving the two equations would force both inputs to be 0 or 8 modulo 16.

## An L1 low source

Fix the setup and S1 before the L1 masks. If any of the four low source columns at $p$ has all four singleton lanes $\ell=0,4,8,12$ active, then
$$
 \mathbb E G(p)\ge2149(1-.314)>1474. \tag{2}
$$
Active means at least one of the S1 rows has a nonzero entry somewhere in that lane over its 128 times. Choose such a row separately for each lane, freezing all other row masks in the calculation for that lane.

Here is why each of the four disjoint eight-time sets is marked with probability at least .686. In $A=(\mathbb Z/16)[Y]/(Y^{128}+1)$ let $s$ be its nonzero lane polynomial, with all coefficients of magnitude at most four. Then $s$ divides 8. To see this, write $\pi=1+Y$. The equality $\pi^{128}=2u$ has $u\bmod2=Y^{64}$, a unit. This follows from $v_2\binom{128}j=7-v_2(j)$ for $1\le j\le127$. A polynomial with odd coefficient has binary order $\nu<128$ at $1+Y$ and is $\pi^\nu v+2b$ with $v$ a unit. Factoring $\pi^\nu$ leaves a unit by reduction modulo $(2,\pi)$. Thus this polynomial divides 2. The common power of two removed from $s$ was at most four.

Project cyclic multiplication with the prescribed negative wrap by $s$ onto the chosen eight coordinates. Its image $H$ contains $8(\mathbb Z/16)^8$. Therefore $|H/2H|=|H[2]|=2^8$. Equivalently the parity projection of the homogeneous kernel has codimension eight by `PooledCost.MaskParity.kernel_projection` with $A=(\mathbb Z/16)^{128}$ as an additive group and parity kernel $2A$. The two unmarked targets differ by the all-eight vector. Passing to the quotient by that additional vector costs at most one binary dimension. The actual mask signs disappear modulo two. Hence an unmarked output forces the support vector to satisfy at least seven independent affine binary constraints, even with all other rows providing the offset. Deleting seven pivot coordinates is injective on the admissible supports. `PooledCost.SevenSupport.probability` bounds their number times 1000 by $314\cdot2^{98}$ via $\sum_{j=24}^{31}\binom{121}j$. No assumption of a full-shell or rotation-invariant mask law is made.

If the hypothesis of (2) fails, every low source cell has at least one identically zero singleton lane and hence eight physical zero positions.

## L1 carry cost

At fixed S1 and supports an L1 scalar $z$ is a sum of independent signs with integer weights of magnitude at most 4 and squared-weight sum $V\le54560$. A carried-middle digit of $-8$ requires $z\bmod256\in[120,135]$. Its probability is below .074. The extended high digit $-8$ requires $|z|\ge1929$, giving upper probability $2\cdot10^{-14}$ by the signed exponential bound. These statements concern individual coordinates.

Here are details for the middle calculation. For $V\le2100$ use $2\exp(-120^2/4200)<.07$. Otherwise let $a_j$ be the real cosine coefficient of the 16-point indicator above on the 256-cycle, with the $1/256$ normalization. The real mask factor is $\chi_j=\prod_u\cos(\pi j u/128)^{n_u}$ with $n_u$ the number of weights of absolute size $u=1,\ldots,4$. We have $a_0=1/16$ and all nonzero multiples of 16 vanish. Up to $j=16$ the mask factors are nonnegative and decreasing, and for each consecutive odd-even pair the odd coefficient is negative and the sum is nonpositive. This is checked with directed cosine bounds. Drop the pairs from $(3,4)$ on through $(15,16)$. Retain
$$
 \chi_1\ge \cos(\pi/32)^{V/16},\qquad
 \chi_2\le \cos(\pi/64)^V .
$$
Both follow from monotone decrease of $\log(\cos t)/t^2$ on $(0,\pi/2)$, by differentiating $t\tan t+2\log(\cos t)$. For the remaining $17\le j\le127$ use weighted arithmetic-geometric mean
$$
 |\chi_j|\le\sum_{u=1}^4\frac{n_u u^2}V |\cos(\pi j u/128)|^{V/u^2}.
$$
Take the maximum over $u$ **after** summing these costs with weights $2|a_j|$. `gains.py` rounds powers and cosines outwards in variance bins of width 100, using the integer half-angle intervals in `digits/spectrum.py`. The maximum certified upper number in this branch is 0.072749535. The small-variance exponential comparisons use positive Taylor sums of the reciprocal.

For each of the four middle and four high cells let its cost be the fraction of its 32 singleton positions equal to $-8$, and let $C$ be their sum. Uniformly over S1,
$$
 \mathbb E_{m_1} C\le c=4(.074+2\cdot10^{-14}).
$$
A cell of cost $c'$ has at least $32(1-c')$ positions different from 8. In (1), applied only to these eight cells, the normalized contribution is therefore at least $(1-C)_+$.

## The remaining cells

If any T1 row below 109 used by $p$ is live in the pre-setup sense of `shifts/argument.md`, take the stronger [setup estimate](setup.md) for that single cell **before** imposing any setup-dependent tests. Otherwise all those cells vanish. Fix S1 in this latter case. If (2) applies, use it. Else the low cells have eight zeros each.

The E1 map is a degree-at-most-12 multilinear polynomial in the 12 fresh $K$ coordinates of `moving/points.hpp::nextPartials`, with S1 entries as its Boolean evaluations. Each logical cell reads one basis component, one digit plane, all 128 times. For a nonconstant time polynomial, choose a nonzero slope in one axis. By the polynomial zero bound the slope vanishes on mass at most $11/q^4$ of the remaining choices. Else the $K$ value is uniform in the chosen axis and each basis component is a uniform field word. In particular a single digit avoids $\{0,-8\}$ with probability at least
$$
 u=1-(2^{32}/q)/8-11/q^4 .
$$
If the polynomial is constant it evaluates at any Boolean vertex, so its scalar components have magnitude at most 4 and no digit $-8$. Thus if any E1 cell has at least four variable singleton times, use the four marks to obtain expected gain $2149u$. This test uses S1 alone. If none does, all E1 cells have at least 29 singleton positions different from 8. This argument needs no independence among the tested times.

In the ordinary regions $[0,64),[432,752),[768,832),[840,1024)$ block 29 contains an earlier T1 cell, bits, or zeros. Bits have singleton magnitudes at most one. Therefore (1) contributes at least $2149(1-c)$ in the remaining case. Together with (2) these estimates give 1474.

For Q1 at $p\in[192,224)$ the polynomial can depend on the L1 mask, so classify it **after** fixing that mask. In this remaining case choose a low source column and its inactive singleton lane. Evaluating the E1 polynomial at this Boolean vertex gives zero in all rows and times. Q1 is the high part of the linear combination with L1 masks, hence its constant times are zero. For each nonconstant time the same slope argument bounds the chance of $-8$ by $(2^{32}/q)/16+11/q^4<.063$. The expected fraction of bad singleton positions is at most .063. Adding this to $c$ in (1) gives gain at least 1377. No independence between the Q1 classification and $C$ has been used.

## Optional full-packet averages

Let $F_p$ be the fraction of the 32 singleton positions in the remaining suffix cell different from $-8$. For a suffix independent of the L1 mask at fixed setup and E1, (1) gives at least $2149 F_p(1-C)$ in the remaining case. In the earlier strong branches the unconditional estimate also dominates $2149\cdot .686\mathbb E F_p$ since $0\le F_p\le1$. In particular this conclusion holds when an E1 marker test was decided before averaging E1. The reductions for T1[109], B1, D1 and the tiny quotients have this independence. For a whole aligned field packet the mean of $F_p$ is at least $1/8$ by `PooledCost.SignedPlanes.one`, giving mean gain at least 184. Indeed the eight-digit canonical representative is in $[-2290649125,2004318071]$ by `law/prefix.hpp`, and the eight $-8$ digits are impossible there. Widths 64, 128 and 256 preserve the singleton residue on all planes.

For A1, negating all L1 masks preserves the full raw law and negates each quotient field word, since the high-coefficient expression uses the linear raw response. The two canonical representatives sum to 0 or $-q$. By `PooledCost.SignedPlanes.opposite` they have at most eight hits between their sixteen digits. Thus the mean of $F_p$ over A1 is at least $1/2$. Here $C$ can be dependent. On each branch fixed before the mask, use $.686(\mathbb E F_p-c)/(1-c)$ as the normalized lower estimate. In the remaining case the gain is nonnegative and dominates $\mathbb E(F_p-C)\ge\mathbb E F_p-c$ in normalized units, with $.686/(1-c)\le1$. In the strong cases the estimate is at most $.686$ since $\mathbb E F_p\le1$. Average this affine bound over the branches before using sign symmetry. The resulting full-A1 mean gain is at least $2149\cdot .686(1/2-c)/(1-c)>427$. These packet averages are useful without the F0 comparison. They are **not** assigned to arbitrary leftover positions after stronger estimates.

The extra packet total in `support.log` uses, in addition to the ordinary regions, the setup gains on $[96,160),[352,384),[416,432)$. The T1[109] complement consists of whole 16-cell packets, as do B1 groups 2 and 3. Both tiny quotient regions are retained whole. This gives a separate unconditional raw upper bound 13,462,608 before the stronger binary result.
