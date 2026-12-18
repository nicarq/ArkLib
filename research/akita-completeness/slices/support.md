# Pricing a physical column and its low digits

## Exact comparison for the signed tail

Use the [signed-tail calculation](../columns/argument.md#experiment) and the [refined convex cover](../overlap/scalar.py) $H$ at scale $2^{60}$. Its argument is the variance divided by 256. It dominates both tails together at 496 and $-529$ for the original integer signs. Each of 12 independent masks picks 31 of 128 entries using the first $2^{98}$ colex ranks. All 128 output rotations share those masks.

Divide the squared magnitudes in the column by 256. They are in $[0,1]$. The sum over the rotations of the expected cover is convex and increasing in these entries. As in [the fractional reduction](../columns/argument.md#removing-the-support-conditioning), push two fractional coordinates to an endpoint at fixed total until there is at most one left. Interpolate that last one. It suffices to price a binary vector with $m$ active entries. Below energy 256 the scalar tail is zero by Cauchy–Schwarz.

At one rotation position 127 in a row is never selected. Remove it if active. Of the remaining $m_i$ active entries let $n$ be the number in 123–125 and $h$ the indicator at 126. Use the earliest possible $m_i-n-h$ positions in 0–122. Moving activity earlier cannot reduce an increasing cost. Every support that contains the later position alone maps injectively to an allowed support with the earlier position alone, by decreasing its colex rank. On supports in matched pairs the cost sum stays fixed. Positions 123–125 are exchangeable since the first cylinder samples 31 of 126 and all later cylinders omit those positions.

In each of the 30 [colex cylinders](../selection/law.py), write $N,k$ for the optional population and draws, $u$ for the number of active optional positions and $l$ for the active forced count. Add $\binom{u}{t}\binom{N-u}{k-t}$ to the count at $t+l$. The recursion in [controls_full.py](controls_full.py) checks the resulting 992 representative laws independently by splitting off the largest position.

Let $Z$ be this hit count, $U_i$ the hits among $i$ active positions in an ordinary sample of 31 out of 126, and $\delta=(n+5h)/10$. For every integer $x$ between 0 and 341 and $1\le m_i\le126$, [hits.py](hits.py) checks
$$
  \mathbb E H(x+Z)\le
    (1-\delta)\mathbb E H(x+U_{m_i})+
    \delta\mathbb E H(x+U_{m_i-1})+2^{20}.
$$
The maximum upward rounding of the difference is 854,372 in these integer units, across 338,580 tests. At zero the comparison is exact. At 127 use $U_{126}$ deterministically and count one deletion. A stronger assertion of stochastic domination already fails for 35 initial active sites at the threshold of one hit. The bound above uses the actual cost function.

Replace one row at a time, conditioning on the other eleven counts. Each total $x$ lies in the checked range. Represent each mixture by an independent deletion. Conditional on deletions all twelve rows now have the same sampling rule, with different active counts. For $0\le i<j\le126$ replace $(i,j)$ by $(i+1,j-1)$. For the sums of hits the mass and mean are unchanged. [The convolution check](hits.log) verifies the expectation of every $(x-t)_+$ at integer thresholds can only increase, on all 8,001 pairs. Hence every convex cost on the integer range has the same order, by expansion into an affine part and nonnegative multiples of these functions. Condition on the other rows at each move. For gaps of at least two the sum of squares of active counts decreases. Iteration ends at counts differing by at most one. See [hingeExpansion, hingeOrder and moveMass](Slices.lean).

Let $B_m$ be the expected $H$ for balanced counts of total $m$. Direct convolution verifies it is nondecreasing and convex through 560. Starting with $m$ active entries, the total deletion $D$ is at most $d=\min(m,24)$ including position 127. Over rotations and deletions its mean is at least $1.8m/128$. Every active entry visits 127 once, 126 once and 123–125 once each. The special rule at 127 remaining entries only increases the expected saving. For $m>0$ the chord on $[m-d,m]$ bounds the average by
$$
 B_m-\frac{1.8m}{128d}(B_m-B_{m-d})+12\cdot2^{20}.
$$
Multiply by $128 S/2^{60}$ for $S=512\cdot10^9$ and round up. Interpolate adjacent integer totals at $e/256$ before capping by $S$. Round the energy up to the next multiple of 50 and use the smaller of this and the [previous bound](../overlap/steps.txt). The old table covers small energies including the first interval. Use $S$ from 142,500 onward. At 51,500 the price falls from 968,011,069 to 799,829,408. No independence across rotations is used.

## The parity correction

For one prospective L2 draw let $z_i$ be the integer response in the two cells at $r,r+512$ and put $p_i=z_i\bmod2$. In each cell use weight 1 at coefficient indices divisible by four and 2 elsewhere. The total weight is 448 and the sum of squares is 832. Write
$$
 C_r=\tfrac12\sum_i w_i(-1)^{z_i},\qquad
 X=\sum_i w_i(x_i^2-22+p_i)
$$
for balanced low digits $x_i$. The actual low cost is $9632+X+C_r$. The [previous calculation](../score/digits.md#what-the-column-certificate-means) bounded it by $9856+X$. In column $j$ the low pair uses $r=171j\bmod512$. Keep the other two pair indices, mixed moments, opening and high proxy unchanged.

If $\mathbb E_B C_r^4\le F$, reduce the center $u$ by 200 and replace $R_+$ by $R_++(C_r-24)_+$. This is at most 7,720 since $C_r\le224$. The inequality $(c-24)_+\le c^2/96$ and the triangle inequality in second norm give
$$
 v^+=v+\lceil F/96^2\rceil+\lceil 2\sqrt{vF}/96\rceil
$$
as an upper bound on the new second moment. Rounding the square root upward first also suffices. At $v=31617$ this fits 33,000 even for $F=134000$. The correction need not be independent of the middle remainder. See [takePositive, shifted and transferredVariance](Slices.lean).

There are two ways to justify $F$. The [setup argument](collisions.md) gives a stochastic bound for $F=134000$ on particular classes. The following direct test works on any physical prefix.

## A deterministic test for a pair

For each subset of two or four distinct output indices XOR their parity rotation rows. Each block gives 128 bits, and $m$ denotes the minority count there. Conditional on a support the integer signs have no effect on parity. Complementing a row changes only the overall sign since support size is fixed. For a cylinder with $k$ optional draws from $N$ and $h$ minority sites among them, the unnormalized bias, up to sign, is
$$
 \sum_{t=0}^k(-1)^t\binom ht\binom{N-h}{k-t}.
$$
Maximize the absolute value over $\max(0,N+m-128)\le h\le\min(N,m)$, sum over cylinders and divide by $2^{98}$. [controls_full.py](controls_full.py) verifies an upper bound $(4/5)^{(m-2)_+}$ for all 65 values of $m$.

The cyclic count of transitions is at most $2m$ per block. Require at least 500 transitions summed over the 30 blocks for **every** subset tested. Then $\sum(m-2)_+\ge190$. Independence of the support draws bounds the absolute bias by $(4/5)^{190}$. Expanding the fourth power gives at most three pairings for the even-multiplicity terms and the above bias for all other terms. Hence
$$
 \mathbb E_B C_r^4\le (3\cdot832^2+448^4(4/5)^{190})/16 <129793.
$$

[differences.cpp](differences.cpp) takes the cyclic differences before rotating. XOR commutes with this operation. Flatten positions as $2i+b$ for coefficient $i$ and cell side $b$. Translating by an even offset preserves total transitions. Start at the first endpoint of a shortest circular gap and translate it to 0 or 1. The gap is at most 128 for pairs and 64 for quadruples. Enumerate the other gaps with the same minimum, including ties. This explains the loop bounds and avoids assuming that the colex law is invariant under rotation. The [six reconstructions](examples.log) give minimum transition counts of at least 728. If a general prefix fails this sufficient test one may always keep the previous center and variance.
