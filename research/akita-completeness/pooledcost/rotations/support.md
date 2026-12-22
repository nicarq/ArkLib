# Two bounds on the same 128 rotations

Use the actual twelve input rows of one [physical column](../balanced/opening.md#physical-columns) at L3. Each has 128 integer entries with magnitudes $a_i\le16$ and squared sum at most 14,336. Indeed each full cell is a [packing](../../law/prefix.hpp#L32) of 32 singleton digits and 48 pairs with magnitudes at most eight before packing. Binary rows and zero padding obey the same bounds. Keep the first $2^{98}$ colex supports of 31 positions in each row with independent signs. Rows are independent on a fresh attempt. Their entries, the other columns and the rotations need no independence.

Let $C_k$ be the [previous prices](../balanced/rounding.md) in units of $10^{-9}$. At the uncapped knots used on this page, the sum of the 128 one-coordinate rejection probabilities in this column is at most $C_k/(512\cdot10^9)$ at the upward energy knot $E=50k$. This page gives a sharpening at a fixed column. Later we can use any **upper bound** on energy at the chosen knot.

## A finite Fourier bound

Consider one output rotation. Write X for its signed scalar. On this rotation the negacyclic changes of sign are absorbed into the independent signs. By [the two actual thresholds](../balanced/signs.md) and symmetry, rejection has probability
$\Pr[X\ge496]+\Pr[X\ge529]$.

Take $N=1024$, $w=1+t/2000>1$, $\theta_k=2\pi k/N$ and $z_k=w\exp(\mathrm i\theta_k)$. For an integer a we have
$$
 1_{\{X\ge a\}}\le
 \sum_{j=0}^{N-1} w^{X-a-j}\,1_{\{X-a-j\equiv0\bmod N\}} .
$$
Indeed when the event holds take the residue of $X-a$ in $[0,N)$ for j. Then $X-a-j$ is nonnegative. Use the finite root-of-unity sum for the congruence. Combine the two thresholds before taking absolute values, and apply the triangle inequality. The geometric sum in $z_k^{-1}$ has numerator $1-w^{-N}$, at most one. The result is at most
$$
 \frac{w^{-496}}N \sum_{k=0}^{N-1}
 A_k\prod_{\text{rows}}\mathbb E_S\prod_{i\in S}r_{k,a_i},\quad
 A_k=\left|\frac{1+z_k^{-33}}{1-z_k^{-1}}\right|,\qquad
 r_{k,j}=\left|\frac{z_k^j+z_k^{-j}}2\right|.
 \tag{1}
$$
[CyclicPrices.roots, charge and geometric](../pool/modules/CyclicPrices.lean) check the root sum for a primitive root and the two-threshold bound for a nonnegative finite measure under that sum identity. For the geometric factor the cycle value is $w^{-N}\in[0,1]$. The indices i within each row refer to support positions after the rotation, so the magnitude at i comes from position $r-i$ modulo 128 on rotation r. This is an upper bound on the probability of the two tails combined, with the same support in both.

## The colex endpoint

Fix k and take the rounded upper estimates $r_j$ for $r_{k,j}$ in [the computation](grid.md), with $r_0=1$. Set
$$
 b_j=(r_j-1)_+,\quad G=\max b_j,\qquad
 g\ge\max_{1\le j\le16} b_j/j^2,\qquad 14336g/126\le.3.
$$
In one row write $x_i=b_{a_i}$, $y=\sum_{i<126}x_i/126$. Then
$$
 \mathbb E_S\prod_{i\in S} r_{a_i}
 \le \left(1+y+\frac{3x_{126}}{5\cdot126}\right)^{31}.
 \tag{2}
$$

Position 127 is never used. Expand $\prod_{i\in S}(1+x_i)$. For a specified set of h indices below 126 the inclusion probability is largest on the first h indices. Replacing a later required position by an earlier one cannot reduce the count. Sets already containing both are unchanged, and replacing inside the others decreases the colex rank. The same argument holds when also requiring index 126.

Write $p_h$ for the first maximum and $p'_h$ for inclusion of both the first h and index 126. In each [colex cylinder](../../selection/law.py) with m optional draws in the first n positions, $m<n$. The count of sets containing the first h is $\binom{n-h}{m-h}$ for $h\le m$, zero otherwise. For $p'_h$ omit the first cylinder. Every later one forces index 126. [The exact count](colex.py) checks
$$
 p_h\binom{126}h\le\binom{31}h,\qquad
 d_h=\frac{126 p'_h\binom{126}h}{31\binom{30}h}
 \quad\text{is nondecreasing for }0\le h\le30 .
$$
The elementary symmetric sum of order h of the first 126 entries is at most $\binom{126}h y^h$. For any nonnegative list of fixed length and sum, a maximizer with smallest sum of squares has equal entries. Averaging two entries preserves their sum and increases their product, so cannot decrease the symmetric sum. This proves the estimate, also used below for other lengths.

Thus the terms without position 126 cost at most $(1+y)^{31}$. Its terms cost at most
$$
 x_{126}\frac{31}{126}(1+y)^{30}\, \mathbb E d_K,
 \qquad K\sim\operatorname{Binomial}(30,y/(1+y)).
$$
Coupling the 30 trials by shared uniform numbers places the largest mean at $y=.3$, since $y\le14336g/126$. [The checker](columns.log) bounds that mean by .586236. Replacing it by $3/5$ gives (2) by the first two terms of the binomial expansion.

## Retaining the lost positions

Let $B=\sum x_i$ across all twelve rows. On a rotation put
$$
 D=\sum_{\text{rows}}(x_{127}+\tfrac25 x_{126}),\quad
 d=\tfrac{84}5G,\qquad F(x)=(1+x/1512)^{372}.
$$
The arithmetic-geometric mean inequality on (2) bounds the product of twelve expectations by $F(B-D)$. We have $0\le D\le d$ and the average D over the 128 rotations is $7B/(5\cdot128)$, since every entry visits each position once. When $G>0$, convexity on $[-d,\infty)$ and the endpoint chord bound the average product by
$$
 L(B)=(1-B/(1536G))F(B)+(B/(1536G))F(B-d).
$$
Here $G\le256g<1$. If $B_*=gE\le1519G$, then $L(B)\le L(B_*)$. Indeed $B\le B_*$ and the derivative at x is at least
$$
 (1-(x+d)/(1536G))F'(x)+(x/(1536G))F'(x-d)\ge0
$$
by $F(x)-F(x-d)\le d F'(x)$. Otherwise use $F(B_*)$. For $G=0$ the unadjusted estimate suffices as well.

## Keeping one row in the calculation

The second bound uses an additional condition on one row. For that row require
$$
 \sum_i(1+g a_i^2-r_{a_i})\ge l ,
 \tag{3}
$$
with the nonnegative l from [the grid](grid.md). This condition is unchanged by rotation. Write $e=g\sum_i a_i^2$ within that row, $e_*=14336g$ and $h=1-\min_j r_j$. In a cylinder with n optional positions and m draws, the sum of the first n factors is at most
$$
 n+e-\tau_n,\qquad \tau_n=(l-(128-n)h)_+ .
$$
The positive part uses two upper bounds. Directly $r_{a_i}\le1+g a_i^2$. Also (3) bounds the sum of all 128 factors, and each omitted factor is at least $1-h$.

Apply the symmetric sum bound on these n positions and use $1+G$ on every forced position. Relative to $(1+e/126)^{31}$ this gives a factor at most
$$
 (1+G)^{31-m}
 \left(\frac{126(n+e_*-\tau_n)_+}{n(126+e_*)}\right)^m .
$$
We dropped $31-m$ denominator factors at least one. The ratio with e in place of $e_*$ is increasing because $126-n+\tau_n\ge0$. Use this comparison on the first ten cylinders with their original probabilities. On the remaining mass use $(1+G)^{31}$. Average and take the minimum with one, allowed by (2). Denote the result by Z.

Apply (2) without the lost positions on the other eleven rows, bounding each $\sum x_i$ by g times its energy. A second arithmetic-geometric mean inequality gives $Z F(B_*)$ for every rotation. For each k independently take the better of this and the preceding rotation average in (1). Neither bound assumes independent rotations or renews any masks.
