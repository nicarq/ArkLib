# A scalar price before the shared point

Fix the setup, the earlier history, an L2 candidate index and its fresh tuple of masks on the [original law](../../historymass/README.md#experiment). Only the fresh point is averaged in this step. On an L2 pass let q be the true rejection probability of one L3 attempt at the resulting history. On failure set q to zero. Let $0\le W\le q^{4096}$ and $p=\mathbb E_{\rm point}W$. We work on the good prefixes of [the fixed-word comparison](../../pointcost/all_openings.md#joint-fee). Discard $p<2^{-39}$.

## One price per energy knot

Use the actual energy definitions in [the score](README.md#the-score). On a pass write $n=L_j+M_j+H_j$, $S=S_j$ and $B_i=224$ in bands 1 and 2 counted from zero, zero otherwise. The binary energy is bounded by $B_i$ for every point and index. Then
$$
 0\le n\le86016,\quad 0\le S\le14336m_i,\quad
 k=\lceil(n+B_i+S)/50\rceil .
$$
Only the opening $O_j$ on columns 0–239 still has to be priced. Use the [ascending rejection prices](../balanced/rounding.md) and [the physical packing and guide](../balanced/opening.md#physical-columns). These prices are for one actual attempt before taking the retry power.

For bands 2 and 3 use the ordinary price $y_i(k)=C_k/10^9$ through 2850. The table saturates at 512. A larger k can pay 513. For each of bands 0 and 1 use the following block comparison on eight consecutive columns.

Use $L=16384$ ticks per unit and $Q=2^{32}-99$. The increasing convex guide G starts at the first two ordinary prices in billionths and appends the larger of the next price and linear extrapolation. Write $X(E)=L G((E+49)/50)/10^9$ with linear interpolation. If $k\le2363$ use $X(50k+O_j)$ as a tick price. It covers the staircase even at integer energies just above a knot, and is at most $450L$. For larger k put zero in place of k and also pay 512 ordinary units, retaining that column inside the common block.

Set $N=12604$ for the first band and $5462$ for the second, $\beta=1+1/N$, $\rho=(2^{32}/Q)^4$ and $\epsilon=9/(2Q^2)$. On the auxiliary comparison grid put $U=56\sum_{i=1}^4 d_i^2$ for independent uniform digits in $[-8,7]$. With $z=\lceil X(50k+U)\rceil$, find a nonnegative integer $c_j$ satisfying
$$
       \rho(\mathbb E_{\rm grid}\beta^{z-c_j})^8\le1.
$$
[The calculation](score_prices.py) uses [the directed integer powers](../balanced/opening.py) and cross multiplication on all 2,364 knots per band. In `gridrow` the base is set to the tested energy itself so every knot is checked by the full grid sum.

## A logarithm of the actual point mean

Put $v=\lceil (N+1)\log(1/p)/8\rceil$, $C_*=\sum_j(c_j+v)$ over this block, and $X_*=\sum_j X(50k_j+O_j)$ including any zero surrogates. Since $\log\beta\ge1/(N+1)$, multiplication of the eight grid estimates contributes at most p after this shift and the single density factor. Use [the four-word comparison](../../fourword/README.md) for the increasing convex hinge on the block. On the grid use $(N+t)_+\le N\beta^t$ at integer t by Bernoulli's inequality. Then
$$
 \mathbb E_{\rm point}(X_*-C_*+N)_+
        \le Np+\epsilon(8\cdot450L+N).
$$
Since $W\le1$, it follows that $\mathbb E_{\rm point}WX_*\le pC_*+\epsilon(8\cdot450L+N)$. The error is at most $8\cdot2^{-39}\le8p$ by [the integer check](score_prices.py). Thus two ticks per column cover both the error and rounding v. Charge $y_i(k)=(c_j+2)/L$, rounded up in billionths. At k zero this is at most one. Therefore use 513 on oversized columns, retaining the log payment for all eight. The actual joint law at a shared point is used throughout. Only the comparison grid has independent columns.

After summing blocks and nonopening columns the rejection estimate is
$$
 \mathbb E_{\rm point} W q
 \le p\left(\frac1{512}\sum_j y_i(k_j)-\gamma\log p\right),
 \qquad
 \gamma=\frac{80\cdot12605+160\cdot5463}{512\cdot8L}
       =\frac{117655}{4194304}.
$$

## Comparing the prices with a polynomial

Use the response penalty R and image polynomials $P_i$ of [the score](README.md#the-score). For a nonnegative integer u let
$$
 A(u)=R(u/800),\qquad D(u)=750000(u/10000)^4,\qquad
 C(d)=\min_{0\le u\le d,\ u\in\mathbb Z}(A(u)+D(d-u)).
$$
Both costs start at zero with nonnegative nondecreasing first differences, verified for every argument. Merging the two lists of first differences in order and summing the first d gives C exactly. Indeed they can be taken in prefix order within each list even at ties. This proves discrete convexity too.

On a pass $50k-49\le n+B_i+S$. The two nonnegative integer displacements $(L_j+M_j-19264)_+$ and $(H_j-1000)_+$ sum to at least $d=(50k-49-B_i-S-19264-1000)_+$ by [DirectCentered.displacement](../pool/modules/DirectCentered.lean). Their costs therefore cover $C(d)$. At every feasible knot the [exact calculation](score_prices.log) gives
$$
 3397\,y_i(k)\le P_i\left(\frac{S-4816m_i-194}{400m_i}\right)+C(d).
$$
With $s=50k-49-B_i$ the integer domain of S is $[\max(0,s-86016),\min(14336m_i,s+49)]$. The image polynomial is convex since $3d_i^2\le8c_i e_i$ for its quadratic, cubic and quartic coefficients $c_i,d_i,e_i$. The sum with $C(d)$ is discretely convex on that domain. At each knot check its minimum by neighbor comparisons, including one-sided tests at the endpoints. The smallest gap over all 12,333 knots is at least .109138305. Thus
$$
          3397\,\mathbb E_{\rm point} Wq
               \le p(X+g-3397\gamma\log p)
$$
with the two scores evaluated before sampling the point. All tests of the price use passing draws or the stated extension with zero weight on failures.
