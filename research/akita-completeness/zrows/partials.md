# Two partial openings from correlated response digits

[Inputs and law](argument.md) · [weighted comparison](energy.md) · [exact constants](eight.py)

## A bound uniform over directions

Write $K=\mathbb F_{q^4}$, $Q=|K|$. The nine independent endpoint coordinates in $K$ are shared between the rows. A lane is one of the 32 logical $K$ coordinates before packing. Pair lane $k$ with $k+16$ for $0\le k<16$. The [embedding](../independent/sources/akita-types/src/field_reduction.rs#L185) sends a pair to a disjoint group of eight physical scalars. The [multilinear evaluation](../images/partial.md) acts in each lane. We do not assume the sixteen pairs are independent.

On a row split 512 columns into 64 aligned tiles of eight columns. Each contains at least two complete response triples. Choose one by position and hold the remaining sources fixed. This fixes every other column since a chosen source has no digit outside its tile. In one lane pair write $L,M,H\in K^2$ for these digits. The low vector has
$$
 \sup_b\Pr[t\cdot L=b]\le 8^{-4}=2^{-12}\qquad(0\ne t\in K^2).
$$
Indeed choose a lane with nonzero coefficient and vary its four basis entries by all even shifts modulo 16. On each orbit the $8^4$ values are equiprobable and distinct since the balanced representatives remain distinct in $\mathbb F_q$. This uses the [coset property](argument.md), including when other lanes have correlations.

Let $u\in K^3$ be the bottom axes and $W(u)$ the sum of the three vectors times their multilinear tile weights. At the Boolean vertex for the first column, $W=L$. Suppose at a fixed $u$ some $t\ne0$ gives collision probability at least $2^{-11}$ for $t\cdot W$. Draw two independent copies of the difference of two independent samples from this tile. For the first difference, $t\cdot\Delta W_1=0$ and $\Delta L_1\ne0$ have joint mass at least $2^{-11}-2^{-12}$. For such a first difference, the second lies in the same kernel with $\Delta L_2$ outside the span of $\Delta L_1$ with probability at least the same amount. Indeed every line is the kernel of a nonzero linear form, whose collision bound at the low digit is $2^{-12}$.

Thus with probability at least $2^{-24}$ the polynomial
$$
 f(v)=\det(\Delta W_1(v),\Delta W_2(v))
$$
vanishes at $u$ and is nonzero at the Boolean low vertex. For each fixed choice of samples such a nonzero polynomial has total degree at most six and vanishes on at most $6/Q$ of the uniform bottom axes. Summing over samples first proves a bound $6\cdot2^{24}/Q$ for **existence** of a bad direction at a tile. There is no union over directions. For both rows, all pairs and all tiles the mass is bounded by
$$
 p=32\cdot64\cdot6\cdot2^{24}/Q<2^{-90}.
$$
This estimate is for unnormalized endpoint mass. Bottom failure will be handled inside a moment, not discarded at that probability.

## The six upper axes

Fix passing bottom axes and the offsets. The 64 chosen sources per row are independent. For a pair let $D_i$ be the chi-square divergence of its output law from uniform on $K^2$. With a fixed nontrivial additive character $\chi$ of $K$, Parseval gives the sum over nonzero frequencies $t\in K^2$ of the products over tiles $x$ of
$$
 |\mathbb E\chi(\lambda_x\,t\cdot W_x)|^2
$$
where $\lambda_x$ is the six-coordinate upper weight. Discarding the other fixed columns affects only a phase. Group frequencies into lines over $K$. Within a line an overall nonzero factor permutes the frequencies. On regular endpoints the remaining ratios are independent uniform on $K^*\setminus\{-1\}$. The [multiplicative Gauss sum recurrence](../images/partial.md#a-mixing-lemma-with-distinct-input-laws) for a fixed representative of the line starts with collision at most $2^{-11}$ on each tile. This calculation allows different tile laws and shared ratios.

For clarity put $N_{0,k}=2^{-11k}$ and
$$
 N_{j,1}=N_{j-1,2},\qquad
 N_{j,k}=N_{j-1,2k}+\binom k2 2^{-127}N_{j-1,k-1}\quad(k\ge2).
$$
On regular endpoints and good bottom axes the integral of $D_i$ is at most
$$
 S=(Q^2-1)\left(\frac{Q-1}{Q-2}\right)^6 N_{6,1}<2^{-41}.
$$
Each of $Q+1$ lines contributes $Q-1$ times the mean over nonzero scalars, with the ratio cost paid once per axis. The integral includes the indicator of the tests. No division by their passing probability occurs.

## Combining dependent pairs

Use $M_1$ from the [full grid calculation](../nine/arithmetic.md). For a fixed endpoint and fixed reference translations, the two rows use disjoint sources. In each row use Hölder across sixteen pairs with weights $1/16$. For each pair apply Cauchy–Schwarz against the uniform law at tilt $16t$. The squared density norm is $1+D_i$. Each pair has two physical coefficients of weight one and six of weight two. Multiplying the uniform moments over one row recovers $M_1(32t)$ as an upper bound, since the physical coordinate groups are disjoint. Combining both rows yields
$$
 \mathbb E\exp(t(P_0+P_5-2B))
 \le M_1(32t)^{1/16}\prod_{i=1}^{32}(1+D_i)^{1/32}
 \le M_1(32t)^{1/16}\left(1+\tfrac1{32}\sum_iD_i\right),\qquad B=115248 .
$$
This step uses independence between the two rows only under the auxiliary digit law given translations, with the endpoint fixed.

Let $m$ be an upper bound on the mass of a regular endpoint class and let $W_*=\exp(2t(344960-B))$. Split off bad bottom axes **before** applying Hölder to the pairs, bounding the original two-row integrand there by $W_*$. On the good part integrate the score over all regular endpoints if necessary. The integral of the original centered moment over the class is at most $m$ times
$$
 \min\left(W_*,\ \frac{1.001}{m}\left[M_1(32t)^{1/16}(m+S)+pW_*\right]\right).
$$
The bounds hold uniformly for the auxiliary translations, fixed before the fresh endpoint. This avoids assuming independence between any two endpoint tests. The first argument of the minimum also follows directly for every actual input. Once a candidate band is fixed, its mass bound holds at every endpoint of the class, and the same calculation applies.

## Exactly one degenerate coordinate

Fix the lost axis and its Boolean value. Integrate the other eight axes with regularity indicators. If an upper axis is lost, retain the 32 active eight-column tiles. If one of the bottom three is lost, use 32 tiles of sixteen columns. In every such tile some complete triple has its low vertex compatible with the lost bit. This is [checked exhaustively](test_edges.py) for both rows. The other two digits may have zero weight. In either case there are three free bottom axes and five free upper axes. The determinant proof still works at the surviving low vertex, with $p'=32\cdot32\cdot6\cdot2^{24}/Q$.

Split each eight-scalar output into two groups of four physical scalars. In one group a nonzero scalar frequency lifts via trace to a nonzero pair frequency, since the coordinate projection of the packing is onto. Keep a 16-tile face of the five upper axes and drop factors outside it which have modulus at most one. The fifth axis multiplies the face by a common factor. Integrating that axis spreads the fixed frequency over nonzero scalars on its line, since each allowed value has mass $1/Q$. The remaining four ratios use the same recurrence. Thus the unnormalized regular integral per four-scalar group is at most
$$
 S'=(q^4-1)\left(\frac{Q-1}{Q-2}\right)^5 N_{4,1}<2^{-42}.
$$
The fifth ratio cost is conservative. Now use 32 groups per row and the same Hölder and Cauchy–Schwarz argument. With $m=2^{-123}\ge18/Q$ the integral summing all eighteen single degeneracies is bounded by $m$ times
$$
 \min\left(W_*,\,1.001\left[M_1(64t)^{1/32}(1+S')+p'W_*\right]\right).
$$
Two or more degeneracies were already charged in the [six-row endpoint bound](../seven/energy.md).
