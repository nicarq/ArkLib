# From the shared signs to L3 exhaustion

Use the [fixed experiment](README.md). The outer measure is the subprobability on the earlier histories reaching L2, restricted to the good prefix conditions listed below. Write $\mathbb E$ for expectation over one fresh L2 proposal, including proposals that fail. The masks in each block act simultaneously on all cells. Put
$$
 \|X\|_{r,p}=\left\|(\mathbb E |X|^r)^{1/r}\right\|_p,
$$
where the outside norm is over earlier histories. Hölder applies separately at the two levels. In particular the outside norm generally cannot be propagated through a product using the same exponent on both factors.

## The raw high contribution

Let $L$ and $M$ be the [low and middle deviations](../characters/law.md#statement), each centered at 9,632. For the high pair let $Z$ be the [raw quadratic form less its trace given the supports](../powers/argument.md#the-raw-quadratic-form), **scaled by $3/126976$**. Use the [earlier energy split](earlier.md#splitting-the-high-pair). On a pass high energy is at most $1070+Z+d$ by [the integer digit inequality](../upper/argument.md#replacing-two-high-cells), the trace ceiling $62U$ and [shiftedCenter](ShiftPrice.lean).

Restrict $Z$ to edges with both ends in $A$, obtaining $Z_A$. Put $V=Z-Z_A$, $z=a+b$, $v=(b^2+2ab)^{1/2}$. Then
$$
\begin{array}{c|ccc}
 & Z_A & Z & V\\ \hline
 \|\cdot\|_{2,8}& a & z & v\\
 \|\cdot\|_{4,8}&2a&2z&2v
\end{array}
$$
gives upper bounds. For $V$, in the weighted rotation Gram matrix the squared Frobenius contribution consists of the $B,B$ block and both cross blocks. If $C_A,C_B$ are the weighted output covariances formed by summing outer products of the corresponding rotation columns, this is $\operatorname{tr}(C_B^2)+2\operatorname{tr}(C_A C_B)$. Frobenius Cauchy–Schwarz and the [spectral estimate](../pairenergy/spectrum.md#autocorrelation-of-a-set-of-cells) bound it by $416(R(B)^2+2R(A)R(B))$. The raw edge proof applies with the other edge coefficients zero. Take the fourth outer norm on the variance bound using Hölder on the product. This gives $v^2$. The raw fourth moment is bounded by sixteen times the squared variance allowance. All three raw polynomials have zero inner mean.

## Mixed powers with the whole middle digit

Use the [conditional bounds](modes.md#groups-and-retained-masks) and write
$$
 m_i=\|D_i\|_{8/i},\qquad u=\sqrt{m_2},\qquad m=m_4^{1/4},\qquad T=ua+2mv.
$$
Here and below a norm on the right may be replaced by its certified upper bound. For the term with only $A$-edges, condition on the masks of $A$ and use $|\mathbb E_B M^i|\le D_i$. For example
$$
 \|\mathbb E M^2 Z_A^2\|_2\le\|D_2\|_4\|Z_A\|_{2,8}^2\le u^2a^2.
$$
This uses [weightedConditional](ShiftPrice.lean). Consequently $\|MZ_A\|_{2,4}\le ua$. Hölder on $MV$ gives $\|MZ\|_{2,4}\le T$.

The three cross terms in the fourth power have outer second-norm bounds
$$
\begin{aligned}
 C_{31}&=\min(m_3 a+2m^3v,\ m^2T),\\
 C_{22}&=T^2,\\
 C_{13}&=\min(4z^2T,\ 4m_1a^3+4v[Tz+ua(z+a)]).
\end{aligned}
$$
For $C_{31}$ split $Z$ into $Z_A+V$ or apply Cauchy–Schwarz to $M^2(MZ)$. For $C_{13}$ use $(MZ)Z^2$ or the [exact expansion](ShiftPrice.lean)
$$
 MZ^3=MZ_A^3+(MZ)VZ+(MZ_A)V(Z+Z_A).
$$
In the first term use $\mathbb E|Z_A|^3\le(\mathbb E Z_A^2\,\mathbb E Z_A^4)^{1/2}$. The other two terms use inner exponents 2, 4, 4 and outer exponents 4, 8, 8. The entire argument allows correlations between the middle response and the raw proxy.

Let $X=M+Z+d$. Set
$$
\begin{aligned}
 f&=(m_4+4 C_{31}+6 C_{22}+4 C_{13}+16 z^4)^{1/4},\\
 s&=\left(e+2[a\|D_1\|_{8/3}+v\sqrt e]+z^2\right)^{1/2},\qquad e=\|D_2\|_2.
\end{aligned}
$$
For the second line first condition for $MZ_A$, then apply Cauchy–Schwarz for $MV$. The available exponents for the latter give an outer norm of order at least two. With $d_*=30.81$ the triangle inequalities in the mixed norms yield
$$
 \|\mathbb E X^4\|_2\le(f+d_*)^4,\quad
 \|\mathbb E X^2\|_2\le(s+d_*)^2,\quad
 \|\mathbb E X\|_2\le\|D_1\|_2+d_*=\mu .
$$
The shift depends on the earlier setup. It need not be independent of the other terms.

## Low-digit cancellation with the raw term present

Let $\mu_t$ denote the [independent-grid low moments](../characters/law.md#statement). Extend that collision argument to terms $L^t M^k (Z+d)^r$, $t\ge1$. At a fixed prefix expand the last factor in monomials of the signed support variables, including their zeros. The sum of **uniform coefficient ceilings** before raising to the power $r$ is at most
$$
 3840^2\frac{3\cdot448\cdot16^2}{126976}+60\cdot14336\,\xi<41000000.
$$
Indeed $Z$ contains just the ordered off-diagonal edges. Each matrix entry is bounded by the weight sum times $16^2$. The shift adds a constant. Expand over all ordered choices, using these deterministic ceilings before averaging over any hidden image.

For each monomial its multiplier factors across blocks and has absolute value at most one. In a retained block, the [two-copy collision test](../characters/law.md#the-second-moment-of-a-single-mixed-character) now has two extra signed support weights. They depend only on the masks. They leave the character orthogonality over the hidden logical low digits unchanged. Bound their moduli by one after that cancellation. Unretained blocks still cost at most one. No high-pair image is exposed, and the block count is the old count for $t,k$ alone. The zero frequency in the low output labels gives exactly $\mu_t\mathbb E[M^k(Z+d)^r]$.

Write $B(t,k)$ for [the sum of the ordinary and parity bounds](../characters/digit_law.py), including the middle coefficient mass. The accumulated mixed error in the outer second norm is bounded by
$$
 e_n=\sqrt{(251/250)\rho_0}\sum_{t=1}^n\binom nt
 \sum_{k=0}^{n-t}\binom{n-t}k 41000000^{n-t-k}B(t,k),\qquad
 \rho_0=q/(q-99\cdot1280).
$$
[The calculation](mask_cross.log) gives $e_1,e_2<1$ and $e_4\le28679$. With $Y=L+X$ the resulting outer second norms of its first, second and fourth inner moments are bounded by
$$
 U_1=\mu+e_1,\quad U_2=314704+(s+d_*)^2+e_2,\quad
 U_4=296808632440+6\cdot314704(s+d_*)^2+4\cdot8241600\mu+(f+d_*)^4+e_4.
$$
See [lowSecond and lowFourth](ShiftPrice.lean).

For the [projected opening](../shortspan/openings.md) use $n=157353$ and let $O$ be its deviation from 4,816. Else set $O=0,n=0$, including the 24 cells priced at maximum. The fresh opening point is independent of the fresh masks at a fixed prefix. The [one-cell opening estimates](../score/digits.md#the-sign-of-the-opening-correction) imply
$$
 \|\mathbb E(Y+O)^4\|_2\le G_j=U_4+
 1_{n>0}\left(.004 U_4^{3/4}+6nU_2+8n\cdot397U_1+3n^2\right).
$$
The cubic power uses Hölder on both levels.

## Charging an exhausted search

Use the [full scalar table](../slices/cost.md#prices) at the [existing column centers](prices.log). Drop the separately priced middle remainder since $M$ already contains it. Set $Q_j=2000^4$ in the two projected bands and $1900^4$ elsewhere. Let $W_j$ sum the new one-cell prices of the actual T2 cells in column $j$. With $a_0=18/25,\ b_0=7/2500$, [11,122,725 integer checks](prices.py) certify on a pass
$$
 C(E_j)\le W_j\big(a_0+b_0 |Y+O|^4/Q_j\big).
$$
The fourth-power cost for the interval ending at excess $50i$ is $(50i-49)_+^4$, the smallest possible fourth power there. The price construction retains the entire input range before clipping for the later comparison.

Take $K=509440000000$, $\eta=.7$, $\tau=(199/200)^{4096}$ and $b'=(200/199)b_0$. Use [the previous first-passing and reciprocal calculation](../rotloss/prices.md#passing-through-the-search) with the whole penalty in the variable term. Explicitly, at each good prefix set $x=(\Pr[J\land H\mid\mathrm{prefix}]-\tau)_+$. Then
$$
 (K-a_0\sum_jW_j)x\le b'\sum_j W_j\,\mathbb E(Y_j+O_j)^4/Q_j.
$$
Keep the same 300-image groups and clipped moments. For the rounded baseline $M_0=511903766800$ put $g=K-a_0M_0>0$. With $D$ the previous normalized sum of centered cell-group prices, the denominator is at least $g(1-D)$. On $D\le\eta$ divide by this bound. On $D>\eta$ charge $(D/\eta)^6$. [The fourth-norm polynomial](../rotloss/prices.md#bounding-the-dependent-product) gives $\|1_{D\le\eta}/(1-D)\|_4\le1.050687772$ and the sixth-power charge is below .000129375. By Hölder with powers 4, 2, 4 the integrated variable term is bounded by
$$
 \frac{b'}{g}\cdot1.050687772\sum_j \|W_j\|_4\,G_j/Q_j.
$$
The verifier retains unrounded rational bounds until the last step. This argument needs no independence between the penalty, the price, and the denominator.

Add the clipped-cell exception, $2^{-77}$ for the earlier rank tests, $\tau$, $10^{-9}$ for the opening test, $2^{-39}$ for the additional row tests and the conservative $4.2\cdot10^{-7}$ reserve from the mixed calculation. For multiplicity three also include $(251/250)/5864384$ for the disjoint sign balls, even when using a concrete example where that reserve is unnecessary. The low collision calculation uses the rank part of the mixed reserve. The new calculation needs no separate high-frequency exception. [Final bounds](README.md) include these costs once.
