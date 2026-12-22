# The fourth-power alternative before reducing its moment

Fix any nonzero constant input and any ordinary query under the [raw experiment](../reach.md) and the same written comparisons. Take the [fourth-power variant](../../fourword/residual/envelope.md#a-variant-that-never-increases-the-previous-raw-test) at the actual input energy $U_j$ and **$k'=k$**. Both allowed choices of the neighboring remainder give
$$
  \Pr_{\rm raw}[E,\ T'>1480] > 0.051,\qquad
  \mathbb E_{\rm raw}[1_E(T'-1480)_+]>109.
$$
The test therefore fails both proposed targets even though it is pointwise smaller than or equal to the preceding $T$. We only need its part fixed before the L2 masks. The estimate leaves the choice $k'<k$ from the actual autocorrelation open. It supplies no lower bound on the original response or retries. The 73,231-byte plan stays fixed.

## A lower bound using only input energies

Use the same good set $G\subseteq E$ as in [the weighted fourth-power comparison](../fourth.md#submeasure-and-sources). The [constant-input loss](../reach.md) is below $8.047\cdot10^{-8}$, so take $p=0.9999999$ as a lower bound on its mass. Write
$$
 \begin{aligned}
 k(u)&=14+0.002424u,& d(u)&=(0.001286u-104)_+,\\
 r&=\frac{1480\cdot1580^3}{1600^4\cdot480^3},&
 F(u)&=r k(u)(k(u)+d(u))^3.
 \end{aligned}
$$
Substituting $b=480k/(k+d)$ into the moment fee gives precisely $F$. Bin zero makes each maximized price nonnegative. The cap on the first sum is positive on $G$. Hence $T'\ge B=\sum W_jF(U_j)/V$ on this set.

For $u\ge0$ the supporting line
$$
 F(u)\ge1480+\lambda(u-213500),\qquad
 \lambda=158508031726368207/5242880000000000000
$$
follows by putting $x=0.00371u-90$, $a=2424/3710$, $c=14+90a$. Then $k=ax+c$ and $k+d\ge x$. The difference between $(ax+c)x^3$ and its tangent at $y=702$ is
$$
 (x-y)^2\big[a((x+y)^2+2y^2)+c(x+2y)\big]\ge0.
$$
After multiplication by $r$ the tangent at $u=213500$ has value above 1480. On $G$ put $Z=\sum_j W_j(U_j-213500)$. In particular $\lambda Z\le V(B-1480)$.

We show $\mathbb E[1_G Z]\ge3074\cdot10^{12}$, and $\mathbb E[1_A Z]\ge33\cdot10^{12}$ for **any** $A\subseteq G$ of mass at least $p-0.051$. If the probability of $G\cap\{B>1480\}$ were at most $0.051$, take $A=G\cap\{B\le1480\}$, which has $Z\le0$. This contradicts the second estimate. For the excess, integrate the first estimate and use $V\le850\cdot10^9$.

## Counting early E1 cells

The extra energy comes from the early E1 inputs in slots $[12288,14208)$. For the original nonzero constant, choose any nonzero one of its five signed radix-128 digits $d_j$. Let $R$ be the sum of the 1,024 stride-32 masks and $S_t=2\sum_{i\le t}R_i-\sum_iR_i$ for $0\le t<64$, as in [the constant-input description](../constant.md#three-templates-or-at-least-six-successive-shifts). Every lane of an early slot before the radix-eight split has value $d_jS_t$ at exponent $t$ of that lane. The sign bound $64\cdot1024(31+2\cdot10)<q/2$ ensures this equality over the integers.

Consider one logical position of one such E1 cell, before packing. Its underlying extension-field value is the [multilinear partial](../../moving/points.hpp#L88) in the four lane bits and eight slot bits, read at exponent $16i+\ell$ for Boolean lane $\ell$ and fixed $0\le i<128$. Thus $t=\lfloor i/2\rfloor$ is fixed. Every early row of 256 slots contains each residue of the 30-slot period. If the partial is a constant polynomial on an L0 pass, the six radix-eight digits of $d_jS_t$ must all be equal, by evaluation at Boolean points. This forces
$$
 h\mid S_t,\qquad h=37449/\gcd(37449,|d_j|),\qquad
 37449=\sum_{i=0}^5 8^i .
$$
For all allowed digits $h$ is odd and at least 657. At fixed supports and double signs the unit part of $S_t$ has law $2J-31744$ for $J\sim{\rm Binomial}(31744,1/2)$, after absorbing the fixed signs into each independent unit. As $h$ is odd, each offset specifies one class of $J$ modulo $h$. For each of $h=657,1387,1971,4161,12483,37449$, exact integer summation gives
$$
  222\max_{0\le r<h}\sum_{j\equiv r\bmod h}{31744\choose j}<2^{31744}.
$$
This comparison drops the L0 pass after deriving the necessary divisibility condition. It applies separately at each logical position.

For $A$ as above with mass at least $p'$ use unnormalized moments $\langle f\rangle=\mathbb E[1_A f]$ and $\|f\|^2=\langle f^2\rangle$. For one of the eight balanced digits $d$ of one of the four basis components put $z=d^2-43/2$. On the nonconstant polynomial branch, at fixed earlier masks each nontrivial base-field character has bias at most $11/q^4$. Indeed its scalar functional on the extension is nonzero. Average in one variable that occurs. Its coefficient is a nonzero polynomial of degree at most eleven in the other independent extension-field variables. The complete average in the chosen variable vanishes unless this coefficient vanishes. Use the [Fourier mass](../../excess/argument.md#the-digit-spectrum) at most 1200 for $z$ and at most $1200^2$ for $z^2$.

Use the nonnegative functions $42.5-z$ and $z^2$, removing unrelated restrictions before the character comparison. For uniform words the full balanced digit grid has density bound $D_0=201/200$. Its moments are zero and $1513/4$. Let $v$ be the mass inside $A$ where the polynomial is constant. The unrestricted nonconstant branch with the L0 pass has mass at most $1-v$. Thus its contribution to $\langle z\rangle$ is at least $42.5(p'-v)-42.5D_0(1-v)-11\cdot1200/q^4$. Use $z\ge-21.5$ and $|z|\le42.5$ on the constant branch. It follows that
$$
 \langle z\rangle\ge -42.5(D_0-p')-21.5/222-11\cdot1200/q^4,\qquad
 \|z\|^2\le D_0(1513/4)+(42.5)^2/222+11\cdot1200^2/q^4 <20^2.
$$
The packing weights sum to 224, giving norm at most 4480 for one centered cell. This argument does not assume distinct logical positions or different cells are independent.

## Rechecking the weighted margin on a smaller set

Use [the source and weight estimates](../fourth.md#energy-moments-on-g) on $A$. The second-norm bounds survive restriction. For ordinary cells, including the image cells, repeat the fourth-moment mean bound with the threshold $t$ in the table. Its loss is bounded by
$$
 t(D_0-p')+D_0\frac{27(74125360508+1)}{256t^3}+0.001.
$$
Let $z_1$ bound that loss and $z_2$ the early E1 loss above multiplied by 224. Here every image comparison is whole.

| Minimum mass $p'$ | $t$ | $z_1$ | $z_2$ | Lower margin in units of $10^{12}$ |
|---:|---:|---:|---:|---:|
| 0.9999999 | 1470 | 10 | 70 | 3074 |
| 0.94872 | 806 | 61 | 558 | 33 |

For column $j$ take $n$ ordinary cells and eight middle cells as in [the earlier accounting](../fourth.md#coupling-the-price-to-the-input-energy), now adding $h$ early E1 cells. For $(n,h)=(38,3),(38,4),(39,4)$ the counts are respectively 128, 352, 32. Use $m$ image cells and the same band constants $b,l,s,t_0$ for base price, slope, whole spread and whole norm. Taking the lower mean of $W_j$, splitting $W_j=mb+(W_j-mb)$ for the ordinary and early E1 sums, and applying Cauchy to the residual products gives
$$
\begin{aligned}
 \langle W_j(U_j-213500)\rangle\ge{}&
 (4816(n+8+h)-213500)m(bp'-l(1+z_1))\\
 &-mb(nz_1+hz_2)\\
 &-ms(1378+6\cdot563+(n-24)398+4480h)\\
 &-mt_0\cdot8\cdot1057 .
\end{aligned}
$$
The leading coefficient is positive for every column. Sum this formula with the actual placements, allowing negative band totals. [variable.py](variable.py) checks the two rows and the tangent at all 860,161 possible energies. [VariableFee.lean](../pool/modules/VariableFee.lean) proves the tangent on nonnegative rationals. [VariableStrong.estimates](../pool/modules/VariableStrong.lean) proves both conclusions under `Fits`. In that declaration take $T=1_G B$, zero the weights off $G$ and keep the input energies nonnegative. `restricted` uses the second row on $A=G\cap\{B\le1480\}$. The physical mean and moment bounds remain written premises.
