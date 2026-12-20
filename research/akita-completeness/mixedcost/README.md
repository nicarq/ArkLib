# Charging high and low responses together for every fixed request

Keep the honest ideal experiment, the shared setup, every pass and retry rule, and the 73,231-byte schedule of [`residualrank/response.md`](../residualrank/response.md). Fix any admitted root and ordinary query before sampling. All expectations over reached prefixes use the original subprobability. This calculation bounds part of the original response cost. It leaves an explicit residual and makes no claim about other failures.

## What the estimate removes

Use the original pooled price $P$, credit $\beta_0 V$, and multiplier in $D$. For the same prefix cap and multiplier, the result is

$$
 \mathbb E[1_{R_2} D]\le \mathbb E[1_{R_2} D^\circ]+10^{-9}\delta .
$$

Each line removes **both high cells**, any subset of qualifying **individual low channels**, and **every opening that passes the four-coordinate projection** of [`pointcost/projected_slots.md`](../pointcost/projected_slots.md). Use a single line on the whole experiment. The entries below are alternatives. Each uses the same actual tariff, mask reuse and image allowances.

| Minimum active slots $b$ | Guard $\Delta$ | Credit spent $\theta$ | Fee $\delta$ in ppb |
|---:|---:|---:|---:|
| 4 | 0 | 0.80 | 30,014 |
| 4 | 100 | 0.90 | 54,840 |
| 5 | 0 | 0.80 | 1,895 |
| 5 | 100 | 0.90 | 6,574 |
| 5 | 150 | 0.90 | 45,929 |
| 5 | 200 | 1.00 | 40,390 |
| 6 | 0 | 0.80 | 1,483 |
| 8 | 0 | 0.80 | 1,466 |
| T1 only | 0 | 0.80 | 1,464 |

The [larger image-dependent guards](guard.md) give a smaller residual at the same nine fees. At five slots and 80% credit, the $\Delta=0$ comparison absorbs 805 units of remaining deviation on a column with floor-average image energy at most 4,816.

Use [`lowcost/low_charge.md`](../lowcost/low_charge.md) for the physical channels. A structurally zero channel qualifies. Otherwise choose the first L1 low slot with at least $b$ active T0 entries if available, using the root alone. Failing that, choose the first live T1 cell on the channel through row 108, using the fixed input and setup-independent early coins, including the prospective L0 draw, before reading setup. The T1-only row skips L1. Eligibility needs one such cell on that channel. The choice of comparison precedes its marginal exposure. An unused qualifying channel can keep its actual price. The original slot count in [`lowcost/low_charge.md`](../lowcost/low_charge.md) implies that 768 active root rows suffice to cover every low channel at $b=5$. No lower bound on row count is assumed in the table.

### The residual on one proposal

Use the exact band notation $m_i,c_i,s_j,W_j,w_i$ of [`highcost/high.md`](../highcost/high.md). The actual ascending level price is $C$. In column $j$ the middle and high pair energies are $M_j,H_j$. The two low cells have energies $L_{jr}$. Write $U_j$ for the opening, zero if absent. At this prefix take $I$ to be the chosen low channels in the column and $o$ to indicate a chosen projected opening. These choices precede the prospective masks and fresh point. Put

$$
 B_j=M_j+\sum_{r\notin I} L_{jr}+4816|I|+
 (1-o)U_j+4816o+224\,1_{80\le j<272},
 \qquad
 T_j= H_j+\sum_{r\in I}(L_{jr}-4816)+o(U_j-4816).
$$

The binary cap comes first, even when it depends on the opening point. On each pass $s_j+B_j+T_j$ bounds the actual energy. With $w_i(k)=0$ below its positive onset, use

$$
 C_j^\circ=\max_{-14448\le v\le57232,\ v\in\mathbb Z}
 \{C(s_j+B_j+v)-W_j w_i(v+\Delta)\}.
$$

Extend the price constantly outside its table. This range contains every possible $T_j$. The convex lower guide gives $W_j\ge m_i(p_i(\lfloor s_j/m_i\rfloor)-1)>0$ as in [`highcost/high.md`](../highcost/high.md). Thus $B_j\le c_i+\Delta$ implies $C_j^\circ\le\alpha W_j$. More explicitly the guard is

$$
 M_j-9632+\sum_{r\notin I}(L_{jr}-4816)
 +(1-o)(U_j-4816\,1_{j<240})\le\Delta.
$$

Use the actual $C_j^\circ$ without imposing this guard. Form $P^\circ$ with these replacement prices in the original pooled positive part, pass indicator, disabled branch and cap. Form $D^\circ$ with $P^\circ$ and remaining credit $(1-\theta)\beta_0 V$, keeping the original image multiplier. The residual still depends on the carried middle pair, any remaining low and opening terms, the images and the actual pass. The comparison makes no assumption about the frequency of the guard.

At the realized $v=T_j$ the price error is at most $W_j w_i(T_j+\Delta)$. Let $F_j$ be the conditional mean of that last tariff $w_i$ on the raw proposal with zero integrand on failure. Monotonicity and the unit Lipschitz property of the positive part and cap give

$$
  D-D^\circ\le (5\gamma/g)\sum_j W_j (F_j-\theta\beta_0)_+ .
$$

Here $\gamma=200/199$, $g=512\cdot10^9-(3/5)509958579976$, $\beta_0=37/25000$. Charge exceptions at $5\gamma S/g$, $S=512\cdot10^9$. The positive part on the right is **after** the raw mean. Every comparison below works on the original mask law at a prefix, before any proposal acceptance.

## High moments with the support fluctuation included

Use the same $U,R$ as [`highcost/high.md`](../highcost/high.md) for the actual 60 high input cells. Use $c=5/258048$. For a passing scalar $z=x+16y+256d$ with three balanced digits,

$$
 258048d^2\le 5z^2+325312 .
$$

Indeed $|z|\ge\max(0,256|d|-136)$, and checking $-8\le d\le7$ suffices. The two tight magnitudes are two and three. Let $G_0$ be the full weighted rotation Gram matrix in [`powers/argument.md`](../powers/argument.md). Let $m$ denote the signed support vector and $Q=m^T G_0m$. Write

$$
 A=c(Q-\mathbb E_m Q)=Z+J,
 \quad Z=\sum_{i<j}e_{ij}m_i m_j,
 \quad e_{ij}=2c(G_0)_{ij},
 \quad J=c\sum_i(G_0)_{ii}(m_i^2-\mathbb E_m m_i^2).
$$

All centering uses the true colex law. Each block has total input energy $U_b$. A shift $s$ weighs it by $2U_b-u_{b,-s}$, where $u_{b,r}$ is its energy in residue class $r$ modulo four. The expected numbers of selected shifts in the four classes lie in $[7.592397,7.838266]$ by exact colex enumeration. Consequently

$$
 H_j\le h+A,\quad h=565+0.001055 U\le1473,\quad
 a=0.00014 R .
$$

In fact $c\mathbb E Q\le c\cdot54.408U$ and $448\cdot325312/258048\le565$. With $L=\sum_{i<j} e_{ij}^2$, the spectral trace bound in [`pairenergy/spectrum.md`](../pairenergy/spectrum.md) gives $L\le 16a^2$.

### The off-diagonal fourth moment

A block uses the first $2^{98}$ colex supports of size 31. For any $d\le6$ sites joint inclusion has probability at most $0.246^d$. The exchange argument of [`powers/argument.md`](../powers/argument.md) extends to six sites. The first $d$ positions maximize inclusion. For a colex layer of all $k$-subsets of the first $n$ positions together with a forced set, check every required site outside these $n$ positions for membership in the forced set. If all occur and $t$ required sites remain inside, the layer contributes $\binom{n-t}{k-t}$ favorable choices, zero for $k<t$. A full uniform support in one block also satisfies this upper bound.

Make $E$ the symmetric matrix with off-diagonal entries $e_{ij}$ and zero diagonal. Simultaneously shifting all 30 blocks by four shifts, with wrap signs, preserves $E$. The output weights have period four. Thus the row loads $r_i=\sum_j e_{ij}^2$ repeat in orbits of size 32, and $r_i\le 2L/32$. The 64-site shift is orthogonal and squares to $-I$. It commutes with $E$. In each real eigenspace, a unit vector and its image are orthogonal and the complement remains invariant. Hence each eigenvalue has even multiplicity, so

$$
 \operatorname{tr}(E^4)\le \tfrac12\operatorname{tr}(E^2)^2=2L^2,\qquad
 \operatorname{tr}(|E|^4)\le4L^2
$$

where $|E|$ denotes entrywise absolute value.

An undirected four-cycle contributes a product unchanged by the simultaneous four-site shift. Replace its inclusion probability by its average over 32 such shifts. At least 24 shifts put all four vertices below 121 within their respective blocks. Indeed each vertex misses at most two times. On these shifts retain only colex layers with $n\ge121$. If $d$ vertices lie in a block, inclusion there is at least $b_d=2^{-98}\sum_{n\ge121}\binom{n-d}{k-d}$. Over all partitions of four, $256\prod b_d\ge0.8$. Thus the averaged inclusion probability multiplied by 256 lies in $[0.6,z_4]$, where $z_d=256(0.246)^d$.

Write $B=\sum e_{ij}^4$ over undirected edges and $P$ for the sum of products of squared weights over unordered adjacent edge pairs. Then $B+P=\sum_i r_i^2/2\le L^2/16$. For the sum $T$ of signed products on undirected four-cycles, $8T=\operatorname{tr}(E^4)-2B-4P$. The absolute products have the same identity with $|E|$. The ordered fourth-power expansion has one repeated edge, two doubled edges, or a cycle. Use the midpoint of $[0.6,z_4]$ on signed cycles and its half-width on absolute cycles. Since disjoint doubled edges have weight sum $(L^2-B)/2-P$, this gives

$$
 256\mathbb E Z^4\le
 (12 z_4-3\cdot0.6)L^2+(z_2-9 z_4) B+
 (6z_3-18z_4)P.
$$

The coefficient after using $B+P\le L^2/16$ is at most $9.891137357568<1.774^4$. Hence $\|Z\|_4\le1.774a$ and $\mathbb E Z^2\le a^2$. When one designated block is uniform, we only need $\|Z\|_4\le2a$ from the earlier four-edge calculation. That estimate requires only the inclusion upper bounds.

### A sixth moment for the enlarged comparison

Given supports, put $L_m=\sum_{e\text{ selected}}e^2$ using the edge weights. Then $\mathbb E_{\rm signs} Z^6\le755 L_m^3$. In the expansion replace coefficients by absolute values and signs by independent standard Gaussians. All surviving terms increase. Diagonalizing this zero-diagonal quadratic gives $\sum \lambda_i(g_i^2-1)$ with $2\sum\lambda_i^2=L_m$. The cumulants of order $r\ge2$ are $2^{r-1}(r-1)!\sum \lambda_i^r$. Bound absolute power sums by $(\sum\lambda_i^2)^{r/2}$. The sixth centered moment is $\kappa_6+15\kappa_4\kappa_2+10\kappa_3^2+15\kappa_2^3$, yielding 755 after normalization.

For a triple of edges with $d$ distinct vertices use $4^{-d}$. The first edge costs $L/16$. With at most $v$ previous vertices, the total edge weight squared touching those vertices is at most $vL/16$. All other edges add two vertices. Thus the next factor costs at most $L(1/16+15v/256)$, first for $v=2$ then $v=4$. This uses joint inclusion, without conditioning on the earlier edges. In either support law $755\mathbb E L_m^3\le10310.46875 a^6\le(5a)^6$.

### The diagonal and the combined high form

Under a uniform support a single class count $N$ has masses $\binom{32}j\binom{96}{31-j}/\binom{128}{31}$. Multiply moments about $31/4$ by the colex density $\binom{128}{31}/2^{98}$. This bounds both laws. The second moment is below 7, the fourth norm below 3.1, and the sixth norm below 3.6. The actual class centers differ by less than 0.16. By the triangle inequality across the four classes, a block centered under its own law has variance at most $7 c^2 U_b^2$ and fourth moment at most $147 c^4 U_b^4$. Use the variance-minimizing center for the former. Independence across blocks gives fourth moment at most $147 c^4(\sum U_b^2)^2$. If one support law was enlarged, add a shift at most $0.16c\cdot28672$. Since $U_b\le28672$ and $\sum U_b\le60\cdot14336$, in both laws $\|J\|_4\le11$ and $\|J\|_6\le64$.

On the original law $\mathbb E A=0$, $\mathbb E A^2\le a^2+121$ by orthogonality given supports, and $\mathbb E A^4\le(1.774a+11)^4$. On either law define

$$
 T_0(a)=1,\quad T_1(a)=a+11,\quad
 T_2(a)=(2a+11)^2,\quad T_3(a)=(5a+64)^3 .
$$

Then $\|A^u\|_2\le T_u(a)$ for $0\le u\le3$.

## The low channel with one mask block left free

Use one selected L1 or T1 source on one low channel. Keep the shared masks, including that block, in the high form $A$. For a raw low energy minus 4816 write $X$, using the residue extension of [`lowcost/low_charge.md`](../lowcost/low_charge.md) across stops. Let $m_r$ be its comparison moment for independent balanced digits. In particular

$$
 m_1=0,\quad m_2=157352,\quad m_4=74125360508 .
$$

We need $\mathbb E_m X^r A^u$ at
$(r,u)=(1,0),(1,1),(2,0),(1,3),(2,2),(3,1),(4,0)$.
For each pair there is a nonnegative prefix variable $e_{ru}$ satisfying

$$
 |\mathbb E_m X^r A^u - m_r\mathbb E_m A^u|
 \le e_{ru} T_u(a),\qquad
 \|1_{G_*} e_{ru}\|_2\le b_{ru}.
$$

Here $G_*$ is the reached L2 prefix event satisfying all required T1 local projections in [`shifts/argument.md`](../shifts/argument.md). The selected joint exceptional mass is at most $(251/250)218\cdot2^{-289}$. The arrays $b_{ru}$ are printed as channel errors in [check.log](check.log). No independence of the low and high inputs or of two low channels is required.

### A polynomial projection of a single character

In one Fourier term of $X^r$, freeze all masks except the block on the chosen channel. Its character is a phase of modulus one times $\chi_x(m)$, where $m$ now denotes just this block and $x$ its logical source. The phase can depend on the whole prefix. The other factor $A^u$ is a real polynomial of degree at most $2u$ in $m$, since the support indicator is $m_i^2$.

Use the comparison law $\nu$ of all uniform weight-31 signed supports in 128 positions, and the true law $\mu$ of the colex prefix. Let $\phi_i$ be a real orthonormal basis under $\nu$ for the restrictions of these polynomials. Using $m_i^3=m_i$, the dimension is at most

$$
 d_u=\sum_{i=0}^{2u}\binom{128}i
       \sum_{j=0}^{\lfloor(2u-i)/2\rfloor}\binom{128-i}j .
$$

For a pure parity character average $A^u$ over signs first. The support polynomial then has degree at most $u$, with dimension at most $\binom{128}u$. Indeed on a fixed weight-31 support a monomial of smaller degree $j$ is the sum of all its degree-$u$ extensions divided by $\binom{31-j}{u-j}$. Sign averaging contracts the comparison second norm.

Put $K(m,m')=\sum_i\phi_i(m)\phi_i(m')$. Its diagonal is constant by transitivity under coordinate permutations and sign flips, which preserve the law and polynomial space. Thus $|K|\le d$ for the applicable dimension bound $d$, and $\mathbb E_{\nu^2}|K|^2\le d$ by orthogonality. If $\eta=\binom{128}{31}/2^{98}$, the product density is at most $\eta^2$, so $\mathbb E_{\mu^2}|K|\le\min(d,\eta\sqrt d)$.

For a polynomial $f$ in this space Cauchy gives

$$
 |\mathbb E_\mu \chi_x f|\le
 \|f\|_{2,\nu} J_x,\qquad
 J_x^2=\sum_i |\mathbb E_\mu\chi_x\phi_i|^2 .
$$

The comparison norm uses the uniform block while the left side uses the actual colex block. Average the other masks by Cauchy after discarding the unit phase. The resulting factor for $f=A^u$ is at most $T_u(a)$. This order permits arbitrary prefix-dependent coefficients in $f$.

### Cost of the projection over the original prefix law

Use the same classification by minimum 2-adic valuation $v$ and number $k$ of attaining sites as [`lowcost/low_charge.md`](../lowcost/low_charge.md). On the full digit grid the squared-character calculation charges the collision probability $p$ of two colex masks for this input label. Expanding $J_x^2$ inserts the kernel $K$ in exactly that calculation. On a live T1 cell, discard other restrictions from the nonnegative square before using its own grid comparison. On L1 use the nonconstant input-character bias $\epsilon_b$ proved below. The raw upper bounds on the squared projection are

$$
 \begin{aligned}
  \mathrm{T1}:\ & (2^{32}/q)^{1024} d p,\\
  \mathrm{L1}:\ & d p+\epsilon_b\min(d,\eta\sqrt d).
 \end{aligned}
$$

For L1, the collision terms use $|K|\le d$ and the others use the mean-absolute kernel bound. For T1, the marginal uniform comparison on one chosen live cell suffices. The choice of the L1 branch uses the fixed root. Otherwise the T1 cell may depend on the earlier setup-independent coins, which can be frozen for its local comparison.

Now sum by the norm triangle inequality. Use the nonnegative Fourier masses $c_{r,v,k}$ in [`lowcost/tailsingle.py:absolute`](../lowcost/tailsingle.py) and the weighted square-root collision bound $l_{v,k}$ in [`lowcost/binary_low.py:loss`](../lowcost/binary_low.py). Both are the same finite comparisons used in [`lowcost/low_charge.md`](../lowcost/low_charge.md). Set $d=d_u$ except at $v=3$, where $d=\binom{128}u$. Including early first-passing selection, the larger of the following two quantities suffices for $b_{ru}$.

$$
 \begin{aligned}
 &\sqrt{(251/250)(2^{32}/q)^{1024}}
       \sum_{v,k} c_{r,v,k}\sqrt d\,l_{v,k},\\
 &\sqrt{251/250}\sum_{v,k} c_{r,v,k}
   \left(\sqrt d\,l_{v,k}+
            \sqrt{\epsilon_b\min(d,\eta\sqrt d)}\right).
 \end{aligned}
$$

For the T1-only row use the first line. Taking the maximum works because the root determines which branch is offered for each physical channel, and all offers of a given branch have the same bound. The zero comparison contributes no error.

### Improving the L1 slot bias

Use the exact top-plane and lane geometry in [`lowcost/activity.md`](../lowcost/activity.md). For the pure parity case keep its separate two-slot bound $\rho\,\mathrm{collision}(121)$ with $\rho=(2^{32}/q)^{512}$. For all other frequencies normalize a lane as in that note. The absolute cosine at a shift is $|\cos(\pi a/q')|$ for $q'=2,4,8$. Given setup, average the product over one colex support after integrating its signs. Call this nonnegative function $F$. Retain $b$ active slots with distinct masks. Hölder reduces the product to a common upper bound on each marginal $\mathbb E F^b$. Each such moment pays the digit density $\rho$ before any further comparison.

Inside one colex layer drop forced factors and use Jensen across layers for the $b$th power. Take $b$ independent copies of the free $k$-subset of $n$ sites in this algebraic expansion. At a site selected $r$ times use the following upper moments for the cosine factors.

* On 105 lower sites use $a_r$, the uniform average of the $r$th power on the $q'$-grid.
* On 16 top sites use $b_r$, the largest average of the $r$th power over $a,a+v,a+2v,a+3v$ modulo $q'$ with $v\ne0$. The other seven sites get one.

Indeed trim the filter until its first tap is nonzero modulo $q'$. Integrate first the taps starting in the 16-position top interval, in order from its beginning. Each subsequent start avoids the earlier sites since the span is at most seven. Given the lower digits and the other lanes, each top digit is uniform on four consecutive values. With no top, designate a lower interval and average its eight values in two groups. The remaining 105 forms on the lower grid avoid that interval, and the first odd tap gives a triangular unit minor modulo two. Their joint uniformity holds modulo $q'$ as well. The bounds therefore multiply even when the same shift appears in several copies. [slots.py](slots.py) uses $(1000,924,708,383,0,383,708,924)/1000$ as upper cosines and checks them against the archived outward bounds.

For a layer with $n\ge23$, use $n-23$ lower, 16 top and seven unit profiles. This is conservative since $a_r\le b_r\le1$ termwise. Use 1 for a smaller layer. For each of the $n$ profiles $f$ put $B_f(t)=\sum_{r=0}^b\binom br f_r t^r$. Assign independent binary column patterns on the $b$ copies, giving a pattern of weight $r$ probability $f_r t^r/B_f(t)$. Then the price for that layer is

$$
 \frac{\prod_f B_f(t)}{t^{kb}\binom nk^b}
 \Pr[\text{every row of the pattern array has weight } k].
$$

For the next row, condition on the full patterns of the first $i$ rows. Columns remain independent. A column with $w$ ones so far has next-bit probability

$$
 p=\frac{\sum_{j=0}^{b-i-1}\binom{b-i-1}j f_{w+1+j}t^{1+j}}
          {\sum_{j=0}^{b-i}\binom{b-i}j f_{w+j}t^j}.
$$

Take $z$ to be a lower bound on $p(1-p)$ for all profiles and $0\le w\le i$. The absolute characteristic function of the row count is bounded by $(1-2z+2z\cos\theta)^{\lfloor n/2\rfloor}$. Fourier inversion bounds every atom by its constant coefficient. For $m=\lfloor n/2\rfloor$ that coefficient is $\sum_j\binom m{2j}\binom{2j}j z^{2j}(1-2z)^{m-2j}$. Multiply these conditional bounds through all rows. Minimize the resulting valid prices over the finite list of positive rational $t$ in [slots.py](slots.py), cap by one and average with the exact colex layer masses. At four active slots this reduces the nonconstant character ceiling including density and parity to less than $2^{-56.96}$. No joint law of different slots is assumed.

## Pricing the fourth moment on the actual ascending tariff

Take $v=620000$. Let $g(y)=(\max(0,y)^2-v)_+^2$. It is increasing and convex on the real line. Put

$$
 R_i(h)=\max_{k\le57232+\Delta,\,w_i(k)>0}
 \frac{w_i(k)/\beta_0}{((k-h-\Delta)^2-v)^2}.
$$

Every positive tariff has $k\ge3173$, so $k-h-\Delta>\sqrt v$ throughout these comparisons. For a projected opening take $O=U_j-4816$. Otherwise take $O=0$. From [`shortspan/openings.md`](../shortspan/openings.md), the projected case satisfies $|\mathbb E O|\le0.001$, $\mathbb E O^2\le n=157353$, $\mathbb E O^4\le3n^2$, $|\mathbb E O^3|\le2n\cdot397$. Use $n=0$ in the two bands without openings. In either opening band the same bounds with $n=157353$ cover the absent case as well.

For a retained or structurally zero low channel set $X_r=0$ in this estimate. Otherwise use its extended centered low energy. Then on a pass $T_j\le h+A+X_1+X_2+O$. Apply the tariff only on the pass and Jensen at the midpoint of the two arguments $A+2X_r+O$. This gives

$$
 F_j\le\frac{\beta_0 R_i(h)}2
     \sum_{r=1}^2 \mathbb E_m [((A+2 X_r+O)^2-v)^2].
$$

Only this last expression uses a polynomial on the whole real line. The Jensen step uses the increasing convex function $g$. Expectations in this formula include the independent prospective point before any acceptance test. Averaging the two separate channel bounds requires no simultaneous uniformity.

### Combining the moments

For each active comparison write $E_{ru}=e_{ru} T_u(a)$, with channel subscripts suppressed, and let

$$
 \begin{aligned}
 t&=a^2+121,\qquad s=4m_2+t,\qquad d=4(E_{11}+E_{20}),\qquad l=2E_{10},\\
 f&=16m_4+24m_2t+(1.774a+11)^4+
   \sum_{r=1}^4 2^r\binom4r E_{r,4-r}.
 \end{aligned}
$$

An upper bound for each polynomial expectation above is

$$
 \begin{aligned}
 B_i(a,e)={}& f+v^2-2v s+2v d\\
 &+1_{i<2}\big[0.000005 f+10^6+
      6n(s+d)-2vn+3n^2+(8n\cdot397+0.004v)l\big].
 \end{aligned}
$$

In the fourth-power expansion use $\mathbb E A=0$ for the $m_3$ term. In the second-power expansion the comparison value uses the actual $\mathbb E A^2$. Combine it with the raw fourth before replacing it by $t$, since $24m_2-2v>0$. The second-power error is bounded by $d$ and the absolute first moment in the sense $|\mathbb E(A+2X)|$ is at most $l$. For the opening contribution $6\mathbb E(A+2X)^2\mathbb E O^2-2v\mathbb E O^2$ first replace the second moment of the mask expression by $s+d$, then use $6(s+d)-2v>0$. Bound the cubic term by $0.004|y|^3\le0.000005 y^4+10^6$ pointwise. These inequalities give $B_i$.

When $X=0$ the same formula with zero errors still covers the price. Indeed $16m_4-8v m_2\ge0$, the coefficient $24m_2-2v$ is positive, and $6\cdot4m_2-2v\ge0$. These cover dropping the negative second-moment terms on this branch. Each $B_i$ has nonnegative coefficients as a polynomial in $a$ and the seven errors.

## Integrating without independence

For the high input terms use the universal source counts $(25,8,28,110)$ in [`highcost/high.md`](../highcost/high.md). These bound unrestricted cells, L1 high cells, live T1 cells, and slots per L1 column. For any event of mass $p$ use that note's one-cell event means $u_h(p),r_h(p),u_t(p),r_t(p)$. Then

$$
 \begin{aligned}
 \bar a(p)&=0.00014(25\cdot103000+8r_h(p)+28r_t(p)),\\
 \bar h(p)&=\min(1473,565+0.001055(25\cdot14336+8u_h(p)+28u_t(p))).
 \end{aligned}
$$

The same arguments apply on a unit interval after padding $a=0$, $h=565$ outside $G_*$. Each reached moment of a nonnegative source contribution extends by zero. The caps remain $a\le0.00014\cdot60\cdot103000$ and $h\le1473$.

For each $e_{ru}$ clip at $2^{30}b_{ru}$ and charge all clipped prefixes at the deterministic cap for $D$. The probability cost is at most $512\cdot2\cdot7\cdot2^{-60}$ by the second norms. For the remaining law the decreasing error quantiles at rank $p$ are bounded by $b_{ru}\min(2^{30},p^{-1/2})$. Use the left endpoint of each probability interval and the cap on the first interval.

The positive part of $R_i(h) B_i(a,e)-\theta$ is separately increasing and convex in every argument and has increasing differences for each pair. For $R_i$ this follows since each candidate $( (k-h-\Delta)^2-v)^{-2}$ is increasing and convex here. For $B_i$ use nonnegative coefficients. Products of these factors have increasing differences, preserved by the positive part because both arguments increase the value. Thus sorting all the variables together in decreasing order can only raise the total. For a finite rational law, replacing two incomparable observations by coordinatewise minimum and maximum increases the sum weakly by repeated increasing differences. Sorting can be achieved by applying a fixed adjacent sorting network to each coordinate simultaneously. This also applies when some variables are tied.

The upper means for $a,h$ are not pointwise quantiles. Use the construction in [`jointcost/README.md`](../jointcost/README.md) on the 481-point grid of [`highcost/high.py`](../highcost/high.py). Start with the deterministic cap on mass $2^{-60}$. On each subsequent interval $(q,p]$, add enough nonnegative mass for the integral through $p$ to be at least $p\bar a(q)$ or $p\bar h(q)$, respectively. Round heights upward to multiples of $10^{-6}$ and sort them in decreasing order, raising the lower endpoint for $h$ to 565 if necessary. This dominates the true decreasing integrals on every initial segment. Indeed through any $q\le t\le p$ the sorted upper mean is at least its mean through $p$, while the true upper mean is at most its own bound through $q$.

Replace each sorted list separately. A nonnegative supporting slope in that coordinate, evaluated along the original sorted list, decreases with rank by convexity and increasing differences. Summation by parts transfers its weighted sum under the initial-segment inequalities. This proves the increase under each replacement. The error quantiles can then be raised pointwise. The same reasoning applies separately to both low channels after applying convexity of the positive part to their average.

Finally [check.py](check.py) scans all upward jumps of the exact tariff. It rounds the reciprocals of $R_i$ downward to integers at ten knots in $h$ and interpolates the upper values of $R_i$ by chords. It rounds $B_i$ upward to integers and each resulting product upward to multiples of $10^{-10}$. Write $J_i$ for the integral of the positive part of that product minus $\theta$. With column counts $N_i$ and $m_i$ cells per column, the reported fee is

$$
 \delta=\left\lceil 10^9\frac{5\gamma}{g}\left[
 S\big((251/250)218\cdot2^{-289}+512\cdot14\cdot2^{-60}\big)
 +\beta_0\sum_i N_i m_i p_i(14336) J_i
 \right]\right\rceil .
$$

For the $b=5$, $\theta=0.8$, $\Delta=0$ line, insertion into [`interiors/price.md`](../interiors/price.md) gives

$$
 \Pr[H_3]\le 0.003901721+\mathcal L_{20}+\Delta_{104}+\mathbb E[1_{R_2}D^\circ].
$$

That leaves 98,279 ppb for the **sum** of the three unresolved terms under the 0.004 diagnostic. The table is a bound on the price of removing the indicated terms. Whether the remaining costs fit is open. The [larger guards](guard.md) allow $D^+$ in this inequality at the same fee.

## Replay and scope

Run `bash run.sh` in this directory. It rebuilds the original tariffs from the local archive, checks the digest, and compares all three arithmetic logs byte for byte. [controls.py](controls.py) checks the rotation and fourth-power identities, exact tilted pattern laws in small cases, all physical placements, the scalar inequality on every balanced triple, every high-list prefix, all four price tables by a reverse scan and every displayed fee through a reverse integration. The controls reject a one-unit decrease of the scalar intercept and a relative decrease of $10^{-6}$ in each checked knot bound. The moment-to-price argument above is written mathematics. These files do not constitute a Lean formalization, an end-to-end test of the prover or a proof for later folds.
