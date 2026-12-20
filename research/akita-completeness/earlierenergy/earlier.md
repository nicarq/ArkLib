# Energy of the 34 earlier cells in a high pair

Use the [four-shift signed input](../middlecost/openings.md) with all-zero ordinary query and the same corrected 73,231-byte direct fp32 experiment. The signs, the 60 columns and the four monomials in each active root entry are fixed before setup. All references of the form highcost/high.md below name the research tree at the path RESEARCH in [middle_grid.py](middle_grid.py).

At physical column $j$ set $v=171(j-2)\bmod512$. This note counts $v+512k$ for $0\le k<32$ and $k=58,59$. It omits the 26 cells of blocks 16 through 28. For any reached event $A$ contained in the [good T1 rank branch](../middlecost/openings.md#exact-input) and of mass $p>0$ define
$$
 a_A=(171/10^6)\mathbb E[R\mid A],\qquad
 h_A=296+(1465/10^6)\mathbb E[U\mid A]
$$
using just those 34 cells and the definitions of pairenergy/spectrum.md. The test of $A$ can use the full reached prefix. For the two or fewer T1 cells we use marginal uniformity for live rows through 108, with zero cells allowed. The good rank restriction already used by the 26-cell comparison suffices.

[The rational table](table.tsv) bounds these two quantities on the 481 masses of highcost/high.md. The entries below also cover every physical column. To add the other 26 cells, add their bounds for $(171/10^6)\mathbb E[R\mid A]$ and $(1465/10^6)\mathbb E[U\mid A]$. Count 296 only once.

| $p$ | $a_A$ at most | $h_A$ at most | One middle $R$ | One middle $U$ |
|---:|---:|---:|---:|---:|
| $10^{-4}$ | 173.752758 | 586.524150 | 40,994 | 7,761 |
| $10^{-6}$ | 194.407848 | 602.819345 | 49,463 | 8,319 |
| $10^{-8}$ | 216.856044 | 619.293270 | 58,167 | 8,861 |

This bounds conditional averages. It does not bound the pointwise high response or the total rejection probability.

## Removing the event before each comparison

Use a prospective draw per earlier level as in carry/argument.md. Selection multiplies an upper bound on a nonnegative moment by $T=251/250$. Keep an L0 pass where needed. For one orientation of the common image $V$, enlarge the 2,048 words to the centered 32-bit grid with density $\rho=(2^{32}/q)^{2048}$, $q=2^{32}-99$. Here $T\rho\le D=201/200$. A marginal comparison in this note pays at most this factor once. Neither orientation is resampled in the actual experiment.

For a nonnegative $X$ with unnormalized reached moment $M_s$, use $\mathbb E[X\mid A]\le(M_s/p)^{1/s}$. For an exponential moment $M(t)$ use $\mathbb E[X\mid A]\le t^{-1}\log(M(t)/p)$. Always remove the event and any other unnecessary tests on a nonnegative expression before a Fourier expansion. For a single cell with physical input $x$, write
$$
 U=\sum_i x_i^2,\qquad R^2=\frac1{64}\sum_{z} |x(z)|^4.
$$
Here $z$ ranges over the 64 odd powers of $e^{2\pi i/256}$ in the upper half-plane. The packed input is $x=P y$ as in law/prefix.hpp, so $U=\sum_i w_i y_i^2$ with $w_i=2-1_{4\mid i}$. Parseval gives $R\le8U$ and $R^2\le U\max_z |x(z)|^2$. The general caps are 14,336 and 103,000 by highcost/high.md. Use the triangle inequality for $R$ to add cells.

## The repeated T0 image

At an L1 column $c$, the 44 T0 slots have row addresses $256r+c=16768+11i+u$ with $0\le i<1024,\ 0\le u<11$. Each address uses a different mask row. Each $u$ occurs four times. Its two multiplicities $m_{+,u},m_{-,u}$ count copies of $V$ and $-V$. At least six of the eleven $u$ have both signs, by enumeration of the fixed signs in [the layout check](middle_grid.py).

One 128-site L1 cell reads eight consecutive times in each of 16 stride-16 lanes. For a character of its integer response modulo 256 let $k_i$ be the frequency at each of the $n>0$ nonconstant positions. Write $r_*$ for the largest number of these positions in any one lane. At each mask shift $b$ in slot $(\sigma,u)$ let $L_b$ be the signed sum of the tapped digits with coefficients $k_i$. Negacyclic signs are fixed for this calculation. Conditional on the tape and supports, averaging the independent signs gives factors $\cos(\pi L_b/128)$. Bound every other row by one. Use the colex support inequality of powers/argument.md on each copy. The resulting bound at a slot is
$$
 \exp\left(-m_{\sigma,u}\sum_b p_b(1-|\cos(\pi L_b/128)|)\right)
$$
where $p_b=.245$ on positions 0 through 120, $.190$ on 121 through 125 and zero elsewhere.

A slot consists of eight consecutive planes of 256 digits. At most one is a top radix-eight plane. Its 16-position interval in any lane can affect at most 23 shifts of the eight taps, common across lanes. Omit these shifts. Three of the eleven slots have no top plane because $(8u\bmod11)\le2$. Thus each slot keeps weight $\sum_b p_b/.245$ at least 101, or 124 for these three slots. The combined lower bound is $11\cdot101+3\cdot23=1180$. At least $6\cdot101=606$ units come from slots with both signs.

Use Cauchy between orientations before the two marginal grid comparisons. For one orientation, all the remaining lower digits are independent. Each digit occurs in at most $r_*$ retained forms across every slot. In fact it belongs to one slot and one lane, and each active time there determines at most one shift using it. For nonnegative factors depending on independent variables with each variable in at most $r_*$ factors,
$$
 \mathbb E\prod_b f_b\le\prod_b(\mathbb E f_b^{r_*})^{1/r_*}.
$$
To see this integrate one variable at a time and apply Hölder to its factors, adding ones if needed. The same exponent at each integration leaves the stated powers. The $m$ identical copies have already been combined before this step. With the earlier Cauchy, the exponent inside each comparison is $2r_*$, and the outside power is $1/(2r_*)$.

## A one-position bound for a carried middle character

The middle digit on a prospective response $z$ is
$$
 y(z)=\left(\left\lfloor(z+8)/16\right\rfloor+8\right)\bmod16-8.
$$
It agrees on passes and is defined on failures. Each function of this digit is constant on blocks of 16 consecutive residues, hence has no Fourier mass at nonzero multiples of 16. It suffices to use $k=1,\ldots,127$ with $16\nmid k$ and the paired negative frequencies.

For a shift at rate $.245$, use $1-|\cos v|\ge \sin^2(v)/2$ in the preceding bound. At the smaller rate use Jensen with power $.190/.245$. For multiplicity $m$ the resulting function at full rate is
$$
 f_{m,r_*}(s)=\exp\left(\frac{.245\,m r_*}{2}
             \left(\cos(2\pi s/128)-1\right)\right).
$$
Its Fourier weights $a_j$ on $\mathbb Z/128$ are nonnegative and sum to one. Expand the exponential in the two characters of frequencies $\pm1$ to see nonnegativity. A single independent lower digit at frequency $l$ has absolute transform
$$
 d(l)=\left|\frac{\sin(8\pi l/128)}{8\sin(\pi l/128)}\right|,\qquad d(0)=1
$$
with arguments modulo 128. All taps at a fixed shift read distinct digits. Taking absolute values and applying Hölder in the $a_j$ measure gives
$$
 \mathbb E f_{m,r_*}(L_b)
 \le \sum_j a_j\prod_{i=1}^n d(jk_i)
 \le \prod_{i=1}^n F_m(k_i)^{1/n},\qquad
 F_m(k)=\sum_j a_j d(jk)^n.
$$
Use $F_0=1$. These functions depend on $n,r_*$. Set
$$
 C(k)=\max(F_1 F_3,F_2^2)(k),\qquad J(k)=\max(C(k),F_4(k)),
 \qquad
 b_{n,r_*}(k)=\left(\frac{574J(k)+606C(k)}{1180}\right)^{1180/(2r_* n)} .
$$
A split slot costs at most $C$, every slot at most $J$. All factors are at most one. Use the retained weights above, then weighted arithmetic-geometric mean. Every nonconstant raw character has absolute expectation at most
$$
 \rho\prod_{i=1}^n b_{n,r_*}(k_i).
 \tag{1}
$$
This preserves the same images and the same row masks in every read.

## Exponential moments for the middle cell

For $g_w(z)=\exp(t w y(z)^2)$ put $a_w=\widehat g_w(0)$ and
$$
 u_w(n,r_*)=\sum_{1\le k<128,\ 16\nmid k}2|\widehat g_w(k)| b_{n,r_*}(k).
$$
The digit transform used by energy_coeff is the length-16 transform multiplied in magnitude by
$\left|\sin(\pi k/16)/(16\sin(\pi k/256))\right|$.
For $l$ lanes define
$$
 N(l,r,i)=[z^i]\left(\sum_{b=0}^r\binom8b z^b\right)^l,
 \quad N_{n,r,i}=N(4,r,i)N(12,r,n-i)-N(4,r-1,i)N(12,r-1,n-i).
$$
There are four weight-one lanes and twelve weight-two lanes. With $r=r_*$ the latter count fixes exactly the largest lane occupancy. Equation (1) gives the reached exponential moment upper bound $D M_U(t)$ with
$$
 M_U(t)=a_1^{32}a_2^{96}
 +\sum_{n,r,i} N_{n,r,i}\,a_1^{32-i} a_2^{96-n+i} u_1^i u_2^{n-i},
$$
where the sum uses $1\le n\le128,\ \lceil n/16\rceil\le r\le\min(n,8)$ and the feasible $i$.

For a root $z$ and one of 16 directions $\theta=2\pi a/16$, let $\beta_i$ be the projection of the packed logical basis vector on that direction at $z$. The packing gives $\sum_i\beta_i^2=112$. Indeed the packed rows are orthogonal with squared lengths one or two. Rows 64 apart have equal lengths and squared projections summing to one before the length factor. [The direction check](middle_grid.py) verifies $\sum_i|\beta_i|\le.87\cdot128$.

For one logical site let $g(z')=\exp(t\beta_i y(z'))$. Its constant Fourier coefficient satisfies
$$
 \widehat g(0)\le\exp(-t\beta_i/2+85 t^2\beta_i^2/8)
$$
since a centered uniform digit is a sum of four fair signs with magnitudes $1/2,1,2,4$. The paired nonconstant ratio satisfies
$$
 \frac{2|\widehat g(k)|}{\widehat g(0)}
 \le\frac{t|\beta_i|}{16\sin(\pi k/256)} .
$$
Indeed put $x=t\beta_i/2,\ \phi=\pi k/16$. For the unreplicated length-16 exponential its geometric sum gives ratio before pairing $|\sinh x|/\sqrt{\sinh^2 x+\sin^2\phi}$. Multiplying by $|\sin\phi|$ bounds that numerator ratio by $\tanh|x|\le |x|$. Include the replication and pairing.

Write $N_{n,r}=\sum_i N_{n,r,i}$. Summing $\prod_{i\in I}|\beta_i|$ over supports of size $n$ with largest lane occupancy $r$ costs at most
$$
 H_{n,r}=\min\left(\binom{128}n .87^n,\quad
       \sqrt{N_{n,r}\binom{128}n(7/8)^n}\right)
$$
by the elementary symmetric mean inequality first on $|\beta_i|$, then on $\beta_i^2$ with Cauchy. Thus the sum over all 1,024 directional exponential moments is at most $D M_R(t)$, where
$$
 \begin{aligned}
 M_R(t)&=\left(\sum_{z,\theta}
 \exp(-t\sum_i\beta_i/2+112\cdot85t^2/8)\right)
 \left(1+\sum_{n,r} H_{n,r}
 \left(t\sum_{1\le k<128,\ 16\nmid k}\frac{b_{n,r}(k)}{16\sin(\pi k/256)}\right)^n\right).
 \end{aligned}
$$

Put $B_*=\max_z |x(z)|^2$, $c=.9807\le\cos(\pi/16)$. The sum of the opposite directions nearest a maximizing projection is at least $2\cosh(tc\sqrt{B_*})$. This function is convex in $B_*$ by its power series. Restrict to $A$, apply Jensen, then use $2\cosh y\ge e^y$. The middle bounds are therefore
$$
 u=\min_t\frac{\log(D M_U(t)/p)}t,\qquad
 \mathbb E[R\mid A]\le\sqrt{u}\min_t\frac{\log(D M_R(t)/p)}{tc}.
$$
The last step uses $R\le\sqrt{U B_*}$ and Cauchy. Apply the deterministic caps as well.

## The eight low L1 cells

For a nonconstant character of the low digit modulo 16 apply the same orientation split and use the first 121 shifts. Normalize the label by its common power of two as in lowcost/activity.md. Outside pure parity the cosine arguments are $\pi a/2^d$, $1\le d\le3$. A lane containing an odd normalized coefficient gives a unit triangular minor for the consecutive shifts 0 through 120. In detail choose the first odd tap in the time order, reversing the orientation if needed. Modulo two only that and later taps contribute. Its 121 translates and the following seven taps fit into 128 positions after a cyclic change of origin. Delete the shifts using a top plane and the corresponding pivot columns. Thus the at least 98 remaining forms are uniform jointly on the lower grid, also modulo $2^d$ by the odd determinant. Other slots of the same orientation use disjoint lower digits.

For multiplicity four the per-form expectation after the Cauchy split satisfies
$$
 \max_{d=1,2,3} 2^{-d}\sum_a
 \exp\{-1.96(1-|\cos(\pi a/2^d)|)\}<3/5.
$$
For $m\le4$ use Jensen with power $m/4$. Summing multiplicities before taking the outer square root gives
$\rho(3/5)^{98\cdot44/8}\le\rho\,2^{-390}$.

For pure parity apply the squared-support comparison of lowcost/low_charge.md. On the grid every parity slot of an orientation is independent, including the top plane by shortspan/openings.md. For one slot the squared average over the supports requires a support difference in the ideal $(Y+1)^{121}$ by the span-seven filter. Each fixed support has at most $2^7$ partners among $2^{98}$. After Cauchy, any positive multiplicity costs at most this second moment since the modulus is at most one. At least eleven distinct signed slots occur. The result is at most $\rho(2^{-91})^{11/2}$. Thus $\epsilon=2^{-390}$ suffices after removing $\rho$.

Let $u_s,r_s$ be the independent uniform reference moment of order $s$ for $U$, and the one-cell Gaussian upper moment for $R$ from highcost/high.md, respectively. The normalized Fourier masses of a balanced low digit and its square are at most 16 and 64. For the first use $1/2+\sum_{k=1}^{15}1/(2\sin(\pi k/16))<16$. The square's transform after translating $-8$ to zero is nonnegative by the cyclic second difference, hence its mass is the maximum 64. Consequently the Fourier mass of $U$ is at most 14,336. For a physical coordinate the digit mass is at most 16 on 32 singletons and 32 at the other 96 sites. Every negacyclic autocorrelation therefore costs at most $L=32\cdot16^2+96\cdot32^2$ by Cauchy. The reached moment bounds used by [old_cells.py](old_cells.py) are
$$
 \mathbb E_{\rm reached} U^s\le D(u_s+\epsilon\,14336^s),\qquad
 \mathbb E_{\rm reached} R^s\le D(r_s+\epsilon(128 L^2)^{s/2})
$$
with $s$ even for the latter. Indeed $R^2$ is the sum of the 128 squared autocorrelations. The same bounds cover each remaining T1 cell via the live-half comparison, for which no additive error is needed.

## A 16-dimensional test for the eight high L1 cells

Consider one time $t$ of the eight read by a cell. Given supports and inputs its raw 16-vector is $z_t=\sum_b\eta_b x_b$, with independent fair signs on the selected shifts. For an independent standard Gaussian $g$ in 16 dimensions put $S=\sum_b(g\cdot x_b)^2$. Then
$$
 \mathbb E\|z_t\|^{2s}\le \mathbb E S^s .
$$
Integrate $(g\cdot z_t)^{2s}$ first in $g$ to obtain $(2s-1)!!$ times the left side. In the opposite order, compare the signs with independent Gaussians by expanding their even moments. This gives the same factor times the right side as an upper bound.

Divide the $44\cdot31=1364$ T0 vectors by orientation and occurrence number within each slot. This makes at most eight groups. In a group each slot occurs at most once, hence all selected digits are distinct. Freeze $g$ and the supports. On the full grid the lower digits are independent uniform on $[-4,3]$. Given all lower digits, the top digits are independent uniform over four consecutive integers with mean $\pm1/2$. Integrate any selected top vectors first. Each vector's projection has absolute mean at most $2\|g\|$. Its centered part is a sum of fair signs with squared multipliers totaling at most $(21/4)\|g\|^2$, by the three binary places of the lower uniform digit or the two places at the top. In an even moment the deterministic mean can be given an independent fair sign by symmetry. The same Gaussian comparison bounds every even moment by the corresponding normal moment with variance $(37/4)\|g\|^2$. The top-vector bound holds uniformly over the lower digits. Now integrate the distinct lower vectors in the same way.

Thus a group of $N$ vectors has $s$-norm of its sum of squared projections at most
$$
 \rho^{1/s}(37/4)\|g\|^2
 \left(\prod_{j=0}^{s-1}(N+2j)\right)^{1/s}
 \le \rho^{1/s}(37/4)\|g\|^2 (N+s-1).
$$
Use the norm triangle inequality over the groups, then take the $s$-norm over $g$. This keeps all repeated slots and both orientations.

The other selected vectors have $\sum_b\|x_b\|^2\le10000$ on the L0 pass. The 60 response rows start at columns $6+2r$ and use six digits each. At most three such rows meet a column. Their scalar positions occupy only four lanes, so a selected vector contributes at most 64. If a suffix in row 109 is present the column is at least 128, only one response row can occur, and the suffix contributes at most 256 per shift. Each of six E0 rows has at most one entry of magnitude two in a slot. Only one shift per such row can read it at $t$. The larger budget is $31(64+256)+24=9944$. For these other vectors at fixed input and supports use the norm triangle inequality over $g$, costing at most $10000((2s-1)!!)^{1/s}$.

With $C(d,s)=(\prod_{j=0}^{s-1}(d+2j))^{1/s}$, this gives
$$
 Q_p=\min_{1\le s\le64}(D/p)^{1/s}
 \left[C(16,s)(37/4)(1364+8(s-1))+10000 C(1,s)\right]
 \ \ge\ \mathbb E[\|z_t\|^2\mid A].
$$
Use $126976\,d_H^2\le3 z_{\rm raw}^2+83776$ on a pass from upper/argument.md. The eight times and weights at most two give the high-cell bounds
$$
 \mathbb E[U\mid A]\le (224\cdot83776+48 Q_p)/126976,\qquad
 \mathbb E[R\mid A]\le8\mathbb E[U\mid A].
$$

## E1 and the suffix

An E1 cell from an S1 row below 60 vanishes at odd logical sites. Its four active lanes read the shifts of $Z$ at even positions. This leaves 32 singletons and 32 doubled weights, so $U\le6144$. The packing uses 64 physical positions in 32 pairs at distance 64. At each root, projecting those two basis entries along any direction gives squared lengths adding to one. Therefore $\max |x(z)|^2\le32U$ and $R\le\sqrt{32}\,U\le34756$. Rows 60 through 64 use only E0. Their active logical positions are among the eight multiples of 16. They give $U\le512,\ R\le64\sqrt{512}\le1449$.

Each S1 row 65 through 109 contains all eleven positive slots of the common image at some positions. Form a $176\times128$ matrix over $F=\mathbb F_q$ of their 16 lane arrays. Its logical column $j$ uses the digits at indices $2048u+16j+\ell$ in the expansion of $V$. Each such column uses 176 distinct digits on 128 native words. Indeed writing $j=16d+b$ gives group $\lfloor(8u+d)/11\rfloor$, plane $(8u+d)\bmod11$, and offset $16b+\ell$. The eight groups occur and different columns never use the same digit.

Adjoin the all-ones column. If the resulting rank is below 129, one original column is in the span of the other 127 and the ones column. Fix a target. Enlarge its 128 words to the independent grid with ten digits in $[-4,3]$ and a last digit in $[-2,2]$. This contains every centered representative. Freeze all other digits. Each target entry has atom at most $1/5$ and the entries are independent. The fixed span has codimension at least 48. Choosing pivot coordinates bounds the selected union over targets by
$$
 e=T\cdot128(5\cdot 8^{10}/q)^{128}5^{-48}<2^{-63}.
$$
This one event covers every dense row.

On the rank event use the twelve independent coordinates in $K=\mathbb F_{q^4}$ of moving/points.hpp before selection. For any nonzero $F$-linear combination of the 128 output positions the underlying $K$-valued multilinear polynomial is nonconstant. Its Boolean evaluations include the chosen combination on all 176 rows, which cannot be constant by the augmented rank. Choose an axis with nonzero slope polynomial. The slope has degree at most eleven in the remaining variables and vanishes on mass at most $11/q^4$. Else integration in the chosen axis cancels a nonconstant character of any fixed basis component, since multiplication by the slope is bijective on $K$. This proves raw character bias at most $11/q^4$ at each nonzero label of one basis array. No independence between arrays or digit planes is asserted.

The centered square of any of the eight balanced radix-16 digits has Fourier mass at most 1,200 over $F$ by excess/argument.md. For $s=2,4,\ldots,16$, let $v_s$ be the moment of the independent centered energy $U_*-4816$. For the reference expectation enlarge the 128 independent field words to complete digit strings. Apply the character estimate on good inputs and bound the failed rank contribution separately. This yields for each dense E1 cell
$$
 \mathbb E[U\mid A]\le4816+\min_s
 \left(\frac{D}{p}\left[v_s+\frac{11}{q^4}(224\cdot1200)^s\right]\right)^{1/s}
 +14336e/p .
$$
Again use $R\le8U$ and both deterministic caps.

In block 29 count positions 0 through 63 with the T1 comparison, as they belong to row 108. From row4/rank.md use binary caps $(224,1792)$ on the half-open intervals $[432,752)$ and $[768,832)$, zero on $[840,1024)$, and the general caps elsewhere. [The forward placement check](control.py) recovers all 512 layouts. Only 24 of them use two unrestricted suffix cells.

## Reproduction

Run `bash check.sh` in this directory. It regenerates the two rational tables in a temporary directory and runs [the replay](replay.py). It reads the cosine intervals from digits/spectrum.py. The middle computation uses integers at scale $10^{12}$. All DFT sums use outward intervals. The exponents of numbers at most one round down to multiples of $2^{-20}$, followed by upward square roots and products. The exponentials and logarithms use correctly rounded Decimal functions at precision 45 and adjacent decimal values on the requested side. Each reported log moment rounds upward at scale $10^4$. Root checks in old_cells.py use integer powers and upward rounding. Decimal displays in old_cells.log are for inspection, while table.tsv contains rationals.

Use bounds(p) in old_cells.py with a positive Fraction to obtain the two maxima. For the column-specific result call subtotal(cells(p),shape(v)) with $v=171(j-2)\bmod512$. This permits smaller suffix charges in 488 columns. The independent controls check forward placement, the small frequency estimates, the Poisson expansion of the positive exponential kernel, and each grid sum. They check arithmetic and indexing. The probability inequalities are written arguments.

## Sharper dense E1 spectral option

[The second table](dense.tsv) changes only the dense E1 spectral charge. The three $a_A$ ceilings in the first table become 159.465195, 184.064742 and 213.253758 in order. Use dense_e1.bounds(p), or old_cells.subtotal(dense_e1.cells(p),old_cells.shape(v)). The same replay checks both tables.

For a balanced digit on the prime field the Fourier mass is at most 500. To check this use excess/argument.md with the digit itself. At $h=16^d,\ P=16h$ its constant is $-1/2$. For $16\nmid k$, its full-period coefficient has magnitude $1/(2h\sin(\pi k/P))$ by the first difference and repetition, and all other nonconstant coefficients vanish. Restriction to the $q$ grid multiplies each cost by at most $1+17|\sin(99\pi k/P)|$ as there. Pair $k,P-k$, using 9 for the unpaired term at $h=1$. The mass function in [dense_e1.py](dense_e1.py) groups the frequencies by the same batches. It bounds the denominator sine from below by the degree-seven lower polynomial at $333k_0/(106P)$ for first index $k_0$. For a last index $k_1$ use distance $l=\operatorname{dist}(99 k_0,P\mathbb Z)+99(k_1-k_0)$. If $2l\ge P$ use numerator sine bound one. Otherwise use the smaller of one and the degree-five upper polynomial at $355l/(113P)$, which is increasing up to $355/226$. The ceilings by digit are 186, 357, 406, 419, 453, 469, 482, 496.

For each of the 64 roots take 32 equispaced projections with coefficients $\beta_i$ as before. Write $A=|\sum\beta_i|/2,\ L=\sum|\beta_i|$, and use a bar for the average over these 2,048 directions. At $2\le m\le9$ the angular mean of the $2m$-th projection power is $J_m |x(z)|^{2m}$ with $J_m=4^{-m}\binom{2m}m$ since only the constant term survives. Each such raw moment costs Fourier error at most $(11/q^4)(500L)^{2m}$ on the good rank event. In its independent field reference use the full digit grid by density. The centered 16-value digit consists of four independent signs as in the middle calculation. The even moments of the centered projection are bounded termwise by a Gaussian with variance $112\cdot85/4=2380$. The odd moments vanish. The reached bound for the root average of $|x(z)|^{2m}$ on good rank is
$$
 M_m=\frac D{J_m}\left[
 \sum_{j=0}^m\binom{2m}{2j}\overline{A^{2m-2j}}\frac{(2j)!}{2^j j!}2380^j
 +\frac{11}{q^4}500^{2m}\overline{L^{2m}}\right].
$$
With $u$ the prior dense-cell energy ceiling, the new bound on $\mathbb E[R\mid A_{\rm event}]$ is the lesser of the old bound and
$$
 \min_m (M_m u^{m-2}/p)^{1/(2m-2)}+103000e/p .
$$
Indeed on good rank apply Cauchy to the root mean defining $R$, then interpolate the second moment of $|x(z)|^2$ between its first and $m$-th moments by Hölder over the event and root. Keep the good indicator inside the normalized event average. The remaining rank failure pays the displayed deterministic term.
