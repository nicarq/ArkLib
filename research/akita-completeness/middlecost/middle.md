# A direct charge for the carried middle pair

This is the selected-law test of residualrank/response.md, with the actual pooled price, on the fixed one-group direct 73,231-byte fp32 schedule. It uses the ideal shared setup and fresh labels. All locations start at zero.

A fourth moment of the **entire carried square** can be priced by the number of distinct nonconstant Fourier labels on each physical channel. This gives the following fees for deleting the indicated dependencies of the price on a prospective L2 draw. Each fee adds to a remaining expectation.

| Source | Removed | Guard increment | Credit share | Fee in ppb |
|---|---|---:|---:|---:|
| Periodic | Middle | 0 | .6 | 5,843 |
| Periodic | Middle | 600 | .6 | 78,525 |
| Periodic | Middle and projected opening | 0 | .6 | 8,479 |
| Periodic | Middle and projected opening | 400 | .6 | 49,769 |
| Rank one | Middle | 600 | .4 | 509 |
| Rank one | Low and middle | 0 | .6 | 73 |
| Rank one | Low and middle | 600 | .8 | 5,161 |
| Rank one | Low, middle and projected opening | 0 | .8 | 13 |
| Rank one | Low, middle and projected opening | 400 | .8 | 695 |
| Rank one | Low, middle and projected opening | 600 | .8 | 8,726 |
| Rank one | Low, middle and projected opening | 800 | 1 | 15,495 |

The periodic hypothesis is the explicit sufficient root case below. The rank-one example has the same 60 nonzero columns in every row and an all-zero ordinary query. These results leave the actual high pair and every unprojected opening in the price. They do not prove that either source has small total response cost.

## Original credit and price

Use the notation and step function of highcost/high.md. In particular retain the actual image sum $s_j$, original image allowance $W_j$, and the four bands with sizes $80,160,32,240$. The deterministic base is
$$
 c_i=19264+4816\,1_{j<240}+224\,1_{80\le j<272}.
$$
The binary contribution is capped at 224 **before averaging the point**, as in pointcost/all_openings.md, even for a binary cell depending on that point. Denote the actual pair energies by $L_j,M_j,H_j$ and the opening by $U_j$, zero when absent. On the chosen columns put $a=1$ if removing both low channels and zero otherwise. Set $o=1$ only if removing an opening at $j<240$ satisfying the realized four-coordinate test of pointcost/projected_slots.md. Make these choices at the prefix. Write
$$
 T_j=M_j-9632+a(L_j-9856)+o(U_j-4816),
 \quad
 B_j=9632+9856a+(1-a)L_j+H_j+4816o+(1-o)U_j+224\,1_{80\le j<272}.
$$
Then $s_j+B_j+T_j$ bounds the actual energy on every pass. As in highcost/high.md put
$$
 w_i(k)=\max_{0\le x\le14336}
 \left(\frac{C(c_i+m_i(x+1)-1+k)}{m_i(p_i(x)-1)}-\alpha\right)_+ .
$$
This uses the convex lower guide for $W_j$ in directl3/images.py. With the guard increment $\Delta$ put $u=\Delta+224a$ and take
$$
 C'_j=\max_{-9632-9856a-4816o\le v\le19040+18816a+9520o,\ v\in\mathbb Z}
 \{C(s_j+B_j+v)-W_j w_i(v+u)\}.
$$
Keep all unchosen columns, including their actual price, unchanged. The new price is at most $\alpha W_j$ whenever $B_j\le c_i+u$. In particular, after removing the low and middle pairs the condition is
$$
 H_j+(1-o)(U_j-4816\,1_{j<240})\le\Delta .
$$
An opening that fails the projection stays in this condition. No rarity assumption is used for failure of the projection. The condition is only a sufficient implication on individual draws. Keep the full new price on every other draw.

Use the original pooled positive part and cap, the original pass indicator and the disabled branch with these prices to define $P'$. In the definition of $D'$ use $P'$ and $(1-\theta)\beta_0 V$, with $\theta$ the credit share. Keep the prefix variable $x$ and its original multiplier. The conclusion of each table line is
$$
 \mathbb E[1_{R_2}D]\le \mathbb E[1_{R_2}D']+\delta\,10^{-9}.
$$
This comparison stands on its own. Adding the fee to an unrelated high-only fee would not justify removing both through the same price.

## The two source conditions

In a physical pair for plane $d=0,1$, the response channels are $r=171(j-d)\bmod512$ and $r+512$. For a channel $v$ and mask block $b$ the entering cell has index $1024b+v$. In the T1 interval let
$$
 1024b+v-15808=128x+t,\qquad 0\le t<128.
$$
The cell uses 128 words of product $x$, starting in half $2\lfloor t/16\rfloor+(t\bmod2)$ out of its 16 successive halves of 128 words. This follows from width 256 and eight digit planes in law/prefix.hpp and moving/history.hpp. The radices for the L0 response follow reference/model.py.

Select seven early blocks 16 through 22 when $r<448$, and 15 through 21 otherwise. Also select five late blocks 24 through 28. Within either source, analyze one target column at a time. The requirements below concern the selected prospective input cells, before restricting by other observations or stops.

### Periodic middle pair

Use the periodic inputs of unseen/argument.md with the sufficient root condition of rotloss/rows.md. Thus the root has periods $p_0\in\{1,2,4,8\}$ and five in the row and column indices, rank at least $\lceil p_0/2\rceil$ in both CRT factors, the four active anchors there, and its active columns modulo five lie in two cyclically adjacent residues. The ordinary query is arbitrary. Restrict to the good early and late rotation events there. The raw exceptions are at most $2^{-128}+2^{-4083}$. The same calculation applies with the early rank event left as a prefix test by removing the middle only where that event holds.

Use the split in rotloss/rows.md into two groups, first four early with first two late blocks, remaining three early with remaining three late blocks. Within either group all twelve products are jointly uniform on that group's comparison fiber. The two groups can have arbitrary dependence. Their Hölder cost is $h=2$. This use of the rotation argument concerns just the two middle channels.

### A rank-one input with twelve selected blocks per channel

Take every row of the root digit matrix to have entry one at $43r+5$, $0\le r<60$, and zero elsewhere. The ordinary query is zero. There is at most one occupied radix-128 digit in each five-slot group. A digit in position four still gives a coefficient of size at most $128^4<q_f/2$, with $q_f=2^{32}-99$. The partial opening E0 vanishes because the zero query reads only the first five positions in moving/points.hpp.

All T0 images equal one uniform polynomial $X$. Conditional on $X$, the first 256 setup entries remain jointly uniform, since column 2542 can repair their changes. Fix the setup-independent coins, including the prospective L0 draw. On an L0 pass each occupied column has exactly the same integer response. It is nonzero except on raw mass at most $2^{-128}$, by the single-mask argument of fifteen/argument.md. If $e$ is its first nonzero folded digit, S1 row $r<60$ starts at slot $30+2r$, with first nonzero slot $30+2r+e$. These sixty pivots give an upper triangular minor with short nonzero diagonal units in both factors. The last possible nonzero slot is 153.

Rows 68 through 108 lie entirely in the T0 digit interval. Their entries are cyclic translates of a length-eleven sequence of folded slots, and the row index modulo eleven determines the translate. Take all eleven templates, with the eleven pivot columns 160 through 170. In each row exactly one of those columns contains slot zero of an image. The eleven columns used this way are distinct. The minor is invertible off a raw exception of at most
$$
 22\left(\frac{\lceil q_f/8\rceil+2}{q_f}\right)^{256}<2^{-760}.
$$
To see this, apply the one-image version of the common perturbation in rotloss/rows.md before fixing $X$. Freeze all but its first 256 words. For each such word the balanced radix-eight expansion has at most $\lceil q_f/8\rceil+2$ pieces with all but the lowest digit fixed. On each product of pieces only slot zero changes. Its varying part is the same polynomial of degree below 256 in every template, injected into either CRT field. The determinant in this field variable has degree eleven with leading coefficient a signed unit by the distinct pivot placements. At most eleven choices of the varying polynomial can give a root. Counting pieces and both factors gives the stated bound. The early rows vanish on the late pivots, so the combined 71 products are uniform on the repaired local fiber. This gives $h=1$.

There are ten late positions in each pair of channels. Their row indices form a progression of step four and are distinct modulo eleven. The low and middle channels differ by an odd displacement, even when one wraps modulo 512. Therefore their half indices have opposite parity. This is why a repeated template across the two planes does not require independent copies of a word.

For the joint calculation use the union of the selected blocks for both planes. When the early ranges differ, the excess cells require care. In block 22 the excess T1 row 60 is zero by E0. In block 15 the excess E1 cell uses S1 row at most 108, hence is fixed after $X$ and the independent coins have been fixed. Additional early T1 cells on the other side use disjoint word sets and can be held fixed too. layout.py checks this by also mapping every raw template half forward to its physical positions. Among the 512 columns, there are 24,576 selected channel-block cells, and 128 zero, 128 E1 and 256 extra early T1 cells. All extra phase shifts may be arbitrary fixed offsets for their respective site estimates.

For either source the exceptional mass after the early first-pass comparison is less than $2^{-100}$. We can pay this once to use the comparison on all columns. The estimates make no independence claim across target columns.

## Expanding the carried digit without a frequency cutoff

At a fixed prefix write $z$ for an integer L2 response coordinate. The bound $30\cdot31\cdot16<q_f/2$ allows the residue calculations without a field wrap. At parity $p$ define
$$
 d(z)=((z+8)\bmod16)-8,\quad
 g_M(z)=d((z-d(z))/16)^2-43/2,\quad
 g_L(z)=d(z)^2-22+p .
$$
The middle digit includes the actual low carry. Both functions have zero mean on $z=2t+p$, $0\le t<128$. Use weights $w=1$ on multiples of four and 2 elsewhere. Let $Y$ be the weighted sum of $g_M$ on both middle channels and, when $a=1$, $g_L$ on both low channels. With $O=o(U_j-4816)$, we have $T_j\le Y+O$. Indeed the low center per even coordinate is 22 and every odd coordinate saves one. The parity is determined by the mask supports, so it may be fixed before the sign sum. The low and middle terms still use common signs.

For either function $g$ and $r=0,\ldots,4$, define $A_{k,r}$ as the larger of the two parity magnitudes of its normalized Fourier coefficient at $k$ on that 128-grid, divided by $r!$, using $g^r$. Double it for $1\le k<64$ to include the opposite frequency. The functions are real. A term at $k$ has character $\exp(\pi\mathrm i k z/128)$ times a unit depending on parity. The middle support for positive $k$ omits multiples of 16, because the carried square is constant on each of sixteen cyclic runs of eight grid sites. The low support for positive $k$ is contained in the multiples of 16, by period eight. These support properties apply after any of the indicated powers.

In a monomial let $m_c$ be the number of distinct locations with nonconstant Fourier label in channel $c$, $m=\sum_c m_c$, and $b_*=\max_c m_c$. Powers at a repeated location were combined first. For $m>0$ let $v_{bs}$ be the sum of the labelled physical inputs at shift $s$ in block $b$, including wrap signs. Given the supports, the absolute expectation over the common signs is bounded by the product of $|\cos(\pi v_{bs}/128)|$ on selected sites. The colex inclusion of powers/argument.md then bounds the expectation by
$$
 \Phi=\prod_{b,s}\exp\{-\rho_s(1-|\cos(\pi v_{bs}/128)|)\}.
$$
Here $\rho_s=.245$ for $0\le s<121$, $.190$ for $121\le s<126$, and zero otherwise. Unselected blocks can be dropped after this bound. Use $1-|\cos x|\ge (1-\cos(2x))/4$. This weaker kernel has nonnegative Fourier coefficients at every integer frequency.

## Paying a mixed Fourier term on the reached law

Take a prefix norm of order $p_*=2,\ldots,10$, restricted to arrival at L2 and the good comparison event. The notation $p_*$ here is independent of the parity $p$. Transfer the nonnegative $p_*$-th power to raw earlier proposals at cost $251/250$. Apply Hölder between the $h$ groups before averaging each group's terms on its own fiber. The remaining cells at a given group use disjoint sets of 128 raw words. Replace the independent words by the full balanced digit grid at density at most $(2^{32}/q_f)^{128 n_g}$ for $n_g$ cells. Only the selected words need this replacement. The extra disjoint words may instead be held fixed on their original law. In the $p_*$-th power the entire density and selection factor is bounded by
$$
 \tau=201/200\ \ge\ (251/250)(2^{32}/q_f)^{128\cdot 56}.
$$
The raw comparison is made after discarding unrelated restrictions. For the periodic groups the two raw comparisons can drop different restrictions.

In one group each independent logical digit enters at most two packed input sites for one labelled output location as the shift varies, hence at most $2b_*$ site factors overall. Here disjointness across channels matters. Generalized Hölder for products of functions of independent coordinates, as proved by iteration in rotloss/average.md, therefore uses power $2b_*$ on each such factor. Take
$$
 d_*=2b_*hp_*,\qquad
 f(v)=\exp\left[-\frac{.245 d_*}{4}(1-\cos(2\pi v/128))\right].
$$
At site $s$, concavity of the power $\rho_s/.245$ bounds the site expectation at the actual weight by $(\mathbb E f(v_{bs}))^{\rho_s/.245}$. The $1/d_*$-th root still applies. Fourier coefficients $\widehat f(n)$ are nonnegative and sum to one. Indeed the power series of the exponential of the cosine uses nonnegative combinations of shifts of the point mass at zero in the frequency group. Any fixed phase offset can therefore be dropped by the triangle inequality.

For $X$ uniform on $\{-8,\ldots,7\}$ let $\psi(n)=|\mathbb E\exp(2\pi\mathrm i nX/128)|$. For label $k$, put
$$
 A_k=\sum_n\widehat f(n)\psi(nk)^m,\qquad
 B_k=\sum_n\widehat f(n)\psi(nk)^{2m}.
$$
At a fixed shift the occupied physical inputs partition into singletons using one digit, unmatched paired positions using two digits, and matched pairs of occupied positions using the same two digits. These parts use disjoint logical digits. For labels $k,t$ in a matched pair the two coefficients are the sum and difference up to signs. Apply Hölder on the frequency measure $\widehat f$ with exponent $m$ on each one-position part and $m/2$ on each two-position part. Singletons pay $A_k^{1/m}$, unmatched positions $B_k^{1/m}$. A pair pays at most
$$
 \left(\sum_n\widehat f(n)
       \big(\psi(n(k+t))\psi(n(k-t))\big)^{m/2}\right)^{2/m}
 \le (A_{k+t}A_{k-t})^{1/m}
$$
by Cauchy. The signs of the labels and of the negacyclic wrap can only interchange or negate the two arguments. Let $J_k=\max_t\sqrt{A_{k+t}A_{k-t}}$, over allowed positive labels in that same channel. Assign $J_k^{1/m}$ and $J_t^{1/m}$ to the two positions. When only some of the $m$ positions use selected products in a block, add ones to Hölder. In particular arbitrary fixed offsets for the other channels contribute no factor.

### The 32 residue classes

At physical index $16g+u$ with $0\le u<16$, the pairing map of law/prefix.hpp sends $g$ to $-g\bmod8$ with $u$ fixed. The fixed points are singletons. As the shift varies, every labelled output index encounters a singleton on 32 shifts, and each other output in its residue class modulo 32 as partner on 32 shifts. There are three possible partners. This follows by enumerating the eight values of $g$ or by layout.py.

Suppose $j$ locations in the class have nonconstant label, including the current one. Across a full block the factors for this location before the $1/(m d_*)$ power are
$$
 (A_k,32),\qquad(B_k,32(4-j)),\qquad (J_k,32(j-1)),
$$
where the second entries are counts. The total deficit from unit weights $\rho_s/.245$ is $7-5(.190/.245)<4$. Removing four copies of the least factor with positive count bounds the product above. Each positive count is at least 32. Use the upper enclosures capped at one before deciding which factor to remove. Raise the remaining product to $12/(m d_*)$, since this location has twelve selected blocks, and call the result $D_j(k)$. This gives
$$
 \|1_{\rm good\cap R_2}\Phi\|_{p_*}\le
 \tau^{1/p_*}\prod_{\text{nonconstant locations}}D_j(k).
$$
The $D_j(k)$ depend on the channel type, $m,b_*,h,p_*$. The factorization is a bound on a character on the original common draw, not a replacement by independently drawn response rows.

## Recombining moments and prices

For given $m,b_*,h,p_*$, in a residue class with common weight $w$ use the polynomial
$$
 R_w(y,z)=\sum_{j=0}^{\min(4,b_*)}\binom4j y^j
 \left(\sum_{r=0}^4 A_{0,r}(wz)^r\right)^{4-j}
 \left(\sum_{r=0}^4\sum_{k=1}^{64} D_j(k)A_{k,r}(wz)^r\right)^j.
$$
At $j=0$ take the last factor to be one. Here $A_{k,r}$ is the Fourier coefficient envelope of the digit power, while $A_k$ above concerns the site kernel. Each channel has eight classes of weight one and 24 of weight two. For a vector $(m_c)$ take the product over channels of
$$
 [y^{m_c}]R_1(y,z)^8R_2(y,z)^{24}.
$$
Use the corresponding $m=\sum m_c\le4,\ b_*=\max m_c$ for the whole product. Let $K_{m,r}$ be $r!$ times its $z^r$ coefficient, summed over these vectors of total $m$. At $m=0$ use only the constant-frequency factors. The triangle inequality and the preceding calculation show that the absolute conditional signed moment $|\mathbb E_m Y^r|$ is bounded by $K_{0,r}$ plus a nonnegative error with restricted $p_*$-norm at most $\tau^{1/p_*}\sum_{m>0}K_{m,r}$. Here the subscript on $\mathbb E_m$ denotes prospective masks. These numbers apply to full raw masks, including prospective failures by residue extension.

On the projection, shortspan/openings.md gives $|\mathbb E O|\le .001,\ \mathbb E O^2\le n=157353,\ \mathbb E O^4\le3n^2$. Thus $|\mathbb E O^3|\le2n\cdot397$. This is the same prospective point in every column, independent of masks at a prefix. For any vector $v=(v_0,\ldots,v_4)$ put
$$
 Q(v)=v_4+.004v_3+6nv_2+8n\cdot397v_1+3n^2v_0.
$$
Use just $v_4$ in a band with no opening removed. The full formula is valid when some openings cannot be removed, by taking $O=0$ there. By the fourth-power expansion set $\mu=Q(K_{0,\cdot})$ and $B=\sum_{m>0}Q(K_{m,\cdot})$. Then $\mathbb E_m(Y+O)^4$ is at most $\mu+E$ with $E\ge0$ and $\mathbb E[1_{\rm good\cap R_2}E^{p_*}]\le\tau B^{p_*}$.

For each band take
$$
 s=\max_{1\le k\le 19040+18816a+9520o}
 \frac{w_i(k+u)}{\beta_0 k^4}.
$$
Use the largest interval needed in the band. The verified onset gives $w_i(u)=0$. A positive penalty on a pass requires $0<T_j\le Y+O$, so its prefix mean $F_j$ is at most $\beta_0 s(\mu+E)$. Put $r_*=\theta-s\mu$. When $r_*>0$, the maximum of $(t-r_*)_+/t^{p_*}$ occurs at $p_*r_* /(p_*-1)$. Hence
$$
 \mathbb E[1_{\rm good\cap R_2}(F_j-\theta\beta_0)_+]\le
 \beta_0\,\tau(sB)^{p_*}\frac{(p_*-1)^{p_*-1}}{p_*^{p_*} r_*^{p_*-1}}.
$$
Take the best such bound $\beta_0 e_i$ over the nine orders separately in each band. As in highcost/high.md use the unit Lipschitz inequalities for both pooled positive parts and the cap. Each column has actual price multiplier $W_j\le m_i p_i(14336)$. The total fee rounded upward in ppb is
$$
 \left\lceil10^9\frac{5\gamma}{g}
   \left(S\,2^{-100}+\beta_0\sum_i N_i m_i p_i(14336)e_i\right)\right\rceil.
$$
No independence between images and any of these costs enters the inequality.

## Checks and scope

book.py computes the Fourier bounds by directed integer arithmetic. Its cosine intervals come from residue/verify.py. For each nonnegative $x$ it bounds $e^{-x}$ between $(1-x/2^{32})^{2^{32}}$ and $(1+x/2^{32})^{-2^{32}}$ in the used range, rounding every squaring outward at $10^{-28}$. Coefficients and roots round upward at $10^{-14}$. A floating estimate only initializes an integer root search whose endpoints are checked exactly. The tariff uses the original table through highcost/high.py. controls.py independently encloses the exponential via Taylor polynomials, checks the parity grids, expands selected four-position polynomials directly and checks all eleven reported prices at the exact maximum. layout.py verifies the source, channel and packing counts.

The other rows of book.log include numerical estimates under hypothetical one-group profiles of eleven and fourteen jointly available blocks. These have no claim of source availability here. The proved families use only twelve. For remaining openings one may follow the final section of highcost/high.md with these new prices. That continuation incurs its own fee. The missing bound remains the expectation of the residual, with the actual high energy, retained openings and, on the periodic source, both low cells.
