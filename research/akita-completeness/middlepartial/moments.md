# Joint moments with a few local comparisons

Use [the local hypotheses](sources.md) and [the original price comparison](README.md). Condition on the prefix for the raw mask expectation $E_m$. Each channel has 128 coordinates of weights one on multiples of four, two elsewhere. Use integer residue extensions on stopped draws. The absolute response bound $30\cdot31\cdot16<q/2$ justifies this extension, with $q=2^{32}-99$.

## A signed comparison for the middle tail

For response $z$, put $p=z\bmod2$, $t=(z-p)/2$ modulo 128. The actual carried square minus $43/2$ is

$$
 g(t)=\big(((\lfloor (2t+8)/16\rfloor+8)\bmod16)-8\big)^2-43/2.
$$

Both parities give this same function. It is invariant under $t\mapsto-1-t$. In the basis $\exp(\pi\mathrm i k(2t+1)/128)$ its coefficients are real. For $d_{\rm cut}=1$ or 2 remove the pairs $\pm k$, $1\le k\le d_{\rm cut}$, from $g$ to form $y$. The removed sum is $f$, and $F,Y$ are the weighted sums of $f,y$ on the middle pair. In particular for one retained pair, $f$ is the negative cosine of [harmonics/argument.md](../harmonics/argument.md), with its actual parity offset.

For $r=0,\ldots,4$, [harmonic_tail.py](harmonic_tail.py) encloses the coefficients of $y^r/r!$ by integer intervals using [residue/verify.py](../residue/verify.py). It subtracts the retained harmonics before taking powers. Opposite frequencies at $1\le k<64$ are summed in absolute value. The constant and first omitted coefficients of $y$ vanish by construction. Only at power one may the other multiples of sixteen be discarded by the eight-site runs. The script checks the following signs before taking absolute values.

* Constant coefficients are nonnegative.
* At frequencies one and three the coefficients are nonpositive, at each indicated power. For a term with **one nonconstant location** these two pairs have nonpositive expectation. Conditional on supports, parity is fixed and averaging the character over signs gives $\prod_s\cos(\pi k x_s/128)$, where $|x_s|\le16$. The phase from the parity grid contributes the positive real factor $\cos(\pi k(1-p)/128)$. The product is nonnegative for $k=1,3$. The other locations have constant labels. Thus that whole term may be deleted in an **upper** bound for $E_mY^r$. No such deletion is used with two nonconstant locations or in a mixed low term.

The positive one-sided mean bound will suffice below. Bounding the signed first moment by its absolute value after deleting negative terms would be invalid.

For all other terms apply [middlecost/middle.md](../middlecost/middle.md), sections “Paying a mixed Fourier term” and “The 32 residue classes”, with the following explicit choices. In a monomial with $m$ distinct nonconstant locations let $a_*$ be the largest count in any channel. For each $p_*=1,2,3,4,5,6,8$ use the norm of the restricted prefix subprobability. The proof also works at one, using the triangle inequality in $L^1$. Write $h_g$ for the number of comparison groups and $L=a_*h_gp_*$. The selected-sign colex envelope is

$$
 \prod_{b,s}\exp[-\rho_s(1-|\cos(\pi v_{bs}/128)|)]
 \le\prod_{b,s}\exp[-\rho_s(1-\cos(2\pi v_{bs}/128))/4].
$$

Here $v$ sums the selected labels times shifted, signed physical inputs, $\rho_s=.245$ on the first 121 shifts, $.190$ on the next five and zero on the final two. Drop unused blocks. Apply Hölder across the groups, then the independent-coordinate product bound within each, using at most $2a_*$ appearances of a logical digit. At a site use the nonnegative Fourier kernel $\exp[-.245(2L)(1-\cos(2\pi v/128))/4]$. Denote its Fourier masses by $u_n$ and the magnitude of the uniform balanced digit transform by $\psi$. Use

$$
 A_k=\sum_n u_n\psi(nk)^m,\quad B_k=\sum_n u_n\psi(nk)^{2m},\quad
 J_k=\max_{1\le t\le64}\sqrt{A_{k+t}A_{k-t}}.
$$

The maximum includes **all** labels, including multiples of sixteen, because powers of the tail need them. The singleton, unmatched and matched counts for a location among $j$ nonconstant sites of its residue class modulo 32 are $32,32(4-j),32(j-1)$. These give factors $A_k,B_k,J_k$ by the weighted Hölder and matched-pair Cauchy inequalities in the cited proof. Remove four copies of the least factor present to cover the colex deficit. Raise the remaining product to $l/(2Lm)$ for $l$ selected blocks. With one nonconstant location implement the signed deletion already proved.

Multiply the resulting frequency sums with the constant terms using exponential generating functions in the power and ordinary generating functions in number of labeled locations. Each channel has eight classes of four weight-one sites and 24 classes of four weight-two sites. [harmonic_tail.py](harmonic_tail.py) multiplies these polynomials through degree four. It sums over the two channel counts with total $m$ and multiplies by $r!$. For the separate comparison apply the one-channel version to each doubled channel and average by convexity for powers two and four, and linearity for the first. This uses no joint exposure.

Write $K_{m,r}(p_*)$ for the resulting positive ceilings and $b_r=K_{0,r}$, independent of $p_*$. For the nonnegative excess $e_r=(E_mY^r-b_r)_+$,

$$
 \|1_{\rm used}e_r\|_{p_*}
 \le(201/200)^{1/p_*}\sum_{m>0}K_{m,r}(p_*),\qquad r=1,2,4.
$$

Here “used” includes arrival and valid comparisons. The first-pass transfer $251/250$ and the uniform digit-grid density for at most $128\cdot2\cdot14$ selected words are covered by $201/200$ in the powered bound. Apply the density only to nonnegative quantities on each own fiber.

## Low projection with an arbitrary middle phase

Use $X=X_1+X_2$ for the actual centered low pair, and $X_*$ for two independent copies of the full-grid single-channel reference independent of the masks. This reference is a comparison inside moments only. Its first four moments are

$$
 0,\quad x_2=314704,\quad x_3=8241600,\quad
 x_4=2\cdot74125360508+6\cdot157352^2.
$$

Let $A$ be the high centered form and $a=.00014 R$ as in [mixedcost/README.md](../mixedcost/README.md). For $t=1,2,4$ and $0\le u<t$, consider the difference in $E_m[A^u(X+Y)^{t-u}]$ after replacing $X$ by $X_*$. The absolute difference is bounded by $e_{tu}T_u(a)$ with

$$
 (T_u(a))_{u=0}^3=(1,a+12,(2a+12)^2,(5a+65)^3).
$$

The high moments used in the comparison enlarge one or two selected mask-block laws to all uniform signed weight-31 supports on 128 sites. The high form remains centered at its actual colex mean. In the proof of [mixedcost/README.md](../mixedcost/README.md), the off-diagonal estimates use only inclusion upper bounds through six sites. The diagonal centered under each block's own law has the same estimates. Changing a second block's center adds at most $.16(5/258048)28672<.09$ to its norm. This justifies the displayed rounded constants. On the actual law retain $E_m A=0$, $E_m A^2\le a^2+121$, $\|A\|_4\le1.774a+11$.

Expand $X_1^rX_2^{r'}Y^s$ into characters. For the tail use the full 256-point scalar grid here. Each 128-point frequency can be split into its two lifts by the parity indicators, whose absolute Fourier masses are one. Thus the full scalar mass is at most twice the 128-point mass. [exact.py](exact.py) checks $2\cdot448\sum_k |\widehat y(k)|\le33000$ for either cutoff, counting both signs. The absolute mass of $Y^s$ is therefore at most $33000^s$. There is no sign deletion in this step.

In a term with a nonconstant low label, choose one of its nonconstant sides. Freeze all masks except the $b$ selected blocks on that side. The character is a product of a constant unit, a chosen-low character in those blocks, and an arbitrary common phase depending on their masks from the other low and both middle sides. The constant unit may depend on the whole prefix. The common phase has modulus one and stays fixed as a function of the selected masks when exposing the chosen low digits on [their fiber](sources.md). This last property is the reason for the conditional low hypothesis.

Under the enlarged law let $\phi_i$ form an orthonormal basis of degree at most $2u$ restricted polynomials on the $128b$ mask variables. With $n=128b$, an upper dimension bound is

$$
 d_u=\sum_{i=0}^{2u}\binom ni\sum_{j=0}^{\lfloor(2u-i)/2\rfloor}\binom{n-i}j.
$$

Each variable reduces to exponent zero, one or two. The direct product of the signed permutation groups acts transitively and preserves the polynomial space, so its projection kernel has constant diagonal and absolute value at most $d_u$. Apply the projection from [mixedcost/README.md](../mixedcost/README.md) to $A^u$, with the unit phase inside each coefficient of the character projection. The coefficients of the high polynomial may depend arbitrarily on the prefix. Cauchy over all unused masks gives $T_u(a)$ times the norm of this character projection, since the unused part of the character is a unit.

Expand the squared projection under the actual colex law on the selected masks. Averaging over the chosen uniform low digits forces a collision in **each** selected block. The common phase and the kernel remain, and their absolute product is at most $d_u$. If the individual character collision ceiling is $p$, the squared norm averaged on the independent grid is at most $d_up^b$. Return to the original reached prefix law on this nonnegative square at cost $201/200$ as above. This calculation does not assume that the high coefficients are independent of the low observation.

For precision, let $m_r$ be the single-channel grid moments, $c_{r,v,k}$ the nonconstant Fourier mass bounds of `lowcost/tailsingle.py:absolute`, and $S_r=\sum_{v,k}c_{r,v,k}$. Use the exact placement-weight ceilings of [lowcost/low_charge.md](../lowcost/low_charge.md) by minimum valuation $v$ and number $k$ of attaining positions. In its sorted loss replace the per-order charge $\sqrt p$ by $p^{b/2}$ **before** summing over orders, retaining the same placement caps. Denote the resulting charge by $l_{v,k}^{(b)}$ and put $U_r=\sum c_{r,v,k}l_{v,k}^{(b)}$. The bound for the low pair power $r$ is

$$
 P_r=\sum_{j=0}^r\binom rj
 (U_j|m_{r-j}|+U_{r-j}|m_j|+
 \min(U_jS_{r-j},U_{r-j}S_j)).
$$

The first two terms have one nonconstant side. With two nonconstant sides project on either, using the smaller complete bound. Both constant labels give exactly the reference moment for that power and disappear from the difference. By the norm triangle inequality [low_projection.py](low_projection.py) therefore obtains

$$
 \|1_{\rm used}e_{tu}\|_2\le
 B_{tu}=\sqrt{(201/200)d_u}\sum_{r=1}^{t-u}\binom{t-u}r P_r33000^{t-u-r}.
$$

An arbitrary dependence between the low and middle observations in other blocks does not affect this estimate.

## The polynomial charged to the raw proposal

Let $T=A+Y$, $Z=T+X$, $v=620000$, and $E_t=\sum_{u<t}\binom tu e_{tu}T_u(a)$. At the prefix,

$$
 \begin{aligned}
 |E_m Z-E_mY|&\le E_1,\\
 |E_m Z^2-x_2-E_mT^2|&\le E_2,\\
 E_m Z^4&\le x_4+6x_2 E_mT^2+4x_3 E_mY+E_mT^4+E_4.
 \end{aligned}
$$

These follow by the comparison just proved and $E_mA=0$. If $y_r^r=b_r+e_r$ for $r=1,2,4$, take

$$
 S_2=(y_2+\sqrt{a^2+121})^2,\quad S_4=(y_4+1.774a+11)^4,\quad
 Q=x_4+6x_2 S_2+4x_3 y_1+S_4+E_4 .
$$

Minkowski bounds the actual second and fourth moments of $T$ by $S_2,S_4$. For bands with an opening set $n=157353$, $t=5\cdot10^{-6}$ and $I=1$, otherwise use zeros. By [shortspan/openings.md](../shortspan/openings.md) a chosen opening is independent of masks at this prefix, with $|E O|\le.001$, $E O^2\le n$, $0\le E O^3\le2n\cdot397$, $E O^4\le3n^2$. These hold also when $O=0$. The raw expectation of $g_4(Z+O)$ is at most the expectation of $((Z+O)^2-v)^2$, bounded by

$$
 \begin{aligned}
 B={}&(1+t)Q+v^2+(6n-2v)(x_2+S_2)+3n^2-2vn\\
 &+(6n+2v)E_2+I\big[10^6+(8n\cdot397+.004v)(y_1+E_1)\big].
 \end{aligned}
$$

For the cubic term use $.004|Z|^3\le5\cdot10^{-6}Z^4+10^6$. Combine the two opening-variance terms before increasing $E O^2$ to $n$, using $6(x_2+E_mT^2+E_2)-2v>0$. Replace $E_mT^2$ only after adding its fourth-moment coefficient, since $6(1+t)x_2+6n-2v>0$. Most importantly, the coefficient of the signed $E_mY$ before bounding it is

$$
 4(1+t)x_3+4E O^3-4v E O>0.
$$

Thus the one-sided $y_1$ is sufficient, including when $E_mY<0$. The opening corrections multiplying only $E_1$ may use absolute values.

## Integrating the positive part

Use the actual high source lists, prefix-mean inequalities and increasing-difference rearrangement of [mixedcost/README.md](../mixedcost/README.md). The high counts are $(25,8,28,110)$ generally and $(22,8,15,56)$ only where independently certified. The high center $h=565+.001055 U$ is at most 1473. The upper-mean profiles apply even to events depending on the entire prefix. Pad by $a=0,h=565$ off the used good set.

For the three middle excesses and seven low errors clip each scalar at its own decreasing quantile upper bound for probability $2^{-60}$. The clipping union costs at most $512\cdot10\cdot2^{-60}$. At decreasing rank $p$ use $z=\min(2^{30},p^{-1/2})$ and raise the sorted quantities to

$$
 e_{tu}\le B_{tu} z,\qquad
 y_r\le\min_{p_*}
 \left(b_r+((201/200)z^2)^{1/p_*}\sum_{m>0}K_{m,r}(p_*)\right)^{1/r}.
$$

The same nonnegative excess is used for every exponent, so the minimum does not consume extra union mass. Use the left interval endpoints or the clipped cap as in the original grid.

Sorting upward together is valid because $[\widehat R_i(\max(h,H_0))B-\theta]_+$ is increasing and has increasing differences in $h,a,y_r,e_{tu}$. In particular the combined $S_2$ coefficient is positive, $\sqrt{a^2+121}$ is increasing and convex on nonnegative $a$, and $B$ has a nonnegative constant part. Apart from that square root the expression for $B$ has only nonnegative nonconstant terms after collecting $S_2$. The positive part preserves increasing differences for an increasing function. Separately convex dependence on $a,h$ then allows the sorted high lists to be replaced by the prefix-mean majorants via summation by parts. The $y_r$ are sorted as positive roots, then increased pointwise, so no convexity of a root in its error is needed.

[exact.py](exact.py) rounds roots upward, $B$ upward to an integer and its product with the rate upward to multiples of $10^{-10}$. With $J_i$ the resulting integral of the positive part after subtracting $\theta$, the reported fee is

$$
 \left\lceil 10^9\frac{5\gamma}{g}\left[
 512\cdot10^9\left((251/250)218\cdot2^{-289}+2^{-220}+5120\cdot2^{-60}\right)
 +\beta_0\sum_i N_i m_i p_i(14336)J_i
 \right]\right\rceil.
$$

Here $N_i$ counts physical columns, $m_i$ counts image cells per column and $p_i$ is the original cell tariff. The first exception is the prior high marginal comparison, the second the reserve for the repeated-row example, the last the clipping bound. The reached mass was never divided by a probability of success.
