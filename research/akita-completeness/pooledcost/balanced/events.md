# From a retry price to a raw statistic

Keep the [measure before the common opening point](opening.md#the-measure-before-the-point). All column averages below use the **same** history and masks. Write $\overline{f}=512^{-1}\sum_j f_j$, $\|f\|_{k,j}=\overline{|f|^k}^{1/k}$, $\delta=1/65536$, $F=1000421/995000$ and $e=205/10^{12}$. Set the integrands to zero on earlier stops. The upper bound we need is $e+F\mathbb E_{\rm raw}p$.

## Per-interval lower bounds

For $p\in[\ell,u]$ take r and the four price tables $v_i$ from [the point comparison](opening.md). For a power k and shift s define
$$
 M_{k,s}=\overline{(Y_j-s)_+^k},\quad
 x_j=50\lceil(Y_j)_+/50\rceil,\quad
 g_s(x)=(x-49-s)_+^k .
$$
Here $Y_j=d_j+h_j$ and the shifts in this calculation are nonnegative. Since the energies are integral, $g_s(x_j)\le(Y_j-s)_+^k$, including when $Y_j$ is negative.

For a positive rational m let $a_i=\max_x(v_i(x)-m g_s(x))$ on every multiple of 50 from 0 to 120000. With $n_i$ the band sizes, [equation (1)](opening.md#obtaining-the-point-prices) gives
$$
  M_{k,s}\ge A_{\ell,k,s}
   =\frac{512Lr-\sum_i n_i a_i}{512m}.
   \tag{2}
$$
[thresholds.py](thresholds.py) chooses a slope from the edge slopes of the upper hulls in $(g_s,v_i)$ coordinates. After that choice the program takes the maximum over **all** knots to verify (2). The upper hull need not be optimal for the proof. Write $b_{\ell,k,s}=\lfloor A_{\ell,k,s}^{1/k}\rfloor$ and
$$
 B_{k,s}=\left\lfloor
      \min_\ell\left(\frac{A_{\ell,k,s}}{u-\delta}\right)^{1/k}\right\rfloor .
$$
All prices, slopes and cutoffs are checked using integers. [The replay](thresholds.log) gives 24 values of b per power and shift. For $p\ge\delta$, (2) gives $p-\delta\le M_{k,s}/B_{k,s}^k$. Consequently
$$
 p\le\delta+\min\big(1,\min_{k,s} M_{k,s}/B_{k,s}^k\big).
$$
This holds also when $p<\delta$. For the sixth and eighth moment conditions in [the results](README.md#other-sufficient-conditions), apply this inequality with $s=0$ and use $B_{6,0}=8375$, $B_{8,0}=8379$.

## Removing the high digit

Use [the high comparison](high.md) on good prefixes. Let $X=\|Z\|_{4,j}$ and $G=(X/713)^4$. Then $\mathbb E_{\rm raw}G\le1$. Define the strictly increasing continuous function
$$
 v(x)=54.408\,U_0+126976x/3,\qquad
 f(x)=\min\left(
   \frac{3v(x)+448\cdot83776}{126976},
   \frac{(\sqrt{v(x)}+17\sqrt{28672})^2}{65536}
 \right),\quad U_0=520800 .
$$
The fourth norm of Q over columns is at most $v(X)$. Hence $\|h\|_{4,j}\le f(X)$. For the first bound use $126976h_j\le3Q_j+448\cdot83776$. For the second use $256\sqrt{h_j}\le\sqrt{Q_j}+\sqrt{L_{j-2}}+16\sqrt{M_{j-1}}$, with cyclic indices and each neighboring pair capped at 28,672. This is the triangle inequality on the actual balanced decomposition and holds trivially with zero high energy on invalid decompositions. Take the eighth norm over j and square.

For every $s\in\{0,1000,2000,3000,4000\}$ we therefore have
$$
 p\in[\ell,u]\ \Longrightarrow\
 b_{\ell,4,s}\le M_{4,s}^{1/4}\le T_s+f(X).
$$
For $\theta>0$ define $x_\ell=\lceil713((u-\delta)/\theta)^{1/4}\rceil$. Then set
$$
 w_s=\min_\ell(b_{\ell,4,s}-H_\ell),\qquad H_\ell\ge f(x_\ell).
$$
The integer $H_\ell$ uses an upward square root inside the second formula for f and a final upward rounding. If $T_s\le w_s$ for any s, then either $p<\delta$ or $f(X)\ge H_\ell$ on the applicable row. In the latter case $X\ge x_\ell$, hence $\delta+\theta G\ge u\ge p$. At $\theta=1/500$ the [five cutoffs](README.md#what-to-measure) give
$$
 \Pr[H_3\cap C]\le e+F(\delta+\theta)\le0.002026239 .
$$
Observe C on the selected L2 masks on the left. On the right keep its raw indicator when applying the transfer, then drop it from the nonnegative upper bound. The single exception charge already covers bad prefixes. More choices of $\theta$ are given in [the output](thresholds.log).

## Keeping the amount of the excess

At a reached raw draw compute the five values of $T_s$ from the low and middle digits and the image energies. For each row put
$$
 x_\ell^*=\min\{x\ge0\mid f(x)\ge\max_s(b_{\ell,4,s}-T_s)\},
 \qquad J_\theta=\max_\ell\left(u-\delta-\theta(x_\ell^*/713)^4\right)_+ .
$$
This uses no observed high digit or opening. The minimum exists since f is continuous, increasing and unbounded. Put $J_\theta=0$ on earlier stops. On the row covering $p\ge\delta$ the preceding argument gives $X\ge x_\ell^*$, whence $p\le\delta+\theta G+J_\theta$. This also holds for $p<\delta$. The same five tests imply $x_\ell^*\ge x_\ell$ for **every** row. Therefore $0\le J_\theta\le1_{R_2\cap C^c}$ at the stated fee. Take expectations to obtain the first [unrestricted reduction](README.md#what-to-measure) with $J=J_{1/500}$.

## Retaining only one shifted moment

For a shift s in (2) with $k=4$ let $A=\overline{(d_j-s+966)_+^4}$. Write $B=B_{4,s}$. For any $u_*>713$, apply convexity of the fourth power with weights $(u_*-713)/u_*$ and $713/u_*$ to get
$$
 (x+y)^4\le u_*^3\left(x^4/(u_*-713)^3+y^4/713^3\right)
$$
for nonnegative x and y. Take $x=(d_j-s+966)_+$ and $y=Z_j$, so $(Y_j-s)_+\le x+y$. On good prefixes,
$$
 p\le\delta+
 \min\left(1,\frac{u_*^3 A}{(u_*-713)^3 B^4}\right)
 +\frac{713 u_*^3}{B^4}G .
$$
On the excluded prefixes p is zero. Use $\mathbb E G\le1$. This proves the capped expectation criterion in [the second table](README.md#other-sufficient-conditions). Without the cap, $\mathbb E A\le(u_*-713)^4$ gives $\Pr[H_3]\le e+F(\delta+(u_*/B)^4)$. The table chooses $u_*$ to make this at most 0.004.

For $s=3000$ use $u_*=1345$ and $B=5362$. [CappedRetry.mask and charge](../pool/modules/CappedRetry.lean) check the split and expectation under the pointwise and mean hypotheses. The same module checks the capped threshold, the subevent price and the sufficient bound on the graded remainder. The transfer, the comparisons with the actual setup, (2) and the geometric bounds on f are written and numerical parts of the proof.
