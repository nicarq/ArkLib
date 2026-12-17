# A two-sided bound on the sum of the digit energies

[Main results](argument.md) · [rational bounds](planes.py) · [ten-row substitution](ten_joint.py) · [checks](review.md)

Keep the [earlier full-row comparison](../high/rounding.md). Its labels fix the other eleven S3 rows, its fresh reference digits fill row 9, and its comparison is on a joint measure before selection. At a single candidate the same challenge masks act at all 512 positions. For one position $j$ put
$$
 X_j=(U_j-19152)/M,\quad M=38192,\quad
 R_j=-\sum_i w_i z_i(\mathrm{bal}_{32}(z_i)+1/2),\quad
 V_j=\mathbb E_{\rm digits}W_j .
$$
Here $z$ denotes the unwrapped L3 response, $W_j$ its weighted squared norm and $U_j,H_j$ its weighted low and high energies. The digit expectation fixes labels and challenges, before imposing any success condition. Crucially, $V_j$ uses only the other rows at that position along with the challenges. With $D=114688$,
$$
 1024(U+H)=1025U+W+\sum w_i z_i+2R,\qquad
 |\sum w_i z_i|\le \frac{11250000}{2}+\frac{DW}{2\cdot11250000}.
$$
Subscripts omitted indicate sums over positions. The [mean projection estimate](../high/rounding.md#1-the-quantity-to-control) also works with the **observed** norm. If the weighted mean is nonzero, project once in its fixed direction. Except for a one-sided event of reference probability $e^{-152}$,
$$
 V\le(\sqrt W+\sqrt{304\cdot81685})^2+D\cdot62\cdot85/4
 \le C_0+C_1W,
$$
with $C_1=1.15$ and $C_0=D\cdot62\cdot85/4+(1+1/.15)304\cdot81685$. The zero-mean case is immediate. This uses no guessed ceiling for $W$.

## Sharper signed shift counts

Let $A\subset\mathbb Z/256$ be the signed support of the weight-31 row-9 challenge, so $d(s)=31-|A\cap(A+s)|$ has $d(128)=31$. For $1\le k\le15$ take $B_k=\{s:d(s)\le k\}$ and $r=\lfloor30/k\rfloor$. By subadditivity, each $iB_k$, $1\le i\le r$, contains zero and excludes 128. It has trivial stabilizer, since every nontrivial subgroup contains 128. Apply [Kneser's addition theorem](https://arxiv.org/abs/1303.3539) successively. Writing $N=|B_k|-1$, there are at least $iN$ nonzero shifts with overlap at least $31-ik$. The thresholds are nested. The sum of all nonzero overlaps is 930, so
$$
 N\sum_{i=1}^r(31-ik)\le930 .
$$
Round down to an even count by symmetry. At gap 16 charge all 254 signed displacements other than 0 and 128. This improves the [previous cumulative estimate](../single/argument.md#3-one-mask-cannot-nearly-match-too-many-shifts) by charging every layer and using the full range before 128 can occur.

Use these counts directly in the [cross-term pair bound](../high/rounding.md#3-off-diagonal-prices), giving $\mathbb E R_j^2\le K V_j$. In particular the worst $K$ falls from 3,843 to 2,300. Retain the separate price for frequency pairs from $\{8,24\}$. For the linear moment the same parity calculation and the tangent inequality for a square root give
$$
 |\mathbb E R_j|\le r_0/512+r_1 V_j,\qquad
 r_0=D/4+37P_1(31)\,40000/2,\quad
 r_1=37P_1(31)D/(2\cdot40000).
$$
Here $P_1$ is the [degree-one projection bound](../high/rounding.md#2-fourier-estimates-with-a-linear-or-quadratic-multiplier).

For the low plane there is an additional saving in the matched odd terms of the [single-mask second moment](../single/argument.md#2-two-frequencies-and-a-signed-shift). At signed distance $d=a+b$ there are $2a$ exclusive sites and $b$ common noncancelling sites. For a surviving character every common noncancelling site must pair with a distinct exclusive site. Thus $b\le 2a$. On such a pair one of the two odd outputs is outside $\pm1$ modulo 32. Its magnitude is bounded by $1/(16\sin(3\pi/32))<.54\rho^2$, $\rho=.638$. This saves a factor $.54^b$ relative to $\rho^{2d}$.

Fix the signed displacement. As the first physical site rotates over 128 possibilities the $n=2a$ exclusive sites rotate with it. When the second coordinate wraps, reindex its frequency by negation, preserving the mass for this lift. Each exclusive site visits a nonsingleton in 96 rotations. Let $N$ count the exclusive sites currently in nonsingletons. Its mean is $3n/4$. Every surviving configuration uses $b$ of these in mixed pairs. Two exclusive sites together would kill the character. Each of the $N-b$ remaining sites in pairs gives an extra power of $\rho$. Which sites have this role can change with rotation.

Write $m=n-b$. For $m>0$ convexity on $[b,n]$ and nonnegativity of the extrapolated line below $b$ give
$$
 \mathbf1_{N\ge b}\rho^{N-b}
 \le 1-(N-b)(1-\rho^m)/m.
$$
Use one for $m=0$. The average of the line is $c=\rho^m+(1-\rho^m)n/(4m)$. The sum of products of weights is at most 416 and each product is at most 4. The matched second-moment term for this signed shift therefore admits the additional factor
$$
 \max_{0\le b\le 2d/3} .54^b\min(1,512c/416).
$$
Take $c=1$ at $m=0$. The [calculation](planes.py) checks monotonicity of the resulting price including $\rho^{2d}$ up through gap 31. This correction applies only to the unmultiplied low-plane second moment.

## A common exponential moment

For either tail $\sigma=\pm1$ set $A=\sigma X_j$, $x=Mt$, $s=2t/1025$, $y=\sigma s R_j$, $B=53816$. Then $y^2\le s^2 B W_j$. For $a=1/6$ or $1/5$,
$$
 e^{y-a s^2BW_j}\le e^{y-a y^2}\le 1+y+2a y^2,\qquad
 e^{y-a y^2}\le e^{1/(4a)}.
$$
The derivative of $(1+y+2ay^2)e^{ay^2-y}$ has the sign of $y(6a-1+4a^2 y^2)$, giving the first majorant. For $0<x<L$, take $C=\exp(x\min(A,h))$. The cost of replacing $\exp(xA)$ with $C$ in the product is at most
$$
 J=\frac{3x}{8(L-x)}\exp(xh+1/(4a))\,\mathbb E e^{L(A-h)} .
$$
Apply the [exponential excess inequality](../single/argument.md#1-a-heavy-tail-bound-using-only-the-low-four-bits) to the positive difference. For the last expectation use conditional independence of the modulo-16 residues within a feasible parity pattern. Replace the squared digit by $\max(l,16-l)^2$ for the upper tail and $\min(l,16-l)^2$ for the lower, where $l$ is its residue from 0 to 15. Take the worse parity separately for each of the two weights as computed by the function proxy.

Let $m_0$ bound $\mathbb E C$ and $j_0$ bound $\mathbb E(C-1)^2$. Set $u=xh$. For the ten [conditional-mean bands](../rank/bands.md), let $v_k$ denote the signed moments of $\sigma(U_j-19152)$ under the uniform grid plus their absolute Fourier errors. The odd third central term changes sign for the lower tail, leaving the absolute error untouched. Use
$$
\begin{aligned}
 m_0&=1+x\rho^{31}+v_2 t^2/2+v_3t^3/6+
   \frac{v_4}{(Mh)^4}(e^u-1-u-u^2/2-u^3/6),\\
 j_0&=v_2t^2+v_3t^3+
   \frac{v_4}{(Mh)^4}\left((e^u-1)^2-u^2-u^3\right).
\end{aligned}
$$
For the first line apply the [fourth-order remainder](../row4/concentration.md#two-further-savings). For the second use $(e^v-1)^2=v^2\int_0^1\int_0^1 e^{v(p+q)}\,dp\,dq$. Subtracting $v^2+v^3$ and dividing by $v^4$ leaves an increasing integral. Both majorants are increasing on the positive half-line, hence valid above the clip. On the remaining nine gap classes use the improved second moment $v\ge\mathbb E X_j^2$ above, taking $m_0=1+x\rho^{31}+v(e^u-1-u)/h^2$, $j_0=v((e^u-1)/h)^2$.

Expand $C(1+y+2ay^2)$, use $C\le e^u$ on the quadratic term, then $2(C-1)\sigma R_j\le\lambda(C-1)^2+R_j^2/\lambda$. This gives
$$
 \mathbb E e^{xA+y-a s^2 B W_j}\le A_0+A_1 V_j,
$$
$$
 A_0=m_0+J+s(r_0/512+\lambda j_0/2),\quad
 A_1=s(r_1+K/(2\lambda))+2a e^u s^2 K.
$$
The positive $\lambda$ approximates $\sqrt{K E_0/(512j_0)}$ using the certified band value, $E_0=C_0+C_1 W_0$, $W_0=1100000000$. All choices precede observing the challenges. The code stores $A_1/512$ as the second coefficient.

For a fixed band, the actual majorant for $A_0$ uses absolute Fourier errors for the particular mask. This score is affine and increasing in those errors. The [band argument](../rank/bands.md#one-conditional-mean-bound-per-band) bounds its average on every mask event of mass at least $2^{-b}$ by the certified $A_0$. Thus the mass of failing this single test is at most $2^{-b}$. Take the first passing band in the order $16,32,40,44,46,48,49,50,51,52$, using the preceding rejection allowance as the mass bound. Split the remainder by minimum signed gap, capping it at nine, using also the [run count](../single/argument.md#3-one-mask-cannot-nearly-match-too-many-shifts). In those classes the moment estimate holds pointwise.

## Two tails at the observed raw energy

At fixed labels and mask the independent-position product is bounded by $(A_0+A_1 V/512)^{512}$ by AM–GM. Use this bound for Markov's inequality with **fixed** $V$. Only on the resulting good event combine with the mean-direction estimate in the first section. In particular no moment calculation conditions on a realized value of $W$. Take $P_0$ to be the upward rounding of $A_0+A_1 E_0/512$. Concavity gives
$$
 \log(A_0+A_1 V/512)
 \le\log P_0+\frac{A_1 C_1}{512P_0}(W-W_0)
$$
on the mean-direction good event. Use nine terms of the alternating log series at $1\le P_0<2$. For class mass at most $2^{-r}$ and allocated exponent $k$, add $.694(k-r)$ to the log of the 512-position moment. Divide by $t$, insert the charge $a s^2 BW/t$, and apply the identity and linear bound from the first section. After rescaling by $1025/1024$ this gives the [38 outward-rounded margins](planes.json) about $9815400+W/1024$. Use the maximum margin separately on each side.

Summing the class allowances and the mean exception gives $z=(2^{32}/q)^{8192}(\sum 2^{-k}+2^{-218})$ under uniform setup. Apply [the selection comparison](../high/rounding.md#4-exponential-penalty-and-selection). The total joint mass of either failure and selection is at most
$$
 4096(1.009)(2^{24}z^{11})^{1/12}+2^{-6906}<2^{-175}.
$$
This bound already covers all values of $W$ together.

## Integrating the two planes alongside ten rows

Here we use a separate calculation on the [ten-row experiment](../row4/argument.md#integration-order-and-costs). No union of two large upper tails is required. For each endpoint class and mask band, write $\theta$ for the global tilt and $a',d'$ for the two available position weights in percent from the [position allocation](../trio/argument.md#allocating-the-positions). At each $u=100\theta/a',100\theta/d'$ evaluate the positive-tail majorant with $t=1025u/1024$, $s=u/512$. Choose
$$
 \alpha=\max_u a s^2 B/u,\qquad \beta=\max_u A_1/u .
$$
For position $j$ replace the centered low-plane term by
$$
 Z_j=U_j+H_j-\frac{1025}{1024}19152-\frac{W_j+\sum_i w_i z_i}{1024}
       -\alpha W_j-\beta V_j .
$$
The response moment at tilt $u$ is at most $e^{-u\beta V_j}(A_0+A_1 V_j)\le A_0$, since $A_0\ge1$. The same statement holds for the actual mask score, which majorizes the reference zero-error score and is at least one. In each comparison $V_j$ is computed from the other rows, the candidate and the reference law for one row-9 column. It is fixed when integrating that column. The response term uses no extra setup observation. In particular the blocked and reserved columns from the earlier argument remain excluded in their respective comparisons.

For the two actual scores $g_a,g_d$ and certified scores $G_a,G_d$, apply the [single weighted test](../trio/argument.md#a-common-challenge-band) $a'g_a/G_a+d'g_d/G_d\le a'+d'$. Its failure has mass at most $2^{-b}$ by the same conditional-mean argument. Weighted AM–GM yields the charged response factor $(G_a^{a'}G_d^{d'})^{256/100}$. In the gap classes use the fixed bounds. The [calculation](ten_joint.py) substitutes this factor by dividing out exactly the earlier product of rounded per-position majorants, leaving the earlier upward rounding of the whole product in the numerator. The attached image and partial estimates are unchanged.

On the mean-direction good event add $9576+\beta C_0+11250000/2048$ to the old constant, and use slope
$$
 1/1024+\alpha+\beta C_1+D/(2048\cdot11250000)\le .000989 .
$$
Pay $2^{-184}$ for the mean exception after transfer, the earlier setup and endpoint exceptions, and the [restricted transfer](../row4/argument.md#integration-order-and-costs) in each of 190 cases. The [certificate](ten.json) gives the stated ten-row bound. It is separate from the 38-line result.

For the conditional extension let $Y$ be the 18 remaining image and partial energies, let $X$ be $\sum_j Z_j$ plus the centered ten-row image and partial contributions, and let $\mathcal A$ be the corresponding event of passing setup tests, endpoint class and new common mask band under the same auxiliary uniform measure. The **unproved** extra condition, for every one of the 190 cases, is
$$
 \mathbb E[1_{\mathcal A}e^{\theta X+\theta(Y-2074464)}]
 \le M_{18}(\theta)\mathbb E[1_{\mathcal A}e^{\theta X}].
$$
Here $M_{18}$ is the [centered uniform-grid majorant](../nine/arithmetic.md#centering-and-caps). This is the [earlier weighted condition](../nine/eight.md#an-explicit-sufficient-condition) with the new observable and band tests. Under it the combined bound is $24050000+.000989 W$ with joint exception below $2^{-174}$. Adding 49,152 for the binary suffix fits 24,950,000 when $W\le860311425$. For the [admission conditions](../single/admission.md), including $F_4\le20500000$, adding $(971/1000)^{4096}$ gives a joint class and L4 exhaustion bound below $2^{-173}$. No allowance for missing classes, L3 exhaustion or later folds is implicit.
