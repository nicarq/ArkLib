# Averaging the actual L2 low digits in the original response cost

Use the original $D,D_0,P,V,W_j,a=\alpha V,x,t,S,g,\gamma,\beta_0$ of [the pooled response](../residualrank/response.md) and its ideal shared-setup experiment. Use the corrected one-group, direct fp32 schedule with the 73,231-byte planning size. The root and ordinary query are fixed in advance. This is a written bound with exact arithmetic checks.

## What changes in the sufficient test

On a reached L2 prefix put $E_j=s_j+B_j+L_j$ on each prospective pass. Here $s_j$ is the actual T2 image energy in column $j$, $L_j$ is the actual energy of its two low L2 digit cells, and $B_j$ is the rest. In particular $B_j$ retains the middle, high, opening and binary contributions. Write $C$ for the original ascending rejection table, priced upward to multiples of 50 and constant after its last value. Use indices $i=0,1,2,3$ in physical column order with
$$
 (u_i)=(24710,24940,20120,19890),\quad
 (n_i)=(80,160,32,240),\quad
 (m_i)=(5,4,5,5).
$$
These are the centers, column counts and image cell counts from directl3/images.md. The original pooled image price in column $j$ is
$$
 W_j=\min\left(\sum_{v=1}^{m_i}p_i(e_v),\quad
             m_i p_i(\lfloor s_j/m_i\rfloor)\right)
$$
for the old rounded cell tariff $p_i$ and actual energies $e_v$. Retain this price throughout.

Fix one line of the table. Choose protected columns by the test below. On each protected column replace $C(E_j)$ by
$$
 C_j^*=\max_{0\le l\le28672,\ l\in\mathbb Z}
             \left(C(s_j+B_j+l)-W_j\phi_i(l-9632)\right).
$$
The nonnegative penalty $\phi_i$ is specified below. Leave all other prices unchanged. Form $P^*$ by this substitution alone in the original **pooled** $P$, including its cap, raw pass and disabled branch. Define $D^*$ by replacing the conditional excess in $D$ by
$$
 \left(\mathbb E_{\rm raw}[P^*\mid h_2]-(1-\theta)\beta_0 V\right)_+ .
$$
Keep $x$, its multiplier, the original image charges and all other constants unchanged. The selected-law bound is
$$
 \boxed{\mathbb E[1_{R_2}D]\ \le\ \mathbb E[1_{R_2}D^*]+\delta\cdot 10^{-9}.}
$$
In the table $h$ refers to the coverage test, and $\Delta$ to a guard increment. A dash allows only the T1 branch. “Quadratic” means the polynomial before squaring has degree two. The other lines use the degrees chosen in low_charge.py.

| $h$ | $\Delta$ | $\theta$ | Quadratic | $\delta$ in ppb |
|---|---:|---:|---|---:|
| 8 | 0 | .05 | no | 32 |
| 8 | 600 | .20 | no | 14 |
| — | 600 | .20 | no | 7 |
| 7 | 800 | .40 | no | 7 |
| 6 | 800 | .40 | no | 921 |
| 7 | 1000 | .60 | no | 34 |
| 5 | 600 | .40 | yes | 1029 |
| 4 | 0 | .40 | yes | 22210 |

For every protected column and every image realization,
$$
 B_j\le u_i+\Delta-9632\quad\Longrightarrow\quad C_j^*\le\alpha W_j .
$$
Thus the non-low guard at $\Delta=600$ is respectively 15678, 15908, 11088, 10858. If every column is protected and obeys its guard on every pass then $P^*=0$. The comparison itself needs no such hypothesis. It holds for arbitrary fixed roots even when the set of protected columns is empty. It pays for removing the low digit price on those columns. It leaves a pooled expectation over the actual non-low energies, images and any unprotected prices. It gives no universal small bound on that expectation or the separate image deviations.

## Which channels can be used

The low pair in column $j$ consists of channels $p=171j\bmod512$ and $p+512$. This follows from the three consecutive 128-coordinate planes in moving/history.hpp, function randomResponse, and $3\cdot171=1\bmod512$. Use the following test on each channel before reading the setup.

* For $0\le b<12$ and $z=1024b+p$ with $\lfloor z/16\rfloor=0\bmod3$, the L1 low cell comes from column $c=\lfloor z/48\rfloor$. Use this channel if any of its four choices has $h_c\ge h$, with $h_c$ from [the slot estimate](activity.md). This test uses just the fixed root. The dash setting omits this branch.
* Otherwise use the channel if it has a live T1 half at $15808\le1024b+p<29696$. Its S1 row is $\lfloor(1024b+p-15808)/128\rfloor\le108$. “Live” has the meaning in shifts/argument.md. It is determined by the fixed input and early setup-independent coins, including the prospective L0 draw. Choose the first such cell.

Protect a column if both channels qualify. One may also take a subset of qualifying columns. A channel known to be identically zero may be treated as qualifying because the penalty estimate drops that channel's nonpositive deviation before the convex comparison. For that variant use the nonnegative convex hull directly at zero in the argument below.

Four active T0 rows suffice if their indices include $11,58,104,151$. Their eleven-slot runs starting at $16768+11r$ straddle the row boundaries 66, 68, 70, 72 in S1, so rows 65 through 72 are live. Every channel reads one of those eight via T1. Many other sets work.

A count alone also suffices. For a given $p$ the four candidate L1 columns differ by multiples of 64. Each reads 44 T0 slots. Together the four lists involve 176 distinct root rows. Adjoin the root rows that would activate any T1 row tested at that $p$. The minimum union size over the 1,024 channels is 273. Failure of the test requires at most $4(h-1)$ active rows in the union. Hence $752+4(h-1)$ active root rows guarantee all columns are protected. In particular $h=8$ needs at most 780. low_controls.py enumerates the read sets from the forward placements independently of the reverse-index calculation.

## A conditional moment from one channel

Write $m_b$ for the L2 signed masks, drawn once per block and reused across all channels. Write $P_{\rm pack}$ for the map in law/prefix.hpp and $x_{bp}$ for the logical cell. At a fixed prefix
$$
 z=\sum_b m_b*P_{\rm pack}x_{bp},\quad
 X=\sum_{j=0}^{127}w_j(d(z_j)^2-43/2),\quad
 d(v)=((v+8)\bmod16)-8,\quad
 w_j=2-1_{4\mid j}.
$$
Convolution is negacyclic of length 128. The bound $30\cdot31\cdot16<q/2$ permits ordinary integer arithmetic. Extend the residue calculation across stops on a prospective L2 draw. We have $-4816\le X\le9520$ and $L_j=9632+X_1+X_2$ in a low pair. The common reference $X_*$ uses 128 independent uniform balanced radix-16 digits.

Put $q=2^{32}-99$, $T=251/250$, $\rho=(2^{32}/q)^{1024}$. Let $G$ require only the local T1 half surjectivity events needed in the comparison. The joint raw exception is at most $218\cdot2^{-289}$ by shifts/argument.md, including the ordinary row exceptions. No simultaneous uniformity of the halves is needed. The claim used below is
$$
 \left\|1_{\rm used\cap G\cap R_2}
       \left(\mathbb E_m X^n-\mathbb E X_*^n\right)\right\|_2
 \le \sqrt T\, b_n,\qquad 0\le n\le16 .
 \tag{1}
$$
Here $b_n$ is error(n,h) in tailsingle.py for the L1 branch and error(n,-1) for T1. Restrict “used” to the branch being bounded. For a fixed root and channel the decision to use L1 is deterministic. Otherwise the T1 choice may depend on the L0 coins. Fix these early coins for the single-source estimate, then integrate them. The raw version of (1) omits $\sqrt T$. This follows because the first-passing comparison is applied to a nonnegative squared norm before any Fourier expansion.

### L1 marginal

For an L1 low cell with $h$ active slots, every nonconstant character of the logical input modulo 16 has raw bias at most $\epsilon_h=$ bias(h) of singlelow.py. For labels with some coefficient indivisible by eight, the sign contraction proof in [the slot estimate](activity.md) applies directly. After normalizing the labels the denominators in the absolute cosine are $2,4,8$. Here the amplitude is one, with no parity dependence. Remove the selection factor $T$ from contraction(h). The masks at the chosen slots belong to distinct S1 rows and the other masks have modulus at most one after fixing the tape. For this marginal use low residues extended across L1 failures.

For pure parity take a lane with a nonzero binary filter of span at most seven. On the comparison grid for one active T0 slot its parity coordinates are independent and fair by shortspan/openings.md. At most 512 raw words enter the slot. For a fixed input, square the absolute value of the support average by introducing two mask indices in its algebraic sum. On the grid, orthogonality in the chosen lane forces the support difference to be divisible by $(Y+1)^{121}$ in the binary cyclic ring. The squared average on the true marginal is therefore at most
$$
 z_0=(2^{32}/q)^{512}\operatorname{collision}(121).
$$
At $h=1$ take $\sqrt{z_0}$. For two or more slots retain two and apply Cauchy to their two marginal bounds to get $z_0$, allowing identical T0 images. This yields the claimed raw bias after taking the larger parity or nonparity bound and rounding up.

### The actual L2 mask average

For a nonconstant character of $z$ modulo 16 with label vector $a$, set $v=\min_j v_2(a_j)\in\{0,1,2,3\}$. Let $k$ count the attaining coordinates. Bound all but the chosen block by one at fixed prefix. The remaining factor is $\psi(x)=\mathbb E_m\chi(a,m*P_{\rm pack}x)$. Its squared modulus is a sum over two mask indices $m,m'$. The input frequency is
$$
 P_{\rm pack}^{\,T}G(a)(m-m')\pmod {16}
$$
where $G(a)$ denotes the transposed convolution, up to reflection. On the full independent digit grid the square averages to the probability $p$ that this frequency is zero. The L1 marginal above charges at most $p+\epsilon_h$. On a T1 half drop every other restriction before applying its own local uniform projection, then dominate the nonnegative square by $\rho p$. This gives the raw second-norm charges $\sqrt p+\sqrt{\epsilon_h}$ and $\sqrt{\rho p}$, respectively. The second mask index expands a square. The execution always uses the original shared masks.

Let $\nu$ be the order at $Y+1$ of the binary polynomial of $a/2^v$. The ring argument of foldlaw/argument.md makes $\pi=1+Y$ prime in $\mathbb Z[Y]/(Y^{128}+1)$, with $\pi^{128}$ associated to two. The normalized order $\nu<128$ is preserved by reflection. The singleton and sum-difference blocks of the packing imply $P_{\rm pack}^{\,T}y=0\bmod16$ only if $y=0\bmod8$.

* At $v=0$ this forces the mask difference to have order at least $384-\nu\ge257$. Thus the masks coincide modulo four and agree exactly. Charge $2^{-129}$.
* At $v=1$ it forces order at least $256-\nu\ge129$, hence the same support. Charge $2^{-98}$.
* At $v=2$ charge the probability of a support difference divisible by $(1+Y)^r$ for $r=128-\nu$.
* At $v=3$ use the exact rank $s$ of the binary map $P_{\rm pack}^{\,T}G(a/8)$. The image of $G$ is the ideal $(1+Y)^\nu$. Its orthogonal complement under the coefficient pairing is $(1+Y)^r$ since reflection preserves this ideal. Consequently $s$ is the rank of the packing columns reduced modulo $(1+Y)^r$. binary_low.py computes this in the polynomial quotient. low_controls.py recovers it by projecting the translates of $(1+Y)^\nu$ directly.

### Computing the support charges

Let $A(n,r,j)$ count length-$n$ binary words of weight $j$ divisible by $(1+Y)^r$ for powers of two $n$. Put $n=2m$. At $r\ge m$ the halves coincide and the half is divisible by $(1+Y)^{r-m}$. At $r<m$ the XOR of the halves is divisible by $(1+Y)^r$. Given an XOR of weight $i$ choose the unequal bits in $2^i$ ways and choose $t$ equal ones in $\binom{m-i}t$ ways for total weight $i+2t$. These are the code(n,r) recurrences.

For a specified difference of weight $2j$ the number of ordered supports of size 31 is at most
$$
 U(2j)=\binom{2j}{j}\binom{128-2j}{31-j}
$$
and is zero above 62 or at odd weight. Thus collision(r) may use $\sum_j A(128,r,2j)U(2j)/2^{196}$, capped by one and $2^{128-r}/2^{98}$. These bounds permit a proper initial colex segment of the possible supports.

For any binary rank $s$, project the kernel injectively to $128-s$ coordinates. A projected word of weight $j$ has original even weight at least $j+(j\bmod2)$ whenever it contributes. Since $U$ decreases on even weights, a valid probability ceiling is
$$
 2^{-196}\sum_{j=0}^{62}\binom{128-s}j U(j+(j\bmod2)).
$$
Also use the dimension cap and two product upper bounds. Each support law is dominated by Bernoulli $\tau=31/128$ at density $D=2^{-98}\tau^{-31}(1-\tau)^{-97}$. Fix one support and compare the other, or compare both and use their XOR. The $s$ pivot probabilities give $D(1-\tau)^s$ and $D^2(\tau^2+(1-\tau)^2)^s$. Take the least valid ceiling.

When $v=3$, $k=2$ and $\nu=64$, the binary convolution is the sum of two opposite shifts. Applying the packing transpose gives 16 disjoint equalities on pairs of difference bits, 16 disjoint even-parity tests on quadruples and 32 free bits. This follows by identifying positions 64 apart in the 32 singleton and 48 paired readouts. The direct check covers all shifts. Replace the kernel counts by the coefficients of
$$
 (1+t^2)^{16}(1+6t^2+t^4)^{16}(1+t)^{32}
$$
when this improves the ceiling.

### From labels to moments

For $X^n$ sum over partitions of the $n$ factors according to positions. With distinct-site multiplicities $r_1,\ldots,r_a$ and multiplicity counts $m_j$, the combinatorial factor is $n!/(\prod r_i!\prod m_j!)$. Each factor contributes the Fourier coefficients of $(d^2-43/2)^{r_i}$ on 16 points. They are real by evenness. singlelow.py uses the outward cosine intervals from [the cosine calculation](../residue/verify.py). The all-zero label gives precisely the reference moment, with distinct sites respected.

For an absolute upper bound on the remaining labels, sum weights without requiring positions to differ to obtain $W_r=32+96\cdot2^r$ at each site. At fixed minimum valuation $v$, split the Fourier mass into frequencies divisible by $2^{v+1}$ and those of valuation exactly $v$. Multiply the latter by a formal variable. The coefficient of degree $k>0$ in the product selects $k$ attaining sites. This is absolute(n). Distinctness remains necessary for classifying actual labels.

For a given order $\nu$ there are $A(128,\nu,k)-A(128,\nu+1,k)$ binary words on those $k$ sites. The normalized weight of a given assigned site is bounded by $2^r/W_r\le1/96$. The fraction of the enlarged nonnegative sum belonging to that order is therefore at most
$$
  k!\left(A(128,\nu,k)-A(128,\nu+1,k)\right)/96^k.
$$
These fractions also sum to at most one for the actual distinct assignments. Fill the largest charges $\sqrt p$ first up to these ceilings and total mass one. The resulting loss(v,k) is checked a second way by the threshold upper bound $t+\sum_\nu c_\nu(\sqrt{p_\nu}-t)_+$ with the displayed caps $c_\nu$. Combine the loss with the L1 bias or T1 density as appropriate and apply the norm triangle inequality. This proves (1) with the exact integer ceilings printed by the scripts.

## Converting the moments to a price

For band $i$ use an integer polynomial $f_i$ as generated in low_charge.py. The choice uses monic orthogonal polynomials $p_d$ of the reference $X_*$, obtained by rational Gram-Schmidt. For degree $d$ and integer $t_0$ use
$$
 \sum_{k=0}^d p_k(x)p_k(t_0)/\mathbb E p_k(X_*)^2
$$
divided by its leading coefficient and rounded to nearest integers. Only the final coefficients matter. For example the $\Delta=600$ nonquadratic line uses the following lists, in ascending degree.

| Band | Coefficients of $f_i$ | $10^{12}\mu_i$ |
|---|---|---:|
| 0 | −67835720, −222913, 659, 1 | 122698455 |
| 1 | 13002927260, −283421144, −434526, 905, 1 | 41361454 |
| 2 | −481951743789, −1230771408, 4875539, 7498, 1 | 189902781 |
| 3 | −419413613212, −1116559610, 4195397, 6663, 1 | 187118622 |

Take the polygonal lower convex hull $H_i$ of $(0,0)$ and the points $(k,f_i(k)^2)$ at integers $1\le k\le9520$. It is nonnegative, with nonnegative increasing slopes. Extend it by zero to the left. Set
$$
 \phi_i(r)=\kappa_i\lfloor H_i(r/2)\rfloor,\qquad
 \mu_i=\kappa_i\mathbb E f_i(X_*)^2 .
$$
The value at $r\le0$ is zero. Jensen applies before flooring, giving
$$
 \phi_i(X_1+X_2)\le
 \tfrac12\kappa_i\left(f_i(X_1)^2+f_i(X_2)^2\right).
$$
For a structurally zero channel use $H_i(-4816)=0$ directly in the right side. This works even without a comparison for its squared polynomial.

Here are the finite inequalities choosing $\kappa_i$. The convex guide before upward rounding in directl3/images.py implies
$$
 W_j\ge m_i(p_i(x)-1)=w_x>0,\qquad x=\lfloor s_j/m_i\rfloor .
$$
Indeed Jensen applies to the sum of unrounded prices, and the other term in the minimum also covers this quantity. For each $0\le x\le14336$ use the upper endpoint $s=m_i(x+1)-1$. For step number $l>0$ the least energy giving that step is $50l-49$. Compute the positive fraction
$$
 \left(C(50l)/w_x-\alpha\right)_+
$$
and its onset $50l-49-s-u_i$. Take the cumulative maximum over all $x,l$ with onset at most $r+\Delta$. At $r=0$ this maximum is zero. For $1\le r\le19040$ divide each positive maximum by $\lfloor H_i(r/2)\rfloor$, checked to be positive there. Use the largest quotient for $\kappa_i$, rounding $\mu_i$ upward to the next $10^{-12}$. This is wall and coverage in low_charge.py. The independent check in low_controls.py enumerates every step, then every possibly contributing $x$. By monotonicity this establishes for all actual image values
$$
 C(s_j+u_i+\Delta+r)\le W_j\big(\alpha+\phi_i(r)\big),\qquad
 -9632\le r\le19040 .
$$
Substitute $r=l-9632$ in the definition of $C_j^*$ to prove the guard implication.

On a protected column put $F_j=\mathbb E_m \phi_i(X_1+X_2)$ on the full prospective L2 draw, including failed proposals via the low residue extension. Write $f_i^2=\sum_r a_r x^r$. Equation (1) and the triangle inequality give
$$
 \|1_{\rm protected\cap G\cap R_2}(F_j-\mu_i)_+\|_2
 \le e_i=\kappa_i\sqrt T\max_{\rm branch}\sum_r|a_r|b_r .
$$
The maximum here is over the two allowed single-channel estimates. Each channel has a fixed branch type given the root, although the T1 slot on that branch can depend on the L0 coins. The bound uses the average of two such estimates for a pair, capped by their maximum. No joint rank is required.

On a good reached prefix the definition of $C^*$ and the unit Lipschitz constant of the capped positive part give
$$
 \mathbb E_m P\le \mathbb E_m P^*+\sum_{\rm protected} W_j F_j .
$$
Subtract $\beta_0 V$ and bound the positive part by the corresponding residual plus $\sum W_j(F_j-\theta\beta_0)_+$ on protected columns. Since $\mu_i<\theta\beta_0$,
$$
 (F_j-\theta\beta_0)_+\le
 \frac{(F_j-\mu_i)_+^2}{4(\theta\beta_0-\mu_i)} .
$$
Use $W_j\le m_i p_i(14336)$, the original multiplier at most $5\gamma/g$ and $P\le S$ on the exceptional histories. The final fee in probability units is
$$
 \frac{5\gamma}{g}\left(
 ST\cdot218\cdot2^{-289}+
 \sum_i n_i m_i p_i(14336)
     \frac{e_i^2}{4(\theta\beta_0-\mu_i)}
 \right).
$$
This is the selected comparison at the start of the note. An identical common fallback may be applied to both sides before integrating, since taking the minimum with a fixed cap is nondecreasing and 1-Lipschitz.

## A separate raw bound by clipping

The raw diagnostic $D_0$ takes its positive part inside the proposal average. For this diagnostic keep its original formula and replace only $L_j$ by $\min(L_j,9632+t)$ on protected columns to define $D_0^{(t)}$. Always $\max \Delta C=J=712260113$. The reduction in a column's price on clipping is at most
$$
 \frac J{50}(X_1+X_2-t+49)_+
 \le\frac J{100}\sum_{a=1}^2(2X_a-t+49)_+ .
$$
The extra 49 covers the upward step even for a one-unit reduction. The real price difference is zero when clipping is inactive. For an integer polynomial $f$ with no zero above $(t-49)/2$, set
$$
 c_f=\max_{(t-49)/2<x\le9520,\ x\in\mathbb Z}
      \frac{2x-t+49}{50f(x)^2}.
$$
Use the raw version of (1), Cauchy and the degree-$d$ monic orthogonal polynomial rounded to integers. The raw fee in ppb is at most
$$
 10^9\cdot218\cdot2^{-289}+
 Jc_f\left(\mathbb E f(X_*)^2+
 \max_{\rm branch}\sum_r |[x^r]f^2|\, b_r\right).
$$
Here the factor 512 cancels against $S=512\cdot10^9$. For the nondash lines the error coefficients for the L1 bound dominate their T1 counterparts at the degrees used, as checked directly in low_controls.py. For known zero channels discard their nonpositive terms. The following ceilings bound $D_0-D_0^{(t)}$ in ppb.

| $h$ | $t$ | Degree | Fee |
|---|---:|---:|---:|
| — | 4400 | 8 | 1783 |
| — | 5000 | 8 | 110 |
| — | 6000 | 8 | 4 |
| 8 | 6000 | 5 | 2492 |
| 11 | 5000 | 6 | 6933 |
| 11 | 6000 | 6 | 666 |

These fees concern the actual pooled diagnostics. Clipping or replacing a price is solely an analytic comparison and makes no change to any transmitted word.

## Checks

Run `bash lowcost/check.sh` from the research directory. [The price generator](tariffs.py) reconstructs all 2,851 levels and four tables directly from [the archived prices](../directl3/images.py) in a temporary directory. The digest fixes the levels and every entry of each table. [The slot control](source_controls.py) independently checks the masks. binary_low.py, tailsingle.py and low_charge.py print the exact ceilings and search data. low_controls.py runs the independent checks and prints the table entries. It verifies the binary recurrence by enumeration up to length 16, every packing rank, the opposite-shift case, the forward schedule placements, the alternative partition recurrence and threshold comparison through degree 16, the clipping inequality on every site input, every relevant price step and the hull by merging adjacent slope violations. It rejects a relative reduction of one part in a thousand in each selected scale. See the corresponding log files. These numerical checks do not formalize the probability arguments.
