# Bounding the actual L3 rejection probability

## Experiment and target

Use the [direct 30-variable fp32 experiment](../historymass/README.md#experiment) with $q=2^{32}-99$. Fix the admitted root and ordinary query before drawing the ideal setup and coins. Keep all reused addresses equal. Let $R_i$ mean reaching stage $i$ before its search, with the original mass. Fix a reached history $h$ before L2 search, including $S_2$ and the actual 300 images $T_2$. Integrate one fresh L2 proposal and one shared opening point, extending unused draws through stops. The support in each of the 30 independent blocks is uniform on the first $2^{98}$ colex ranks at weight 31. The same 930 fair signs drive every column after the supports are drawn.

Write $q_3$ for the failure probability of one fresh coefficient draw at a reached L3 history and $H_3$ for reaching L3 and exhausting all 4,096 attempts. Put $\rho=.98$ and $B'=\Pr[R_3,q_3>\rho]$. The [signed-tail price](../slices/support.md#exact-comparison-for-the-signed-tail) $C$ rounds energy up to a multiple of 50, uses $N=512$, $U=10^9$, and caps at $NU$ starting at 142,500. It includes the colex restriction, rotations and first excluded integers 496 and $-529$. With $E_j$ the actual energy of physical column $j$ across the twelve rows,
$$
 q_3\le \frac1N\sum_j C(E_j)/U,\qquad
 \Pr[H_3]\le B'+\rho^{4096},\qquad \rho^{4096}<2^{-119}.
$$
This targets actual rejection. The probability of receiving no positive label in the [six sufficient tests](../historymass/columns.md#charging-the-designated-cells-under-the-reached-law) may be larger. Their joint failure need never be inferred from a marginal law.

Let $p(h)$ be the joint probability on the prospective L2 draw of passing, reaching L3 and getting $q_3>\rho$. An upper bound uniform in the L2 candidate index is enough. The [first-passing comparison](../residue/argument.md#first-passing-proposal-and-l3-attempts) gives
$$
 B'\le (200/199)\int_{R_2}p(h)\,dP(h).
$$
The candidate energy inequality used below applies at every successful index. The geometric comparison uses the same fresh point across attempts and the rejection probability bound before selection. It also applies to a nonnegative cost of a successful candidate in place of the indicator. No probability is divided by the chance of reaching a stage.

## Keeping two harmonics of the carried middle digit

Use the [source moments](../score/digits.md#what-the-column-certificate-means) from [bounds](../score/cubic.py). A pair has 256 rows with weights 1 at indices divisible by four and 2 elsewhere, so $\sum w_i=448$ and $\sum w_i^2=832$. In column $j$ use pair $r=171(j-d)\bmod512$ for each digit plane $d=0,1,2$. The image contribution is
$$
 c_j=\sum_{3312\le t<5712,\ t\bmod512=j} x_t
$$
for the actual packed image energies $x_t$. The source center $u_j$ already includes the partial opening center for $j<240$ and the binary cap on $80\le j<272$. The existing fourth-root bound $w_j$ is for $Y=X+A+Z+D$ with low proxy $X$, middle first harmonic $A$, high proxy $Z$ and the shared opening deviation $D$. All moments here are under the raw proposal law at this $h$. The physical comparison is only required on a pass.

On a low pair passing the [two parity checks](../slices/support.md#a-deterministic-test-for-a-pair), each with minimum 500, the exact low cost is $9632+X+\Pi$ with $\|\Pi\|_4\le 129793^{1/4}<19$. Subtract 224 from $u_j$ and add 19 to the fourth root. If the test fails one can keep the old $9856+X$ upper bound, omitting both changes.

For each middle scalar $z$ let $y$ be its balanced base-16 middle digit after the low carry. On either parity grid of 128 points write
$$
 y^2-43/2=h_1(z)+h_2(z)+r'(z)
$$
using the conjugate mode pairs $\pm1$ and $\pm2$ in $\exp(\pi \mathrm i k z/128)$. Write $A,B,R'$ for the corresponding weighted sums. The exact middle cost is $9632+A+B+R'$. [Interval checks](spectral.py) use the [earlier rational trigonometric bounds](../residue/verify.py). They give amplitude squared at most 44.4 for $h_2$ and $|r'|\le10.51$ on both grids. In particular $|R'|\le4710$.

### Second moment of the remainder

The squared residual $(r')^2$ has constant term at most 15.28. Its first coefficient has nonpositive real part on each grid. Given the supports the parity is fixed and the expected first character is a real product of nonnegative cosines because each entry has magnitude at most 16. The pair of second modes has total amplitude at most 23 and all remaining modes at most 466 in total. For the latter we use their common maximum character bound. The amplitude bound on the full group holds on each parity grid, and the same maximum over frequencies is used after averaging supports. To justify this last step, the absolute spectra on the two grids agree termwise. The map $2j\mapsto2j+1$ preserves the carried middle digit, translating each grid Fourier mode by a fixed phase. Subtraction of the first two mode pairs commutes with that translation.

Consequently the [old diagonal estimate](../harmonics/phase.cpp#L40)
$$
 \min(282,38+23\Phi_2+466\Phi_{\ge3})
$$
drops by at least $22.72$. Here $\Phi_2$ and $\Phi_{\ge3}$ are the same upper estimates as before. Indeed $10.51^2\le282-22.72$ and $15.28=38-22.72$. On distinct indices the old absolute-frequency bounds still apply, since removing a mode deletes nonnegative terms from the majorant and the cap 282 remains valid. Use $v_j$ from the full termwise sum with upward rounding in [phase.cpp](../harmonics/phase.cpp#L105), before any alternative bound. Then
$$
 \mathbb E(R')^2\le v_j-832\cdot22.72\le12714 \quad\text{if }v_j\le31617 .
$$
Subtracting this saving from an arbitrary bound on the old second moment would require separate justification.

### Fourth moment of the second harmonic

Use the signed-rotation rows and weights $\rho_s=245,190,0$ for shifts 0–120, 121–125 and 126–127 in each block in the [colex loss comparison](../harmonics/argument.md#loss-for-signed-rows). Define
$$
 F(x,y)=400000(x^2+y^2+6xy)-1000(x+y)^4,\qquad
 P(x,y)=\exp\left(-\sum_s\rho_s F(x_s,y_s)/10^{12}\right).
$$
In this formula $F$ acts on entries and $P$ acts on signed rows. For the sum $t$ of four signed entries, $|t|\le64$. The [129 integer checks](spectral.log) give
$$
 10^9(1-|\cos(2\pi t/128)|)\ge400000t^2-125t^4 .
$$
The [pairLoss and matchingExp inequalities](../harmonics/Harmonic.lean#L14) therefore apply with $a=400000$ and $b=125$.

Over ordered row indices $i,k$ and formal signs use weight $w_iw_k/4$, excluding the same index with opposite signs. Let $L$ sum the character upper bounds $\Phi(2x+2y)$ and $P_2$ sum $P(x,y)$ under those weights. Expand the fourth power as in the [first harmonic proof](../harmonics/argument.md#four-first-harmonics). Formal phases have modulus one and a cancelled pair has exactly cancelling phase. Two cancellations cost at most $3\cdot416^2$, one costs at most $6\cdot416L$, and in the absence of any cancellation the three perfect matchings give a total bound $P_2^2$. Only nonnegative upper bounds are factored. Thus
$$
 \mathbb E B^4\le44.4^2(3\cdot416^2+3\cdot832L+P_2^2)<180^4
$$
when $L\le.001$ and $P_2\le16$.

[second.cpp](second.cpp) uses the circular deletions for the two shift ranges on signed costs. A negative matching lower bound disables the test. It uses the existing [phase fees](../powers/fees.txt) and the upward exponential table on the floored decay argument. Translation and relative sign cover each rotation, including lag 64 and the half weight on the diagonal. [Independent controls](controls.py) enumerate both orders and all 128 lags at three pairs, then compare translated costs explicitly. On missing tests one may use $|B|\le448\sqrt{44.4}$ or a direct deterministic energy bound.

## A conditional test

Set $s_j=c_j+u_j-224$ for the two successful tests. Let $e_j$ be $s_j$ rounded up to a multiple of 50 and clamped to $[36000,54000]$. Let $V_j$ bound the new second moment, $Z_j=|Y+B+\Pi|+(s_j-e_j)_+$, and $W_j=w_j+180+19+(s_j-e_j)_+$. The triangle inequality gives $\|Z_j\|_4\le W_j$ without independence. Thus on a pass and in expectation respectively,
$$
 E_j\le e_j+|R'|+Z_j,\quad
 \mathbb E L_j\le M_j,\qquad
 L_j=U(R')^2+k Z_j^4,\quad M_j=UV_j+k W_j^4 .
$$
Use $k=5$ in columns below 240 and 6 elsewhere. Take $M_*=12714U+k W_*^4$ with $W_*=1419$ and 1299 respectively. These are normalization constants. Larger moments can be charged through $M_j/M_*$.

For a nonnegative gap $g$, [penalty](direct.py) bounds from below
$$
 \min_{0\le z\le\min(g,4710)} Uz^2+k(g-z)^4 .
$$
The derivative divided by two is $Uz-2k(g-z)^3$. At the upper boundary use it directly if nonpositive. Otherwise bracket its zero by consecutive integers, evaluating the square at the lower endpoint and the fourth power at the upper. If an energy exceeds $e_j+g$, the penalty applies even when $|R'|>g$ by truncating that argument to $g$.

With $\pi_0=19/5000$ the [finite certificate](direct.py) checks all 1,407,900 inequalities for the 722 center and column-type combinations. For each $g=0,50,\ldots,142500-e_j-50$ it checks
$$
 C(e_j+g+50)/U\le a_j+\pi_0 b_j\,\mathrm{penalty}(k,g)/M_* .
$$
The coefficients are the integers returned by `support_line` divided by $U$. The first interval includes all smaller energies and the last covers the constant tail. One can always substitute a deterministic price bound for $a_j$ and set $b_j=0$, even using 512 if needed.

Write $A_0=\operatorname{avg}_j a_j$, $B_0=\operatorname{avg}_j b_j M_j/M_*$ and $Q_0=A_0+B_0$. Multiply the price inequality by the event defining $p(h)$. Drop the event from the nonnegative $L_j$ term only. Then
$$
 p(h)(.98-A_0)\le .0038 B_0 .
$$
If $Q_0\le.98$ and $A_0<.98$, this gives $p(h)\le.0038$. With $M_j\le M_*$ it suffices that both energy inequalities below hold.
$$
 \operatorname{avg}_j e_j\le44850,\qquad
 \operatorname{avg}_j(e_j-45000)^2\le2000^2 .
$$
Indeed, the verified table prices for $x=(e_j-45000)/1000$ satisfy
$a_j+b_j\le.894+.078\,1_{j<240}+.162x+.017x^2$
and $a_j\le.650+.100x+.0135x^2$. This last criterion uses those table prices throughout. With transfer and the small power the conditional exhaustion bound is below .00382.

The [priceExcess inequality](Direct.lean) uses $0\le p(h)\le1$ to give
$$
 p(h)\le .0038+\frac{.0038(Q_0-.98)_++ .9962(A_0-.70)_+}{.28}.
$$
For example, integrals of the respective positive parts on $R_2$ of at most .012 and .000004 give exhaustion at most .003997074. No frequency assumption on good histories is used to derive the inequality. These integral conditions are open.
