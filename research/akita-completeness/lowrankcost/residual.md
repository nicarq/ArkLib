# The remaining low-row charge for arbitrary fixed requests

Use the [price calculation](../pairmass/reduction.md#averaging-over-honest-histories) with the same eligibility $G$, price weights $c_j$, remaining gap $r$, and $N=512$. In particular the [mixed test](../pairmass/shared.md#mixed-mask-terms) requires
$$
 71710402\,\overline c^{\,2}\le4\cdot10^6
$$
using even the permitted maximal weights. We use this allowance differently. The resulting inequality replaces the earlier residual. It does not imply the old absolute envelope was small.

## All parity terms fit even with complete dependence between columns

Within one physical cell let $x_b$ be its 128 parity bits in block $b$. At lag $t$ let $w_b(t)$ be the Hamming distance between $x_b$ and its circular shift by $t$. Signs disappear modulo two. For any nonzero lag the label pair $4,4$ in the explicit $D_2$ test gives
$$
 245\cdot16\sum_b w_b(t)\ge784000000/256=3062500,\qquad
 \sum_b w_b(t)\ge782.
$$
By comparing the first and third bits through the middle bit, or its complement, $w_b(2t)\le2\min(w_b(t),128-w_b(t))$. Thus when $t\ne0,64$, the sum of these minima is at least 391. If all three [support-bias tests](../fourrows/residual.md#direct-tests-on-a-realized-prefix) failed, the sum would be at most $27+13+28\cdot9=292$. Therefore the absolute expectation of the product of parity signs is at most $2^{-18}$. This uses the full colex law on each block, with both parities computed on the same support.

Charge all diagonal and half-turn terms by one. Each has total fourth weight $32+96\cdot16=1568$ per cell. Bound the other ordered terms by their total squared weight $416^2$ times the small bias. Adding the two cells by Cauchy gives
$$
 E_h P_j^2\le K_P=4\cdot42^2(2\cdot1568+416^2/2^{18})=354116385/16.
$$
Hence $|\operatorname{Cov}_h(P_j,P_l)|\le K_P$ for any columns. Cross-column XORs need no rank or distance assumption.

For $F_j$ the [one-column gaps](../pairmass/shared.md#mixed-mask-terms) are at least 28000 on the nonconstant low square and 24000 on the low times leading term. Averaging the absolute conditional sign expectation over supports gives at most
$$
 (42\cdot448)^2 e^{-28000^2/4096000}
 + 2(42\cdot448)(27\cdot448)e^{-24000^2/4096000}<10^{-30}.
$$
The absolute value is taken after the signs are averaged. Multiplication by a parity sum depending only on supports costs at most $C=34944$ times this bound. Both mixed covariances of $P,F$ and the product of the two $F$ means together cost less than one in unscaled units. Consequently for distinct columns
$$
 10^{12}|\operatorname{Cov}_h(U_j,U_l)|\le K_P+1+|E_h F_jF_l|.
$$

## Pay for this with the existing mixed allowance

Write $B_j=378\cdot832+P_j$. Conditional on the supports, $E_{\rm signs}A_l^2=a_0+N_l$ with $a_0=416\beta^2$. Every noncancelling term has nonnegative real expectation, and the earlier mixed test gives $E_h N_l\le100$. Since $|B_j-E_hB_j|\le2C$, the covariance with $A_l^2$ is bounded above by $2C\cdot100$. The constant $a_0$ cancels exactly. The prior error for replacing $X_j^2$ by $B_j$ is at most $1+285000$, and the prior absolute bound on $\operatorname{Cov}_h(X_jA_j,A_l^2)$ is 285100. Hence
$$
 10^{12}\left(\operatorname{Cov}_h(U_j,V_l)+\operatorname{Cov}_h(V_j,U_l)\right)
 \le K_M=2(2C\cdot100+285001+2\cdot285100)=15688002.
$$
This is a one-sided bound as required by the price. The square of the first harmonic against itself, $C_V$, is still separate.

## Remove terms by their actual phase

For a term of $F_jF_l$ write $a_\tau$ for its absolute coefficient and $Z_\tau$ for [the product of the signed-mask expectations in modulus](collision.md#one-target-per-term). For the actual 256-grid phase $v$ use
$$
 L_\tau=\sum_{b,s}\rho_s(1-|\cos(\pi v_{bs}/128)|),\qquad
 (\rho_{0:121},\rho_{121:126},\rho_{126:128})=(.245,.190,0)
$$
with half-open ranges. The [colex calculation](../powers/argument.md#two-facts-about-the-colex-law) gives $Z_\tau\le e^{-L_\tau}$. Fix a cutoff $t\le26$. For covered terms let $H_\tau$ mean that [one local projection](projection.md#local-test) meets the missing-bit budget $h_*$. Put
$$
 \begin{aligned}
 S_{jl}&=\sum_{\tau:\ H_\tau,\ L_\tau<t}a_\tau Z_\tau,\\
 D_{jl}&=\sum_{\tau:\ \neg H_\tau,\ L_\tau<t}
             a_\tau(Z_\tau-e^{-t})_+ .
 \end{aligned}
$$
One can replace $Z_\tau$ by $e^{-L_\tau}$ in $D_{jl}$ for an upper bound. Alternatively the exact value in each block follows from the colex layers by multiplying the forced cosines and averaging the elementary symmetric product over the free sites. No factor uses independently drawn masks for two columns. Then
$$
 |E_h F_jF_l|\le T^2 e^{-t}+S_{jl}+D_{jl}.
$$

There is a further saving in the coefficient mass of terms with $L_\tau<t$. Fix the other column and a second low index and label, or a leading index and label, in this column. Vary the first low output and its label among distinct-output terms. Every phase with loss below the cutoff has weighted distance to $128\mathbb Z$ below $\sqrt{4096000t}$, by the [cosine loss inequality](../harmonics/argument.md#mixed-moments-with-the-low-pair) with weights $1000\rho_s$. Two different completions, counted by index and residue modulo eight, would have difference of norm below $2\sqrt{4096000t}<28000$. That contradicts $D_1$ or $D_2$. Thus **at most one completion survives**, with weight at most $2\cdot14$ out of $42\cdot448$, a fraction $1/672$. Labels differing by eight have both been counted. This argument remains valid when a leading cell overlaps another low pair, since all the fixed offsets cancel on subtraction.

For a merged square vary its output and combined nonzero residue instead. For the only possible output and residue the sum over the first label costs at most $4\cdot42\cdot14$, including the second label and squared weight. Since
$$
 (42\cdot448)^2/672+4\cdot42\cdot14\le(42\cdot448)^2/624,
$$
the full surviving mass from one $F$ is at most $T/624$ for every fixed other term. For a product containing a double of order four in one column, fix that column and apply the same argument in the other. The surviving mass of all such products is at most $2TH/624$, using $H=401408$ from [the signed count](collision.md#counting-signed-collisions). The surviving indices can vary with the prefix.

## Average with the actual price weights

Set $p_o=2^{-123},p_e=2^{-103}$ and
$$
 J=T^2\sqrt{5D\,2^{h_*}p_o}+2TH\sqrt{5D\,2^{h_*}p_e}.
$$
For the ordinary terms $S_o$ of $S_{jl}$, weighted Cauchy at each eligible history gives
$$
 S_o^2\le(T^2/624)\sum_{\tau\ \rm ordinary}a_\tau{\bf1}_{H_\tau} Z_\tau^2 .
$$
Only the first factor uses uniqueness. In the second, discard the small-loss test and all other history restrictions before using the [local bound](projection.md#selection-and-averaging). The full coefficient mass in this factor is at most $T^2$. For exceptional terms use $2TH$ throughout. A term that could select either target class is counted as exceptional. The triangle inequality in second norm gives
$$
 \int_{R_2,G} S_{jl}^2\,d\Pr\le \alpha J^2/624,\qquad \alpha=1.009.
$$
Set $S_{jj}=0$. Define the root mean square $s=(N^{-2}\sum_{j,l}S_{jl}^2)^{1/2}$. The same bound applies to $\int_{R_2,G}s^2$. By Cauchy over ordered pairs,
$$
 N^{-2}\sum_{j,l} c_jc_l S_{jl}\le\overline{c^2}s\le c_{\max}\overline c\,s .
$$
Use the unused part of the mixed allowance
$$
 A=71710402-K_P-K_M-1-T^2e^{-t}>0.
$$
Completing the square gives $c_{\max}\overline c\,s\le A\overline c^{\,2}+c_{\max}^2s^2/(4A)$. This is why the earlier parity, direct and mixed costs fit together even when a history contains identical columns. All sums use nonnegative weights. Taking the full square of their average includes diagonal weights conservatively. With $c_{\max}=.80202795$ and $r_{\min}=1100/11063$ the extra integrated charge after division by $r$ is at most
$$
 Q=\frac{\alpha c_{\max}^2 J^2}{624\cdot4A r_{\min}\cdot10^{12}}.
$$
The residual left on the original reached submeasure is
$$
 \boxed{\displaystyle
 \Xi_*=\int_{R_2,G} \frac{1}{10^{12}N^2}
    \sum_{j\ne l}\frac{c_j c_l}{r}\,D_{jl}\,d\Pr .}
$$

## Consequence

In the [conditional raw price inequality](../pairmass/reduction.md#averaging-over-honest-histories) keep the 10 ppm allowance for the common opening. The old 4 ppm mixed allowance now covers the new mixed estimate, parity, the mean errors, the direct contribution and the first term of the completed square. Pay $Q+\Xi_*$ above it. Integrate first and use the $200/199$ comparison for the L2 selection once. For $B$ denoting arrival at L3 with no positive floor from the six tests, this yields
$$
 B\le \Pr[R_2,\neg G]+\frac{200}{199}\left(.00358+
 \frac{17900}{11063}\left(
   Q+\Xi_*+\int_{R_2,G}\frac{C_V-.000206}{r}\,d\Pr\right)\right).
$$
The raw intercept uses reached eligible mass at most one. The signed integral keeps its actual mass. At $t=24,h_*=48$, [directed rational arithmetic](price.log) gives $Q\le65818\cdot10^{-12}$. If $\Xi_*\le1.16\cdot10^{-6}$, the displayed integral is nonpositive and the outside mass is at most .0004, then $B\le220152780711/55038425000000<.004$. These three hypotheses remain open in general. Different cutoffs or ranks give different residuals. $Q$ is a charge after the mixed allowance, not a bound on the entire covariance.
