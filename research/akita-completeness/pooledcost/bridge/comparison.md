# How the 198-image fee is paid

Use [the notation of the bound](README.md) and the same reached measure. For the [earlier fee Y](../separate/split.md) we show
$$
 Y=\int\min(1,\Psi(A))\le K_{u,a}+Z_{u,a}.
$$
Both Φ and Ψ are from the original separation. Apply [SeparateRetry.clip](../pool/modules/SeparateRetry.lean) to nonnegative majorants before integration.

## One supporting line for the full sum

Since the thresholds in Ψ are values of G at its knots, Ψ is linear between successive multiples of $1/50$ up to $26/25$, then linear on the last ray. It vanishes at the left, including the extension to negative arguments. It is the maximum of 31 lines $l+mx$ with $0\le m\le44$. These claims use [the definition](../separate/split.md) and the segment check in [schedule.py](schedule.py).

For each listed pair use the polynomial $P(x)=p_0+p_1x+p_2x^2+p_3x^3+p_6x^6$ in [polynomials.txt](polynomials.txt). The first two integers are $1000u,1000a$. The next seven are the coefficients times $10^{15}$. We check on **all real x** that
$$
 P(x)\ge\Psi(a+x/20)\ge0.
$$
The minimum of $P''$ occurs at $x=-(p_3/(20p_6))^{1/3}$. The integer check $20p_6(4p_2)^3\ge p_3(9p_3)^3$ makes this minimum nonnegative. For each line, bracket a zero of $P'(x)-m/20$ by consecutive points with denominator $2^{20}$. Compare the left tangent of P with $l+ma+mx/20$ at both ends of the bracket. This lower bounds the difference on the bracket containing the global minimum. [All 36 schedules pass](schedule.log).

Let positive group weights $w_j$ sum to at most one. Suppose $C\le\sum_j(v_j+e_j)$ with $e_j\ge0$. At a line active at $A=B+C+R$ use
$$
 \begin{aligned}
 u(l+ma)&\le u p_0,\\
 w_j u(l+ma)+m v_j &\le f_j:=u w_j P(20 v_j/(u w_j)),\\
 (1-u)l + m(B+R-ua)&\le F_{u,a}(R).
 \end{aligned}
$$
For the last inequality at $u=1$ use the slope bound. Add the middle inequalities and the unused fraction of the first. This gives [BridgePrice.support](../pool/modules/BridgePrice.lean),
$$
 \Psi(A)\le u p_0(1-\textstyle\sum_j w_j)+\sum_j(f_j+44e_j)+F_{u,a}(R).
 \tag{2}
$$
The first two terms together are nonnegative. We bound their **clipped** integral by K. Clipping lets each exceptional history cost at most one. We use uncapped positive tests on the retained histories only.

## The tests

Every term uses the physical $1/(512m_i)$ in [the score](README.md). For a single plane of energy E put $x=(E-4816)/400$. [groups.py](groups.py) checks all 71,685 table entries, the full-class placement and the original slot assignment. It also checks the reference ceiling for each class. The three test types follow.

* For a whole group take its actual centered sum for v and $e=0$. Use [the original 23 groups](../../halfrows/README.md#the-price-of-140-images), including the four whole images in each window. Compare each group separately.
* Each extra split image gets two groups, each with half its weight. Use the `HALF` quartic with coefficients divided by $10^6$. It dominates $b_i(E)$ and is convex since $3d^2\le8ce$ for its three top coefficients $c,d,e$ with $e>0$. Evaluate it using **twice** the energy in that half in place of E and subtract $\nu_i$. For v take half the resulting normalized sum over the eight planes. The two v terms cover the actual centered sum by convexity, with zero corrections. Both ratios $v_j/w_j$ therefore have the single-half scaling used in [the computation](allowance.py).
* Use one group per remaining covered image. These are 36 [window positions](../../interiors/price.md) and 22 [response positions](../centered/rows.md). Write $J(x)=-1330-1007x+4092x^2+816x^3-1418x^4-98x^5+100x^6$. The class row `QUAD` has four integers $q_0,q_1,q_2,k$. Use
$$
 b_i(E)-\nu_i\le \frac{q_0+q_1 x+q_2 x^2}{10^8}-\nu_i+
                     \frac{k}{10^{18}}J(x)^2.
$$
  Take the normalized sum of the centered quadratic for v and of the last term for e. Thus $f_j+44e_j$ is a nonnegative test of total degree at most twelve in the eight plane energies. Each monomial involves at most twelve field words. A zero realized energy is included in the table comparison.

On a structural zero take $v=e=0$, since its actual centered sum is nonpositive by monotonicity and the verified references. The local structural-zero event is disjoint from the local live event.

## Weights and assignments

Within each block list the remaining positions in the original order by band then physical row. Class 4 belongs to old band 1. [The enumerator](groups.py) allows every choice of the earlier whole and split rows, including ones that might never be selected. It verifies agreement of the projected sets of bands with [the earlier slots](../centered/reference.py).

For each slot take $s_j=1+\lfloor10^{10}\sqrt{\max\mathbb E_{\rm grid}v_j^2}\rfloor$ over its possible placements. For a split slot use one doubled half with its **full** centered sum before splitting the weight. In each of the eight response blocks take the largest two or three sizes as appropriate among its eligible residual slots. Together with all whole, split and window slots these give 438,513,772. Divide sizes by this number. The actual response-slot subset depends on the fixed root alone, so the unused weight in (2) is fixed before sampling. All six residual slots per window are used, whichever rows are selected. Their sizes are fixed by slot. Thus $\sum w_j\le1$ even with the local choices of placements.

## Comparison on the original output law

Use $d=1.000421$ for [first-success transport](../guards.md), $q=2^{32}-99$ and $\rho_t=q/(q-99t)$. Group means are computed from the independent balanced-digit grid, with 16 unit and 48 double digits per half. [The code](groups.py) takes signed powers through six, convolves with binomial coefficients for independent reference planes, and combines the eight planes of every image. For the correction it also checks the moment expansion of $J^2$ against the direct grid sum. Independence is used only under the indicated reference measure.

For a slot j denote its grid mean of $f_j+44e_j$ by $M_j$. Use the larger of $M_j$ and $u w_j p_0$ to allow structural zeros. Apply the density comparison to this **nonnegative** amount. Use the maximum over placements after computing the following estimates.

1. The [whole and split comparisons](../../halfrows/README.md#the-price-of-140-images) cost at most $d\rho_{1280}\max(M_j,u w_j p_0)$ per group. A split slot pays this comparison on its two halves separately. Retain the $2^{-76}$ exception allowance.
2. The [22 response comparisons](../centered/pricing.md#the-two-fourier-estimates) cost
$$
 d\left(\rho_{128}\max(M_j,u w_j p_0)+2^{-97}N_j+
                         2(913/10^7)L_j\right).
$$
   Here $N_j$ bounds the full Fourier norm of the test including its constant, and $L_j$ bounds its nonconstant mass restricted to one specified sign. No ten-way selection enters these 22 positions. They are selected by the root alone.
3. Each of the 36 windows uses $d\rho_{128}\max(M_j,u w_j p_0)$ and shares the Fourier charge below. The constant-frequency term uses the disjoint choices of placement. For any fixed tested character, retain the placement event of the original comparison. Bound the remaining terms by their absolute values, allowing all ten physical row choices. No conditioning on output prices is used.

For the last two cases compute $N_j$ by [the centered digit norm](../../frequencies/README.md), adding absolute coefficients with the per-plane spectral bounds and multiplying bounds on products. For $L_j$ use [the two-word linked convolution](../centered/pricing.md#counting-mixed-moments-without-assuming-independent-planes). Expand each symmetric power of the summed quadratic. Multiply the absolute grouped coefficients by the linked bounds for the corresponding exponent patterns. Use the same rule for the correction. In [allowance.py](allowance.py), `norms` computes both tests before the group scaling, and `partial` applies $20/(u w_j)$ and the physical denominators. Its polynomial argument already includes $u^{-k}$ on coefficient k.

For windows let $\omega_j$ be each slot's **original** normalized weight. Translate to the original accounting by applying the previous character estimates to $(f_j+44e_j)/\omega_j$ in that slot, then multiplying back by $\omega_j$. The proofs of [the window comparison](../../interiors/price.md#adding-the-families) use only support size, the full norm and the restricted mass, in addition to nonnegativity and the explicit grid mean. Keep the same local choices of rows and observations. In the following expression primes denote separate maxima over placements for each slot. Put
$$
 t=\max\left\{1,\frac{10d\sum_j N'_j}{30537415881180805870269},
              \max_j\frac{N'_j}{2^{75}\omega_j},
              \max_j\frac{2L'_j}{48\omega_j}\right\}.
$$
The first denominator is one less than the [rounded-up selected Fourier weight](../../faces/price.log), hence no larger than the original allowance. The other denominators are the [per-test ceiling](../../frequencies/prices.log) and the [two-sign ceiling](../../deficient/factor.md). The maxima are over the 36 windows. The previous absolute errors scale by at most t since each character sum is linear in its coefficients. Terms already charged by an exceptional probability cost at most their original amounts after clipping. Following [the capped comparison](../centered/covered_tail.md), allow $140t$ billionths for Fourier terms and a further 140 billionths for omitted mass, each using the [entire earlier budget](../../interiors/price.md#arithmetic).

The 140 parts per billion in each allowance also cover the two earlier terms carried by [the base calculation](../../faces/price.py#L40) outside the itemized subtotal. Indeed
$$
 139788128/10^{15}+2^{-91}+2^{-159}<140/10^9.
$$
When applying the finite mean lemmas to a reached or further restricted subprobability, add one dummy atom of the missing mass with all five costs zero. This gives unit total with the same integrals.

Finally bound the integral of the unused weight by its deterministic value times one. This is why the computation starts with $u p_0$ and subtracts $u w_j p_0$ from **each upper bound**, including before maximizing the eligible subsets in response blocks. This never subtracts a lower bound on reach or on a successful branch. Sum the fees, add the exception allowances, and round the total upwards to billionths to obtain [K](allowance.log). Apply [BridgePrice.combine](../pool/modules/BridgePrice.lean) with the earlier proposal inequality, then [the numerical implication](../pool/modules/BridgePrice.lean) for the row $(.75,.600)$.
