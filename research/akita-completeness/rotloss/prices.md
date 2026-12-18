# L3 exhaustion with one trace threshold

## Statement

Use the [fixed admitted root, ordinary query and single ideal setup](../score/argument.md#the-event). Let $I$ denote arrival at the L2 search, $J$ arrival at L3 and $H$ exhaustion of all 4,096 L3 coefficient proposals. The [row proof](rows.md) applies to the periodic class with the additional root support condition, and the two specified examples with their stated opening restrictions. All require the [previous 300-image hypotheses](../unseen/argument.md#claim-and-scope). For those inputs choose any one row below. With $T_{\max}$ the maximum of the [weighted Gram traces](../shortspan/cost.md#two-tests-on-the-same-integer-array) over the 512 physical cell pairs at L2,
$$
 \Pr[J\land H]\le\delta+\Pr[I\land T_{\max}>T_*].
$$
For the wider periodic class let $D_0$ be the [L0 response dimension](rows.md#periodic-inputs) and $C_*$ the minimum of the [signed pair scores](../shortspan/modes.md#the-test) over all pairs. At the same allowance,
$$
 \Pr[J\land H]\le\delta+\Pr[I\land\{T_{\max}>T_*\ \text{or}\ (D_0<8\land C_*<8.3)\}].
$$
This charges the joint failure of the two alternatives. No estimate of their dependence is needed.

| $s$ | $T_*$ | High center | $\delta$ | Margin up to 1% in parts per million |
|---:|---:|---:|---:|---:|
| 64 | 58,701,704,127,368 | 1,074 | 0.009499 | 501 |
| 56 | 44,943,492,222,520 | 977 | 0.008831 | 1,169 |
| 48 | 33,019,708,571,648 | 880 | 0.008216 | 1,784 |
| 44 | 27,745,727,341,448 | 831 | 0.007929 | 2,071 |

The four inequalities bound the same joint event. They use different price tables. One can minimize the four **total probability bounds** once the corresponding trace probabilities are known. No plan is chosen from the measured trace of an individual realized prefix. The 1% level is a diagnostic for this failure mode.

## Prospective price

Take $T_*=8\lfloor(s\cdot126976)^2/9\rfloor$. The [trace inequalities](../shortspan/cost.md#two-tests-on-the-same-integer-array) give a row energy sum at most $\lfloor\sqrt{T_*/208}\rfloor$, high center
$$
 h_0=\left\lceil(186\lfloor\sqrt{T_*/208}\rfloor+37531648)/126976\right\rceil
$$
and bounds $s,2s$ on the second and fourth norms of the centered high proxy. Keep the [opening centers and five column bands](../shortspan/cost.md#one-prospective-proposal), rounding each center up to a multiple of 50 after substituting $h_0$. The 24 worst-case opening cells still use 14,336 each. All other price inputs are from the existing setup and proposal.

Write $U=S_2$, $V=S_4$ and $D$ for the [three nonnegative harmonic sums](average.md). Here $U$ is the degree-two harmonic sum. For one fresh proposal the [joint low and middle calculation](../characters/cost.md#new-joint-moment-bounds), outside the previously priced exceptions, gives the second and fourth moment bounds
$$
 v=314705+683(416+U),\qquad
 f=296808632440+10^9+6\cdot314704\cdot683(416+U)
   +683^2(3\cdot416^2+3\cdot832U+V).
$$
Let $v_*,f_*$ be the values at $U=117,V=244000$. Set $l=\lceil\sqrt{v_*}\rceil$, $t=\lceil f_*^{1/4}\rceil$ and $u=t+2s$. The following upper bounds are affine functions of $U,V$.
$$
 V_2=\frac{l+s}{l}(v+sl)\ \ge(\sqrt v+s)^2,\qquad
 V_4=\left(\frac{t+2s}{t}\right)^3(f+2st^3)\ \ge(f^{1/4}+2s)^4.
$$
Use [highSecond and highFourth](Rotation.lean). Thus one can add the high proxy by the norm triangle inequality while keeping the earlier random coefficients linear. For $n=157353$ in the projected opening bands use
$$
 G=\left(1+\frac{3}{1000u}\right)V_4+\frac{u^3}{1000}
       +6nV_2+8n\lceil\sqrt n\rceil+3n^2 .
$$
For $n=0$ use $G=V_4$. The [signed opening estimate](../score/digits.md#the-sign-of-the-opening-correction) and [cubicCorrection](Rotation.lean) bound the fourth moment of the combined deviation $Y$ by $G$. This takes the expectation over the common fresh opening point before L2 selection.

Use the positive remainder and absolute fourth power as before, with $k=15$ in the two projected opening bands and 20 otherwise. For each column $j$ put
$$
 L_j=10^9 R_+^2+k|Y|^4,\qquad
 \mathbb E_B L_j\le Q'_j=10^9(33016+D)+kG .
$$
Use the price scale $Q_j=\lceil(10^9\cdot33500+k w_j^4)/(23/20)\rceil$, with the [earlier width calculation](../characters/cost.md#new-joint-moment-bounds) at moment parameters 327840 and 318615718912 and high norms $s,2s$. This just fixes the units in the scalar price construction. The actual expectation is always bounded using $Q'_j$ above.

In each band write $Q'_j/Q_j=\alpha_j+e_j$ by separating the constant from the nonnegative linear terms in $U,V,D$. Set $\alpha=\max_j\alpha_j$. Let $\delta_j$ be the value of the linear part at $(117,244000,67)$. The [second-norm calculation](average.md#adding-the-costs) gives $\|e_j\|_2\le\delta_j$ by the triangle inequality, with zero extension off the good event. Neither a pointwise bound on $e_j$ nor a tail bound for its maximum is needed.

## When the early rank is low

On the wider periodic class use the preceding rule whenever $D_0\ge8$. For $D_0<8$ and $C_*\ge8.3$, the [previous signed estimate](../shortspan/modes.md) gives the moments 327840 and 318615718912 and remainder second moment at most 33500 outside the same high-mode exception. With the current $s,2s$, opening correction and width, this gives $\mathbb E_B L_j/Q_j\le23/20$ directly from the chosen $Q_j$. Use $e_j=(23/20-\alpha)_+$ on that branch. On the residual event use zero for the norm calculation and charge the probability once.

This preserves $\|e_j\|_2\le\delta_j$. First work with one prospective draw per earlier level and fix the L0 proposal. The rank decision depends on that proposal and the fixed input alone. On the high-rank branch the [site calculation](average.md#how-many-factors-use-a-digit) gives the bound $\delta_j^2/(251/250)$ on the unnormalized conditional second moment before transfer. The calculation of the rate constants already includes $\sqrt{251/250}$ in its norm multiplier. On the low-rank branch the [integer check](prices.log) verifies $(251/250)(23/20-\alpha)_+^2\le\delta_j^2$. Drop the signed score indicator on this constant bound. Average the conditional second moments and apply [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once. See [fallbackPointwise and conditionalSplit](Rotation.lean). An adaptive choice after looking at the sizes of the two realized costs would need a different argument.

## Passing through the search

Let $W_j$ sum the actual T2 prices in column $j$ and $W=\sum W_j$. The [cell price proof](../slices/cost.md#prices) uses the new centers and $Q_j$, retaining its remainder cap of 7,720. The [integer checks](prices.log) certify on a pass
$$
 C(E_j)\le W_j(a+b L_j/Q_j),\qquad a=18/25,\qquad b=7/2500 .
$$
Put $K=509440000000$, $b'=(200/199)b$, $\tau=(199/200)^{4096}$ and $x=(\Pr[J\land H\mid\text{prefix}]-\tau)_+$. At a good prefix where the trace test holds, apply the [first-passing argument](../score/argument.md#a-bound-at-each-prefix) to the prospective nonnegative costs. This gives
$$
 (K-aW)x\le\alpha b' W+b'\sum_j W_j e_j .
$$
The moments were computed before success selection. The factor in $b'$ accounts for that selection.

For the [300-image comparison](../unseen/cost.md#price-each-part-separately), let $M$ be the sum of the rounded means, clipping designated cells at 7,616. Outside the designated cutoff and rank exceptions, $W\le M+\sum_i Z_i$, the sum of the centered part costs with zero on their zero branches. Define
$$
 g=K-aM,\quad h=a/g,\quad d=h\sum_i Z_i,\quad
 p_*=b'M/g,\quad c=b'K/(ag),\quad \eta=7/10 .
$$
For $d\le\eta$, $K-aW\ge g(1-d)>0$. Increase $W$ in both positions of the scalar inequality. Using $d/(1-d)=d+d^2/(1-d)$ gives
$$
 x\le \alpha[p_*+c(d+10d^2/3)]+
 \frac{b'}{g}\sum_j W_j e_j\frac1{1-d}.
$$
See [normalize and reciprocal](Rotation.lean). For $d>\eta$ bound $x$ by $(d/\eta)^6\ge1$. The quadratic above is nonnegative on the whole line since $p_*\ge c/12$. Thus add the quadratic and the sixth power on the whole good event and multiply the variable term by $B=1_{d\le\eta}/(1-d)$, defined as zero above the cutoff.

## Bounding the dependent product

There is no independence assumption between $e_j,W_j$ and $B$. The useful bound for $B$ is
$$
 B^4\le P(d)=1+4d+20d^2+1000d^6 .
$$
For negative $d$ all coefficients of $(1-d)^4P(d)-1$ in $-d$ are nonnegative. For $0\le d\le.7$ remove the double root at zero and check the remaining degree-eight polynomial on $[0,.35]$ and $[.35,.7]$. For the interval with index $i=0,1$, substitute $d=7(i+y/(1+y))/20$, multiply by $20^8(1+y)^8$ and verify all coefficients are positive. The right endpoint follows by continuity. Above .7 use positivity. The [integer verifier](integrate.py) checks both transformations and shows that coefficient 900 fails at .7.

Write $A_k$ for the [aggregated local moment bounds](../unseen/cost.md#price-each-part-separately), $k=1,2,6$, using the same deterministic weights on the 300-image parts, and $t_k=h^kA_k$. Let $\gamma=(251/250)q/(q-99\cdot1280)$. Both the baseline polynomial and $P$ are convex and nonnegative on the entire real line. Apply Jensen with each argument $hZ_i/w_i$ and weight $w_i$. For each term drop unrelated restrictions **on the nonnegative polynomial** before the local comparison. Its linear coefficient is nonnegative, so the previous upper bound on its signed first moment suffices. The integrated baseline and the fourth norm of $B$, restricted to the good event, are bounded respectively by
$$
 \gamma\left[\alpha(p_*+c(t_1+10t_2/3))+t_6/\eta^6\right],
 \qquad b_4=\big[\gamma(1+4t_1+20t_2+1000t_6)\big]^{1/4}.
$$

For one designated cell let $p_{4,j}$ be the fourth root of $\gamma$ times the grid expectation of its clipped price to the fourth power. A zero cell only lowers this bound because the prices are nondecreasing. Off cutoff failure each actual price equals its clipped counterpart. Use the norm triangle inequality over the $m_j$ prices in its column. Apply Hölder with powers two, four, four, as in [mixedHolder](Rotation.lean). The integrated variable term is at most
$$
 \frac{b'}{g}\,b_4\sum_j m_j p_{4,j}\delta_j.
$$
The second norm of $e_j$ already includes the transfer through the earlier two searches. The argument uses a separate local law for each norm and retains the common tape in the expectation of their product.

Add the designated cutoff $2400\gamma p_{\rm cut}$, the established rank allowance $2^{-77}$, $\tau$, the [mixed error](../characters/law.md#averaging-and-the-exceptional-mass) $4.2\cdot10^{-7}$, the [opening error](../shortspan/openings.md#all-30-blocks) $10^{-9}$, the [high-mode error](../shortspan/modes.md#a-fourth-moment-over-the-earlier-draws) $10^{-6}$ and $2^{-39}$ for the [extra row conditions](rows.md). The [rational computation](prices.log) rounds the fourth norms upward and the final sum upward to parts per million. This proves the stated reduction. It leaves the trace probability open.
