# One column under the initial draw

This proof controls [actual L3 rejection and exhaustion](argument.md#experiment-and-target). It does not need the frequency of failing six tests, pair covariance, or an independent copy of any setup entry. Fix the admitted request. Use a uniform column index $J$ independent of the experiment **only for averaging**. Nothing is sampled by the prover on its account.

## The statement on the initial law

In a separate mathematical experiment, keep the original random setup and take just the first raw proposal for each of L0, L1 and L2. Keep all mandatory passes and stops up to L3, assigning zero cost across a stop. The shared opening point is still shared. Use the following allowances $a_j$ in units of $C/U$, where $U=10^9$. They were chosen with the six histories available.

| Columns | Count | $a_j$ |
|---|---:|---:|
| 0–79 | 80 | 1.20 |
| 80–239 | 160 | .56 |
| 240–271 | 32 | .50 |
| 272–511 | 240 | .49 |

These numbers allocate a sum of prices, so an individual allowance can exceed one. Their average is $a=399/640$. Put
$$
 D_{\rm init}=\mathbb E_{\rm initial,J}
  [1_{R_3}\,(C(E_J)/U-a_J)_+],\qquad
 G=(251/250)(200/199).
$$
Then for the actual retrying prover
$$
 \boxed{\Pr[H_3]\le a^{4096}+\frac{G}{1-a}D_{\rm init},\qquad
 B'\le\frac G{.98-a} D_{\rm init}.}
$$
In the first expression $D_{\rm init}\le .001492$ suffices for exhaustion below .004. For the second $D_{\rm init}\le .001413$ suffices for $B'+.98^{4096}<.004$. These are **sufficient upper bounds to prove**. The statistic is allowed to exceed either threshold on some histories. The first expression can use a larger allowance since it charges the exhaustion probability at each history directly.

At every reached L3 history,
$$
 (q_3-a)_+\le \operatorname{avg}_j(C(E_j)/U-a_j)_+.
$$
For $0\le q,a\le1$ and integer $n\ge0$, $(1-a)(q^n-a^n)\le(q-a)_+$. For $q\ge a$ this follows by induction using $q^{n+1}-a^{n+1}=a(q^n-a^n)+(q-a)q^n$. Also $(.98-a)1_{q>.98}\le(q-a)_+$. Apply either inequality before averaging. On the original law only the nonnegative excess has to be transferred. The [first passing bounds](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) for L0 and L1 are respectively .0032792826 and .0000000015 for one failure. The reciprocal product of the two pass floors is below $251/250$. For L2 the factor is at most $200/199$. This is the [selected-value comparison](../historymass/README.md#experiment) for the original schedule with fresh, distinct ideal labels. Price depends on the selected values. If a later rule uses a selected index separately, the transfer needs a uniform upper cost over those indices. The displayed estimate does not assert this comparison for an arbitrary index-dependent rule.

The scalar and finite averaging parts are [exhaustionChord, thresholdCharge, colExcess, weightedCost, initialExcess and initialBudget](Direct.lean). Given per-column excess bounds on any finite raw law, the Lean sum inequality adds them even if every column is a function of the very same draw. The transfer from the actual sampler is a separate mathematical premise.

## Moving the statistic before L2

One can instead leave L0 and L1 under their original reached law. Define $D_2$ as the expectation on $R_2$ and $J$ of any valid upper bound on the next **raw** expected excess, including its pass and reach indicators. Use zero on missing prefixes. Replace $G$ above by $200/199$ and $D_{\rm init}$ by $D_2$. The corresponding sufficient limits are .001498 for exhaustion and .001419 for the .98 test. This also gives a way to majorize $D_{\rm init}$ before drawing the last set of masks on the initial law.

Here is a concrete upper bound on that raw expected excess at $(h,j)$. Use the [physical energy proxy](argument.md#a-conditional-test). For each integer $2\le k\le14$, use $M_j(k)=U V_j+k W_j^4$, and choose
$$
 d_j=\max(a_j,C(e_j+50)/U),\quad
 r_j(k)=\max_{g=50,100,\ldots,142500-e_j-50}
 \frac{(C(e_j+g+50)/U-d_j)_+}{\mathrm{penalty}(k,g)}.
$$
For the first interval $d_j$ alone covers the price. For every other interval the penalty is positive. The affine upper bound on the excess, on passes, is $d_j-a_j+r_j(k)L_j$. This is nonnegative on every raw proposal, so removing the indicators from the bound is valid. Its mean is bounded by
$$
 D_j(h)=\min\left(512-a_j,\ \min_k (d_j-a_j+r_j(k)M_j(k))\right).
$$
Use $512-a_j$ by itself if estimates are unavailable. The [deterministic top-31 calculation](../blockcover/budget.md#a-deterministic-alternative-before-l2-selection) can give a much smaller charge $(C(\widehat E_j)/U-a_j)_+$. In particular $\widehat E_j\le45808$ gives zero. All choices must use only $h$ and $j$. They can vary across columns even though their masks and point coincide.

[marginal.py](marginal.py) uses rational slopes and rounds each debit upward in integer price units. The [output](marginal.log) gives per-band contributions and the transferred bounds at the six fixed prefixes. The larger width test uses 1419 and 1299 for the fourth roots. Each reported charge uses the checked width for its own column. The individual checked histories lie below the target even under this simpler one-column calculation. No draw of these histories from the initial law is assumed.

## Charging only the remaining histories

There is a smaller statistic if the [direct prefix test](argument.md#a-conditional-test) is available. Let $F$ be the event of reaching L2 and missing that test on the initial L0 and L1 draws. Use a test that bounds the chance of reaching $q_3>.98$ from this prefix, including selection, plus $.98^{4096}$ by $\ell=.00382$. Use the actual conditional price criterion, the simpler center test, or any other certificate for that event. Define $d(h)=\operatorname{avg}_jD_j(h)$ and
$$
 Z(b)=\mathbb E_{\rm initial}[1_F(d(h)-b)_+] .
$$
The debit is computed before drawing L2. One can also use the larger $\mathbb E_{\rm initial,J}[1_F(D_J(h)-b)_+]$ by convexity. The event $F$ can involve all columns. The underlying single-column estimate without the gate remains available if this conditioning is inconvenient.

For $t=1$ set the conditional loss to the positive part of conditional L3 exhaustion above $a^{4096}$. For $t=.98$ use the conditional probability of reaching $q_3>.98$. On a certified prefix either loss is at most $\ell$ by the threshold split. The direct test in [the conditional calculation](argument.md#a-conditional-test) bounds the **full exhaustion** by $(200/199)\cdot.0038+.98^{4096}<\ell$. The marginal calculation gives $(t-a)\,\mathrm{loss}\le (200/199)d(h)$ on every prefix. Hence whenever $(200/199)b\le(t-a)\ell$,
$$
 \Pr[H_3]\le \ell+.98^{4096}+\frac{G\,Z(b)}{t-a}.
$$
For $t=.98$ this also bounds $B'+.98^{4096}$. This follows by subtracting the prepaid $\ell$ on a missed prefix and transferring only a nonnegative excess through the first two selections. See [gateResidual and gateBudget](Direct.lean).

| Goal | $b$ | Sufficient $Z(b)$ | Result |
|---|---:|---:|---:|
| L3 exhaustion | .001430 | .000067 | .003999535 |
| Low pass rate and exhaustion tail | .001355 | .000063 | .003998286 |

These are first moments on the initial law. The 67 and 63 parts per million measure expected excess charges. The probability of missing the test may be larger. Every one of the six examples has zero contribution to both by the direct test. The weights of the remaining histories have not been bounded for each fixed honest request.
