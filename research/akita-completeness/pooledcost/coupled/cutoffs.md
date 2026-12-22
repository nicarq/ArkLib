# Higher cutoffs for a sufficient response test

## Scope

Use the fixed admitted root and ordinary query of `historymass/README.md`, section Experiment, under its fresh-label, ideal paged setup, product, mask and early selection identifications. Use one common tape and the original direct 73,231-byte proof throughout. Use the corrected six base-eight Z0 planes of `reference/README.md`, the layout of `moving/history.hpp`, `law/prefix.hpp`, `reference/profiles.cpp` and the actual price definitions of `pooledcost/law.md` and `residualrank/response.md`. At L2 retain the original pass, cap, allowance, credit and all three branches of the original multiplier. Marginal arguments may drop stops only against nonnegative bounds. Reached masses are subprobabilities. All comparisons are for fixed requests, without changing which requests are admitted.

Let E require the raw draws through L1 to reach an enabled L2 history with nonzero multiplier. Then draw a single prospective set of L2 masks. Use balanced low and carried middle residues across decomposition failures and set the high pair to zero on those failures, as in `fourword/residual/envelope.md`. Write Y for L+M at the same column.

For rows 0 through 108 of S1 mark a row if it has any nonzero slot of Z0 or E0, or any T0 slot from a nonzero root matrix row. These marks are fixed by input and early raw values before the setup integration. Let A consist of their residues modulo four. If A is empty, adjoin residue zero. Row 109 is allowed in all cases. Write d for the size of A. For column j let p be 171(j−2) mod 512 and let w say whether floor((p+64)/128) mod 4 belongs to A. The following are sufficient thresholds by band, in physical order.

| d | w | 0 | 1 | 2 | 3 |
|---|---|---:|---:|---:|---:|
| 1 | yes | 17297 | 17335 | 20051 | 20049 |
| 1 | no | 17635 | 17676 | 20656 | 20655 |
| 2 | yes | 17194 | 17233 | 19831 | 19829 |
| 2 | no | 17568 | 17606 | 20499 | 20498 |
| 3 | yes | 17142 | 17183 | 19727 | 19724 |
| 3 | no | 17522 | 17560 | 20397 | 20395 |
| 4 | yes | 17094 | 17137 | 19646 | 19643 |

For every such request the original response satisfies

$$
10^9\mathbb E[1_{R_2}D] \le 3+12415777081\,
  \Pr_{\rm raw}[E,\ \exists j\colon Y_j>t_{d,w(j),i(j)}].
$$

The event is contained in the earlier event with threshold 16971. The [one-column lower bound](../reach.md) concerns that earlier threshold. This gives no upper bound of 8078 billionths on its probability. In particular, earlier obstructions for dense layouts in [the weighted calculation](../weighted/README.md) warn against expecting that estimate from such maximum tests. The original charge and the simultaneous image terms still require upper bounds of the target size.

## High inputs

For each d the numbers of possibly nonzero rows are bounded by 29, 56, 83, 110. For one L1 scalar, condition on the setup and supports at that step. Every row adds at most 31 independent signs with coefficients of magnitude at most four, by `carry/argument.md`, section First passing draws. A valid high digit of magnitude greater than m requires absolute response at least 256(m+1)−136. For m equal to 4, 6, 7 in the first three cases, the raw mass of an overflow anywhere is at most

$$
2\cdot524288\exp(-(256m+120)^2/(2\cdot31\cdot16\cdot \#\text{rows})).
$$

Take m=8 deterministically for d=4. This union bound precedes L1 selection. The greatest of the four ceilings is below 54676 times ten to the minus eighteen. The checks use 130 positive terms of the exponential series in the denominator.

Count the 60 physical S2 cells at p+512k. Sum their energy upper bounds U and autocorrelation norm upper bounds R. The norm is subadditive by `highcost/high.md`, section The high center and its conditional fourth moment. Ordinary cells have caps (14336,103000). Each cap below replaces these unless it is larger.

* Below 12288 there are 16 earlier low or middle and eight earlier high cells. For an earlier high cell take (224m²,8·224m²).
* From 12288 up to 15808 use row floor((index−12288)/32). A row other than 109 with residue outside A has zero partial because it has zero S1 input.
* From 15808 up to 29696 use row floor((index−15808)/128). These 27 or 28 T1 cells all share the tested residue, since 15808 is −64 modulo 512. They are all zero for w false. Otherwise take (8200,38000) from the earlier marginal comparisons. Here and in the preceding bullet the upper endpoint is excluded.
* In the final 1024 cells use the suffix table of `row4/rank.md`. Offsets [432,752) and [768,832) are bits and have caps (224,8·224). Offsets [840,1024) are zero.

Enumerating all p and A in `sparse_profile.py` gives the seven rows in [the price log](quote.log). The worst line is (694488,4425000). For d=1,w false the sharper line is (387072,2804376). For the weighted raw high quadratic Q use

$$
X=3(Q-\mathbb E_m Q)/126976,\qquad
\mathbb E_m Q\le54.408U,\qquad
\|X\|_4\le k,\quad\|X\|_2\le s ,
$$

with k,s the upward roundings of (189/155)(1.774·0.00014R+11) and (189/155)√((0.00014R)²+121). These bounds are the conditional estimates in `mixedcost/README.md` and `fourword/residual/envelope.md`. The true mean is used to center X. In [the integrated estimate](README.md) use $H\le h+X$ with $h=296+\lceil0.001286 U\rceil$. For a valid balanced triple $(i,j,k)$ put $z=i+16j+256k$. The direct check $126976 k^2\le3z^2+83776$ gives this inequality upon summing over the 448 units of weight. Use $448\cdot83776/126976<296$ and $3\cdot54.408/126976<0.001286$. The zero extension also satisfies it since the upper bound stays positive.

For each T1 cell the energy and spectral tail costs are at most 343 and 451 in units of $10^{-18}$. The computation in [transfer.py](transfer.py) counts the weighted digit squares on the uniform grid and uses the degree-44 moment of [the spectral comparison](../../highcost/high.md). It applies the density $201/200$ to each tail. These costs include selection. The local rank exceptions for all T1 halves are counted once.

## Pricing with a fixed image sum

Use the convex guide G from `fourword/residual/README.md`, section Exact prices and discretization, and the same physical four-word comparison, including the common exception there. First take the sum of the individual excesses over three fifths of each W. This upper bounds the pooled excess with its original cap. For one column write e=floor(image sum/m), where m is 5,4,5,5 by band i. The earlier pre-rounding convexity proof gives W≥D_e=m(p_i(e)−1)>0. The image sum is at most m(e+1)−1.

In the first two bands, replace the binary energy by its bound before the point average, then apply the comparison to the continuous convex guide at (energy+49)/50 with the same hinge. At any fixed mask, e is already determined. Thus the maximum over e can follow the expectation over the four auxiliary digits. In bands 2 and 3 use the direct step price and omit 49. Put

$$
a_e=\left\lceil (m(e+1)-1+224\,1_{i=1,2}+49\,1_{i<2})/50\right\rceil.
$$

For v=ceil((Y+H)/50), let P_i(v) be the following upper comparison in parts per million, where q=4294967197 and U* is 56 times the sum of four squares of independent uniform digits in [−8,7] for i<2 and zero otherwise.

$$
10^6\left[(2^{32}/q)^4\max_{0\le e\le14336}
 \mathbb E\left(G_{a_e+v+\lceil U^*/50\rceil}/D_e-3/5\right)_+
  +\frac{9}{2q^2}10^6\right].
$$

All normalized prices are below one million by direct check. This covers the variation term, and the extra density and variation on bands 2 and 3 simply enlarge the bound. The auxiliary digits are a marginal comparison only. The conditional point mean is bounded above by the sum of W_j P_i(v_j)/10⁶, with the point and mask shared exactly as in the original law. The grid calculation rounds upward. The entries in `prices_open.json` are millionths of a part per million. `profile_check.py` recomputes each maximum using the smallest e at every coincident a_e. Tariff monotonicity proves that this pruning is safe.

## Finite calculation and integration

On a draw obeying the table, each Y is at most 22000. In particular √L at j−2 plus 16√M at j−1 is at most 17√22000. For threshold t evaluate the lower bound

$$
u=(50v-49-t)_+,\qquad z(v)=
\frac{\max\{126976u-448\cdot83776,3(256\sqrt u-17\sqrt{22000})_+^2\}-3\cdot54.408U}{126976}.
$$

At the actual bin X≥z(v) by the triangle and scalar bounds of `fourword/residual/envelope.md`. In each entry of `selected.json` the first value is the threshold and the tuple is (U,k,s,a,b,1000τ). Choose this tuple before L2 masks. Define

$$
g(x)=(x+\tau)^2[a((x-\tau)^2+2\tau^2)+b],\qquad
m'=a((k/1000)^4+3\tau^4)+b((s/1000)^2+\tau^2).
$$

Use the same signed polynomial as the preceding reference. It is nonnegative and increasing above −τ. Its mask mean at X/1000 is at most m′ by centering. For all candidate bins from zero through ceil((t+28672)/50), take

$$
f=\max(0,\max_v[P_i(v)-g(\max(-\tau,z(v)/1000))]).
$$

The check gives f+m′≤1480 for every entry. Thus the nonnegative cost f+g(X/1000) has unconditional mask mean at most 1480 at the fixed history and covers P_i(v) on masks obeying the table. All finite comparisons use exact fractions or integers. Lower square roots and upper remainders use a denominator of 4096. The delivered thresholds do not require optimal coefficients.

In accepted `Pool.SparseCut`, instantiate `PooledCost.SparseCut.at_history` with the point-averaged bill, the mask law, the indicator of a table violation and the costs above. The bill is at most S−αV on enabled histories. The floor is 7726610880 by `zerorow/README.md`. The disabled and zero-multiplier histories have zero charge directly. The accepted `Pool.GateTransfer` theorem `PooledCost.LocalPrice.probability` now applies. The four-word exception has reached mass at most 204·10⁻¹². From `fourword/residual/envelope.md`, the T1 exceptions have reached mass at most (251/250)218·2⁻²⁸⁹+13888·794·10⁻¹⁸. Add the new L1 exception times 1.003291. Their sum is below 216·10⁻¹², with no conditioning on the joint good event. Project the earlier passing values and allowed continuation data using `residualrank/response.md` at density 1.003291. This proves the displayed sufficient test.

A smaller sufficient event uses the same parameters but evaluates f at each actual Y with actual neighboring remainder, and tests whether the W-weighted average of f+m′ exceeds 1480. For this variant use `PooledCost.LocalPrice.raw_rate` directly with the polynomial payment, pointwise light allowance (1480 V−sum of Wm′)/10⁶ and heavy cap S−αV. The new allowance is nonnegative. This keeps the payment fixed before the masks and only uses the realized mask to test the remaining sum.

[profile_check.py](profile_check.py) verifies the data in [prices_open.json](prices_open.json) and [selected.json](selected.json) against a regenerated tariff. The [replay](profile_check.log) lists every threshold and exception. This test uses the older conservative selection factor to ease comparisons.
