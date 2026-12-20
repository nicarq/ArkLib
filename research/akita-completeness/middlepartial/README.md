# Reducing the carried middle to its first harmonic

Fix the admitted root and ordinary query before sampling in the honest ideal experiment of [residualrank/response.md](../residualrank/response.md). Keep the 73,231-byte plan, the same shared setup, original ascending tariff, the actual raw pass, and the first passing proposals. All reached expectations below are unnormalized.

## Result

For every such fixed input, apply the comparison to any qualifying columns. Keep all others at their actual price. On a qualifying column the new price pays for both high cells, the exact pair of low cells, a projected opening, and **every carried-middle frequency except the first pair**. The first pair means both signs of frequency one on the parity grid. An optional second line retains both frequencies one and two. All fees are for the original response comparison

$$
 \mathbb E[1_{R_2}D]\le 10^{-9}\delta+\mathbb E[1_{R_2}D^*].
$$

Each line is an alternative for the whole experiment. The per-side middle block count is $l$. Groups have separate comparison laws, so the two groups in the fourth line may be dependent. In the separate case each side has its own comparison, with no joint projection across sides. The low exposure count $b$ refers to blocks per low channel. No simultaneous comparison across columns is needed.

| Middle comparison | $l$ | Groups | $b$ | Retain through | Guard increment | Credit | Fee in ppb |
|---|---:|---:|---:|---:|---:|---:|---:|
| Paired | 5 | 1 | 2 | 1 | 0 | .90 | 39,285 |
| Paired | 5 | 1 | 1 | 1 | 0 | 1 | 80,438 |
| Paired | 5 | 1 | 2 | 1 | 100 | 1 | 86,336 |
| Paired | 8 | 2 | 2 | 1 | 0 | .80 | 7,904 |
| Paired | 6 | 1 | 2 | 1 | 0 | .80 | 12,921 |
| Separate | 6 | 1 | 2 | 1 | 0 | 1 | 53,197 |
| Paired | 4 | 1 | 2 | 2 | 0 | .80 | 6,359 |
| Paired | 5 | 1 | 2 | 2 | 0 | .80 | 400 |
| Separate | 5 | 1 | 2 | 2 | 0 | .80 | 9,130 |
| Separate | 6 | 1 | 1 | 2 | 0 | .80 | 60,319 |

The first, second, third and eighth lines allow an enlarged center floor of 1,150 with these fees. Elsewhere take the floor 565. With 1,150 and increment zero, the retained deviation may be as large as **806** through an average image energy of 4,816 rounded down, or **599** through 6,000, and the replacement is still at most the original column allowance. The increment-100 line gives 963 and 745. These are sufficient thresholds on a draw. Their frequencies have not been assumed.

The [source argument](sources.md) verifies five paired middle blocks and two low exposures on every column for a family with repeated source rows and no spare setup coordinate required. In particular all 1,024 root rows may be equal to any one nonzero admissible row, with arbitrary ordinary query. On that family, if all active columns are among the first 256, the first line costs only **13 ppb** with center floor 565. The weaker floor is part of this last numerical claim.

## Original price and remaining expectation

Use the band index $i$, fixed offsets $c_i=19264+4816\,1_{j<240}+224\,1_{80\le j<272}$, actual image sum $s_j$, pooled allowance $W_j$, tariff $w_i$, image multiplier, cap and disabled branch from [highcost/high.md](../highcost/high.md) and [mixedcost/README.md](../mixedcost/README.md). The binary contribution is bounded by 224 on its band before averaging over the point. Let $X=L_j-9632$ be the two low cells centered on the *full* 16-point reference. For the carried middle write

$$
 M_j=9632+F_j+Y_j.
$$

Here $F_j$ is the weighted sum of retained harmonics defined in [the moment proof](moments.md), $Y_j$ the rest. The projected opening contributes $O=o(U_j-4816)$, where $o=1$ only on an opening passing the actual four-coordinate test of [pointcost/projected_slots.md](../pointcost/projected_slots.md). Take $U_j=0$ on bands with no opening. Write

$$
 B_j=c_i+\lfloor F_j\rfloor+(1-o)(U_j-4816\,1_{j<240}),\qquad
 T_j=\lceil H_j+X+Y_j+O\rceil.
$$

On a pass the actual column energy is at most $s_j+B_j+T_j$. The two roundings cancel since $F_j+Y_j$ is integral. The enclosure $|Y_j|\le448\cdot17$ gives $-22100\le T_j\le65000$.

Let $d$ be the guard increment, $v_0=620000$, $g_4(t)=((t_+)^2-v_0)_+^2$, and $H_0$ the chosen center floor. Following [mixedcost/guard.md](../mixedcost/guard.md), use the increasing convex chord majorant $\widehat R_i$ of

$$
 R_i(u)=\max_{0\le k\le66000,\ w_i(k)>0}
 \frac{w_i(k)}{\beta_0((k-d-1-u)^2-v_0)^2},\qquad \beta_0=37/25000.
$$

[exact.py](exact.py) rounds each minimum reciprocal down to an integer and interpolates the reciprocals of those integers at $565,950,1050,1100,1150,1200,1250,1300,1400,1473$. All positive onsets $k$ satisfy $k-d-1-1473>\sqrt{v_0}$, so each maximand is increasing and convex. The unit shift pays for rounding $T_j$ up. Let $K$ consist of the knots at least $H_0$ and put

$$
 \Phi_i(v)=\max\{w_i(v+d),\ \beta_0\min_{r\in K}\widehat R_i(r)g_4(v-1-r)\},\quad
 C_j^*=\max_{-22100\le v\le65000,\ v\in\mathbb Z}
 \{C(s_j+B_j+v)-W_j\Phi_i(v)\}.
$$

Extend the ascending price constantly beyond the table and take $w_i=0$ below its onset. Form $P^*$ with these prices in the original pooled positive part, retaining the original cap, pass and disabled branch. Form $D^*$ with this $P^*$ and remaining credit $(1-\theta)\beta_0 V$, at the original multiplier. Thus the residual still sees the actual $F_j$, any unprojected opening, image prices and pass. On an unqualified column retain $C_j$ and charge no penalty.

Let $h$ and $A$ be the high center and centered quadratic of [mixedcost/README.md](../mixedcost/README.md), and set $u=\max(H_0,h)$. For any admissible $v$,

$$
 \Phi_i(v)\le\beta_0\widehat R_i(u)g_4(v-1-u).
$$

For the first entry use $k=v+d$ if positive. For the second, the logarithm of the product on any positive chord is a sum of logarithms of positive affine functions. Its minimum is at an endpoint. If some endpoint gives zero the minimum over knots is zero. Since $H_j\le h+A$ on a pass, the raw penalty at $T_j$ is bounded by $\beta_0\widehat R_i(u)g_4(A+X+Y_j+O)$. This last expression is nonnegative even on failure, so the comparison can integrate it over all prospective draws.

The price difference on a pass is at most $W_j\Phi_i(T_j)$. Use the unit Lipschitz property of the cap and positive part, then split the positive part after the conditional raw mean as in [mixedcost/README.md](../mixedcost/README.md). This gives

$$
 D-D^*\le\frac{5\gamma}{g}\sum_{j\text{ chosen}} W_j
 (\mathbb E_{\rm raw}[1_{\rm pass}\Phi_i(T_j)]-\theta\beta_0)_+.
$$

[The moment proof](moments.md) integrates this bound on the original reached law. The tariff guard scan in [thresholds.py](thresholds.py) follows [mixedcost/guard.md](../mixedcost/guard.md) with the new $\Phi_i$. It uses every onset up to 66,000, a maximal feasible $v$ of 65,000 and a guard cap of 1,000. Higher onsets cannot be reached below that guard cap. The guard argument uses $W_j\ge m_i(p_i(\lfloor s_j/m_i\rfloor)-1)$ and works at each integer image floor through the specified value.

## Limits and replay

The sufficient test from [interiors/price.md](../interiors/price.md) becomes $0.003899826+10^{-9}\delta+\mathcal L_{20}+\Delta_{104}+\mathbb E[1_{R_2}D^*]$. The first line leaves 60,889 ppb under 0.004 for the sum of the three remaining quantities. The sign of the conditional mean of $F_j$ alone cannot justify dropping its positive tail after the tariff. This estimate does not close that expectation or the other two terms. It requires no conjecture about setup-conditioned independence.

Run [`bash run.sh`](run.sh) in this directory. It regenerates the pinned tariffs locally and compares [exact.log](exact.log), [thresholds.log](thresholds.log) and [controls.log](controls.log) byte for byte. The tuple in the exact log is $(l,h,\pm d_{\rm cut},b)$, a negative cutoff encoding separate sides. The controls cover all placements, two-digit-grid slicing tests, trig signs, a toy projection with unit phases, every price knot on the first line and its reverse integration. The assertions in the main calculation use exact integers and rational upper rounding. The independent numerical trigonometric checks in the controls are diagnostics. This is a written comparison with arithmetic controls and is not a formalization or an end-to-end prover test.
