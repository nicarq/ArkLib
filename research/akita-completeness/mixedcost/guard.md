# Larger guards at the same response fee

Use the nine lines in [the simultaneous response estimate](README.md). Keep the same raw proposal and choose one line in advance. Replace $D^\circ$ by $D^+$ below. Each line keeps its stated fee. This is an alternative comparison for the same original $D$.

In each column let $x=\lfloor s_j/m_i\rfloor$, the floor of its average image-cell energy. Let $B_j$ and $c_i$ be the original residual base and band center from [the estimate](README.md#the-residual-on-one-proposal). The new price is at most $\alpha W_j$ if $B_j-c_i$ is no larger than the indicated guard. For example the $b=5$, $\theta=0.80$, $\Delta=0$ line costs 1,895 ppb and gives guard 805 for $x\le4816$. The $b=5$, $\theta=0.90$, $\Delta=100$ line costs 6,574 ppb and gives guard 962 on the same range.

| Upper bound on $x$ | $\Delta=0$ | $\Delta=100$ | $\Delta=150$ | $\Delta=200$ |
|---:|---:|---:|---:|---:|
| 3,000 | 1,412 | 1,589 | 1,677 | 1,764 |
| 4,000 | 1,007 | 1,172 | 1,253 | 1,336 |
| 4,500 | 876 | 1,035 | 1,114 | 1,194 |
| 4,816 | 805 | 962 | 1,040 | 1,119 |
| 5,000 | 768 | 922 | 999 | 1,077 |
| 5,200 | 730 | 883 | 959 | 1,035 |
| 5,500 | 677 | 827 | 902 | 977 |
| 6,000 | 599 | 744 | 817 | 890 |
| 6,500 | 530 | 671 | 741 | 812 |
| 7,000 | 468 | 606 | 675 | 743 |
| 8,000 | 365 | 495 | 561 | 627 |
| 10,000 | 210 | 329 | 389 | 448 |
| 12,000 | 98 | 207 | 262 | 317 |
| 14,336 | 0 | 100 | 150 | 200 |

These thresholds hold simultaneously across all four bands. [The exact log](guard.log) also lists the larger separate thresholds per band. There is no probabilistic assumption on $x$ or $B_j$. The actual residual still has to be bounded.

## The replacement

Write $\widehat R_i$ for the positive, piecewise-affine upper comparison of $R_i$ used in [check.py](check.py). The program calculates the reciprocal minimum, rounds down at each knot, takes its reciprocal and interpolates. [guard.py](guard.py) checks that these finite chords are increasing and convex by comparing every adjacent pair of rational slopes.

Use $g(z)=(\max(0,z)^2-620000)_+^2$ and the six knots $K=\{1150,1200,1250,1300,1400,1473\}$. Set

$$
 \Phi_i(v)=\max\left(w_i(v+\Delta),\
   \beta_0\min_{r\in K}\widehat R_i(r)g(v-r)\right).
$$

Both entries are nonnegative and increasing in $v$. Use $\Phi_i$ instead of $w_i(v+\Delta)$ in the earlier replacement,

$$
 C_j^+ =\max_{-14448\le v\le57232,\,v\in\mathbb Z}
    \{ C(s_j+B_j+v)-W_j\Phi_i(v)\}.
$$

The cap, pass indicator, disabled branch, multiplier and remaining credit stay as in $D^\circ$. The resulting $D^+$ is pointwise at most $D^\circ$. A separate check of its fee is required because a smaller replacement leaves a larger difference to cover.

### The price charged to the raw draw

Let $H=\max(1150,h)$ for the earlier high center $h$. If $g(v-H)>0$ and both endpoints of a knot interval containing $H$ have positive $g$, then

$$
 \log\big(\widehat R_i(r)g(v-r)\big)
   =\log\widehat R_i(r)+2\log(v-r-\sqrt{620000})
      +2\log(v-r+\sqrt{620000})
$$

is concave on that interval, as a sum of logs of positive affine functions. Its minimum is at an endpoint. If any endpoint has zero $g$, the minimum over all knots is zero. The same holds if $g(v-H)=0$ since $g(v-r)$ decreases with $r$. Thus the new second term is at most $\beta_0\widehat R_i(H)g(v-H)$ everywhere on the interval.

The first term is bounded by the same expression. At positive $w_i(v+\Delta)$ choose $k=v+\Delta$ in the definition of $R_i(H)$. All such $k-H-\Delta$ exceed $\sqrt{620000}$. At zero tariff the inequality is immediate. In particular, on a pass,

$$
 \Phi_i(T_j)\le\beta_0\widehat R_i(H)g(T_j-H)
 \le\beta_0\widehat R_i(H)g(A+X_1+X_2+O).
$$

The final inequality uses $H\ge h$. Repeat the Jensen and polynomial argument of [the original estimate](README.md#pricing-the-fourth-moment-on-the-actual-ascending-tariff). The only change to the fee integral is to replace the rate by $\widehat R_i(\max(1150,h))$. This is still nonnegative, increasing and convex, so the same sorted upper lists apply. The exact re-integration in [guard.py](guard.py) checks the rounded fee against all nine displayed lines separately. Unchanged rounding is a numerical result for those lines. No equality for other credits is assumed.

## Verifying the integer guards

Set $w=m_i(p_i(x)-1)$ and $s=m_i(x+1)-1$. Then $W_j\ge w>0$ and $s_j\le s$. For each ascending table level $l$ with $5C(50l)>3w$ let

$$
 k=50l-49-c_i-s,\qquad r=\frac{5C(50l)-3w}{5w}.
$$

If $B_j-c_i\le D_*$ and a term in the replacement reaches this level, then $v\ge k-D_*$. Thus it suffices to have $\Phi_i(v)\ge r$ on that range of feasible $v$. These are positive onsets with $k\ge3173$. All reported guards are smaller than 3173, so negative $v$ need no price test. For the scan we cap candidate guards by 4000 and set the crossing of a strictly positive $r$ to its first admissible nonnegative $v$, which is strictly positive. If no such $v\le57232$ exists set the crossing to 57233. Then $D_*\le k-\mathrm{crossing}(r)$ suffices, also when reaching the level is impossible. For $k>61232$ the condition follows from the guard cap automatically.

For each of the 14 ceilings on $x$ retain the largest $r$ for every onset $k$ over all integer energies through that ceiling. Scan in increasing $k$ and retain the largest crossing seen so far. Using it in place of a smaller later crossing only decreases the proposed guard. The minimum of these differences and 4000 is a valid guard. Take the minimum over bands for the displayed table. All comparisons use integer cross-products. The final constant tail is included by its first onset. Run `bash run.sh` to rebuild the prices and reproduce [guard.log](guard.log).
