# The one-column price fails even without a high digit

Choose the **size-one, full-cap** option in the [neighboring-digit test](../../fourword/residual/envelope.md#a-signed-polynomial-and-an-upper-bound-for-the-pooled-price) for the 240 columns with an opening. On every [periodic request](README.md#statement) under the same earlier written comparisons, including the guards,
$$
 \Pr_{\rm raw}[E,T'>1480]>0.035,\qquad
 \mathbb E_{\rm raw}[1_E(T'-1480)_+]>32.
$$
The bounds hold for **every** nonnegative choice of the three signed polynomial parameters, separately in each column and at each prefix. They also hold for the fourth-power alternative with any allowed $k'$, including the autocorrelation option. The remainder norm and high energy estimates do not matter in this result.

The bounds concern the particular comparison that sets the opening cap to 14336 and uses one column in each hinge. Smaller caps or averaging multiple opening columns inside each hinge can substantially reduce the price. The [actual response](../law.md) has a single pooled hinge. This result gives no lower bound on that response. The sampler and 73,231 bytes are unchanged.

## The price at zero high energy

Use the notation and retained raw law of [the signed test](README.md). Let $G$ be [the good set](../fourth.md#submeasure-and-sources) of mass at least 0.99672 and $\langle X\rangle=\mathbb E[1_GX]$. For $j<240$ take band $i=0,1$ and put
$$
 q_j^0=10^6 q_{1,i,14336}\big(50\lceil Y_j/50\rceil\big)
$$
in the [diagonal prices](../../fourword/residual/README.md#exact-prices-and-discretization). The bin $v=\lceil Y_j/50\rceil$ has $u_v=0$ and $z_j(v)\le0$. In the signed version $g(\max(-t,z_j(v)/1000))\le g(0)\le m_j$. In the fourth-power version the penalty vanishes at this bin. In particular $f_j+m_j\ge q_j^0$. The other columns contribute nonnegative amounts. Since $C_V\ge2400$ on $G$,
$$
   T'\ \ge\ T_0:=\min\left(2400,\frac{\sum_{j<240}W_jq_j^0}{V}\right)
   \quad\text{on }G.
$$
Only these 240 prices and the actual total allowance are needed. Set $T_0$ to zero off $G$.

## A joint lower bound on each weighted price

Use $m=5,4$ images in the respective bands. Put $b_i=p_i(4816)$, where $p_i$ is the cell tariff. Define
$$
 X=(Y_j-19264)/1000,\quad z=(s_j/m-4816)/1000,\qquad
 A(X)=a+bX+cX^2-dX^4,\quad H(z)=sz-tz^2
$$
using the actual total image energy $s_j$. The coefficient $s$ below is distinct from that total.

| Band | $b_i$ | $(a,b,c,d)$ | $(s,t)$ | Lower mean |
|---|---:|---|---|---:|
| 0 | 364425229 | (3680, 3259, 552, 61) | (2453, 1043) | 3347 |
| 1 | 212949401 | (3350, 3126, 600, 55) | (2032, 884) | 3100 |

The pointwise claims are
$$
 A(X)+H(z)\le 15000,\qquad
 m b_i\big(A(X)+H(z)\big)\le W_j q_j^0 .
$$
[scalar.py](scalar.py) verifies them with integer arithmetic. For each $v$ maximize $A$ on its integer $Y$ bin between 0 and 57344. For $x=\lfloor s_j/m\rfloor$ let $z_x=(x-4816)/1000$. Then $H(z)\le H(z_x)+(1000s+9632t)/10^6$ since $z-z_x<1/1000$ and $z_x\ge-4.816$. Also $H(z)$ is at most the largest grid value of $H$ plus the same correction. Use $W_j\ge m(p_i(x)-1)$ at every $x$. The check uses the correction when testing the price inequality and skips a bin only if the corrected left side is nonpositive at every $x$. For the cap, the computed upper values before the correction are 14927 and 14904, and the corrections are below 13.

For the right side use a lower bound on the specified table. Traverse the same image intervals with the same upward rounding in the definition of $R$. Use the original levels, extended by the constant tail, below the convex guide. Compute the expected hinge directly over the four-digit grid at weights 56. The independent rounding of $50R$ in the original calculation preserves its mean and only raises the hinge in expectation. Dropping the nonnegative variation correction and taking density one are also safe for this lower bound on the comparison price. Round the resulting price down to integer parts per million.

## Controlling the allowance and the two image moments

As in [the weighted comparison](../fourth.md#energy-moments-on-g), a whole image has the 128-digit marginal bound at density $201/200$. In block 29 at most 32 cells in positions 0 through 31 of band 0 may instead require two separate half comparisons. A cell energy then equals the average of its two doubled half energies. At a whole or doubled-half energy $e$, the centered variable $e-4816$ has unnormalized mean at least $-22$ by the fourth-moment argument there. Its unnormalized second moment is at most $(201/200)\cdot157352$ or twice this, respectively.

The mean of $z$ is thus at least $-0.022$ in each column. The **average across a band** of $\langle z^2\rangle$ is at most $0.18$. Indeed use Jensen over the $m$ cells and over the halves, then charge at most 32 extra variances across 400 cells in band 0, none across the 640 in band 1. The [moments of $X$](README.md#what-is-needed-from-the-earlier-results) give the band averages of $\langle A+H\rangle$ at least
$$
   .996a-.078b+.499c-1.59d-.022s-.18t.
$$
This proves the two lower means in the table without assuming independence of response and images.

For an upper bound on $\langle V\rangle$, sum the actual cell tariffs before taking any pooled minimum. In a half comparison, a convex polygon below the rounded tariff and within one unit at every knot bounds the tariff at the full energy by the average of the two doubled-half tariffs plus one. The script verifies that polygon by its lower hull. Apply the respective marginal bounds to these nonnegative tariffs. The full 2,400-cell sum, allowing the 32 substitutions, is below $513\cdot10^9$ after the density factor.

## Integration

Zero the total $V$ off $G$. Use
$$
 Z=1_G\sum_{j<240}m b_i\big(A(X_j)+H(z_j)\big).
$$
The pointwise cap is $K=4230865623600000$ and the mean is at least $910384108169200$. Either $T_0=2400$ or $Z\le VT_0$. Therefore
$$
 Z-1480V\le K\,1_{\{T_0>1480\}},\qquad
 Z-1480V\le (K/920)(T_0-1480)_+.
$$
For the second inequality use $V\le850\cdot10^9\le K/920$ when the cap does not bind. Integrating gives the stated bounds. [ScalarFloor.price_bounds](../pool/modules/ScalarFloor.lean) verifies this last implication under `Fits` on the rational score $T_0$. The physical comparisons and finite price inequalities remain separate inputs.
