# When the weighted mask event is frequent

The proposed **8,078 parts per billion** upper bound fails for the two signed polynomial choices in [the neighboring-digit test](../../fourword/residual/envelope.md#two-universal-numerical-choices). On the original raw law of every request in the [periodic families](../../pairedlanes/README.md), the event has probability above **27%**. Even substituting the actual high input energies and decreasing the moment budgets gives probability above **2.5%**, with the polynomial coefficients held fixed. Both estimates include the enable and multiplier guards.

These are lower bounds on a sufficient test. Its comparison prices can be large when the actual response costs nothing. For example, the all-one table belongs to the first family at period five and the [response estimate](../constant.md) on that table is at most **46,647 parts per billion**. The unrestricted expectation of the original charge is a separate question. The 73,231-byte plan and the honest sampler are unchanged.

## Statement

Fix an admitted request and an ordinary query before sampling the shared ideal setup. Take the nonzero repeated digit rows of periods 1–10, 12, 14, 16, 18, 20, 24, 28, 32, 36 or 40, or their admitted copies with signs of period dividing 16 at periods 1–10, 12, 14, 16, 18, 20 or 32. These are the input conditions of [pairedlanes](../../pairedlanes/README.md). In particular no lower bound on the lane rank is needed.

Use the [one-proposal law](../../historymass/README.md#experiment) through L2, retaining the ordinary stops through L1. At L2 take just the prospective masks and extend balanced low and carried middle digits through failure. Let $E$ require the prefix to be reached, the allowance enabled and the original multiplier positive. Set $T_\mathrm{raw}=1_E T'$ for $T'$ of [equation (3)](../../fourword/residual/envelope.md#a-signed-polynomial-and-an-upper-bound-for-the-pooled-price). In particular use
$$
 Y_j=L_j+M_j,\qquad r_j=\sqrt{L_{j-2}}+16\sqrt{M_{j-1}}.
$$
Here and below indices wrap modulo 512. Keep the original normalized upper price tables, including the individual tables in the last 272 columns. This result allows the full stated range of opening comparisons. In parts per million put
$$
 T' = B+\min\left(C_V,\sum_{j=0}^{511}\frac{W_j}{V}f_j\right),
 \qquad C_V=10^6(S/V-3/5).
$$
Use either $(a,b,t)=(31,460,1.08)$ or $(20,405,0.94)$ for the polynomial $g(x)=a(x^4+4t^3x+3t^4)+b(x+t)^2$. The energy and norm arguments in the table below are the upper bounds inserted into the formulas for $z_j(v)$ and $m_j$. In the second row one may even use any nonnegative arguments when testing how low this particular statistic can go.

| Arguments in the two signed formulas | $\Pr[T_\mathrm{raw}>1480]$ | $\mathbb E(T_\mathrm{raw}-1480)_+$ |
|---|---:|---:|
| The respective triples $(694488,1354,756)$ or $(860160,1885,1056)$ | $>0.27$ | $>525$ |
| Actual energy or any nonnegative energy, with nonnegative norms | $>0.025$ | $>33$ |

Each lower bound uses the earlier written sampler and local probability comparisons below. The 4.8 sufficient excess threshold therefore fails too. The [exact remainder option](remainder.md) also fails, with separate lower bounds. The [fourth-power variant at $k'=k$](variable.md) fails on nonzero constants. With the [full opening cap and one column per hinge](scalar.md), even choosing the nonnegative penalty coefficients separately per column cannot meet the targets. For [grouped prices with the largest input bounds](grouped.md) on nonzero constants, every choice of signed coefficients still exceeds the targets. Grouped prices with sharper autocorrelation fees need a separate argument.

## What is needed from the earlier results

Work on a prefix event $G\subseteq E$ before drawing the L2 masks. Write $\langle X\rangle=\mathbb E[1_G X]$ and keep the original unnormalized mass. We use the following consequences of the [early stops and centered guard](../reach.md), [live sources](../fourth.md#submeasure-and-sources), [separate-pair moments](../../fiveactive/moments.md) and [signed pricing](../../pairedlanes/pricing.md). The T1 row comparisons and image activations can be taken on this same $G$. All upper bounds on nonnegative tests can drop unrelated restrictions.

* $\langle1\rangle\ge0.996$. The earlier loss budget is below 0.00328. Use the active early rows 0–59 and T0 rows 65–108. Each T1 cell in those rows has its marginal 128-word comparison. All 300 image positions have the earlier full or split comparisons with active sources. The split positions, if any, start in block 29.
* $V\le850\cdot10^9$ and $C_V\ge2400$ on $G$ by the enable test. Also $\langle V\rangle\le590\cdot10^9$. Indeed $V\le509958579976+(g_{\rm gap}/\alpha)x_D$ and the 24-norm of $1_G(x_D)_+$ is below 0.228 by [the centered comparison](../../signed/credit.md#moments-and-quantiles) and [the split conversion](../../splitprice/README.md). Apply Hölder at mass at most one. Here $g_{\rm gap}=S-\alpha\cdot509958579976$.
* For every fixed $j$ write $X=(Y_j-19264)/1000$. Then
  $$
   \langle X\rangle\ge-0.078,\qquad
   0.499\le\langle X^2\rangle\le0.757,\qquad
   \langle X^4\rangle\le1.59 .
  $$
  Both $L_j$ and $M_j$, denoted individually by $D_1$, satisfy
  $\langle D_1-9632\rangle\ge-78$ and
  $\langle(D_1-9632)^2\rangle\le442000$.

For the second moment the constant term is $629408\langle1\rangle$. The absolute nonconstant error is at most 127181. This follows by subtracting the grid constant from the absolute expansion at event mass parameter one, before any signed deletions. The low and middle terms at degree two each have grid constant 314704. The low projection error is below one. Keeping the middle terms in the same nonnegative expansion gives the separate ceiling 442000. Use the [signed fourth estimate](../../fiveactive/moments.md#signed-terms-on-the-entire-draw) only for the upper fourth moment. These are integral estimates on a restricted prefix law. In the event-mass formulas one uses the whole experiment of mass one with every restricted integrand zero elsewhere. All L2 signs remain free. [moments.py](moments.py) checks these constants. The first moment uses the following sharper estimate.

## A first moment from sixteen mask blocks

For every physical channel choose twelve active T1 cells among the rows above and four L1 low cells. At position $1024b+p$ the T1 row is $\lfloor(1024b+p-15808)/128\rfloor$ when in range. The four earlier cells satisfy $\lfloor(1024b+p)/16\rfloor=0\bmod3$ with $b<12$. Each comes from an L1 column with 44 active T0 slots. [first_moment.py](first_moment.py) checks every channel. The choices for one channel use distinct L2 masks. They need no joint law of their input cells.

For an integer scalar $z$ use the normalized 256-point transform of $d((z-d(z))/16)^2-43/2$ with $d(z)=((z+8)\bmod16)-8$. Each value occurs in a cyclic run of sixteen, so frequencies divisible by sixteen vanish, including the constant. Fix one output site $i$ and a frequency $k$. Averaging the signs at fixed supports gives, in absolute value, a product of $|\cos(\pi k x/128)|$ at the shifted packed inputs $x$. Wrap signs disappear in this absolute value.

For $k=1,127$ and the conjugates retain all sixteen chosen blocks. For the other frequencies keep just the twelve T1 blocks. Let $n$ be this number. Hölder over the blocks bounds the integral by the largest marginal upper bound on the product in a single block with every cosine raised to the power $n$. This applies with the actual random supports. For a T1 cell compare the nonnegative product to the independent digit grid with density $(2^{32}/q)^{128}$.

On an earlier low cell we need only the sixteenth power of the first cosine, since $|\cos(127\pi x/128)|=|\cos(\pi x/128)|$. The [logical L1 bias](../../lowcost/low_charge.md#l1-marginal) is at most $2^{-96}$ for every nonconstant label modulo sixteen, from the 44 slots. Extend the logical low residue before dropping prior stops. A single factor on a singleton, sum or difference of two logical digits has sum of absolute normalized Fourier coefficients at most four. On its grid of size $N=16$ or 256 the constant is at most one and the others sum to at most $\sqrt{(N-1)\operatorname{Var}(f)}\le3$ by Parseval and Cauchy. The script checks the three variances by outward intervals. For a fixed support the 31-factor product thus costs at most $2^{-96}4^{31}$ beyond the independent grid. The Fourier comparison is on the original L1 cell before trace packing, allowing correlations with all other cells.

On the independent grid multiply generating polynomials for the 32 singleton positions and 48 disjoint pairs in [the packing map](../../law/prefix.hpp#L32). A pair with factors $u,v$ has polynomial $1+\mathbb E(u+v)z+\mathbb E(uv)z^2$. The last coefficient uses the *same* two input digits. For the first harmonic split the first $2^{98}$ supports into complete colex layers. In a layer fix the forced positions and retain the degree for its free subset. A forced member of a pair, for example, gives $\mathbb E u+z\mathbb E(uv)$ when its mate is free. Use the shifts $i-s\bmod128$ for each $i$. For all other harmonics enlarging to every support of size 31 with the same denominator suffices.

After multiplication by the absolute Fourier coefficients and the physical site weights, the contributions on the two middle channels are below 76.632 and 0.017 respectively. Thus $|\langle M_j-9632\rangle|<77$. The earlier [low projection](../../fiveactive/moments.md#replacing-low-powers-inside-moments) contributes less than one at first order, giving the claimed lower means.

## A lower price on the last 240 columns

Take $j=272,\ldots,511$. Write $D(x)=(9632-x)_+/1000$ and
$$
 H(x)=8600D(x)+1500D(x)^2,\qquad e_j=[H(L_{j-2})+16H(M_{j-1})]/17 .
$$
The first and second moments above give $\langle D(D_1)\rangle\le0.372$ by $2u_+=|u|+u$ and Cauchy. Hence $\langle e_j\rangle\le3863$.

The following rows use $X=(Y_j-19264)/1000$. In each row the fourth-degree polynomial is $Q(X)=q_0+q_1X+q_2X^2+q_4X^4$. The energy argument in the price formula must be at least $u$. The budget must be at least $b_0$. The constant term of each signed penalty alone gives 400 and the two tabulated moment budgets both give at least 1030.

| $u$ | $h$ | $c$ | $(q_0,q_1,q_2,q_4)$ | $K$ | $b_0$ | $\langle Q\rangle$ at least |
|---:|---:|---:|---|---:|---:|---:|
| 694488 | 7500 | 255485 | (79000, 87000, −38000, 0) | 130000 | 1030 | 43132 |
| 0 | 6900 | 259048 | (6350, 94000, 69700, −6200) | 440000 | 400 | 23914 |

For either row
$$
 Q(X)\le K,\qquad Q(X)-e_j\le f_j. \tag{1}
$$
Here is an exact way to check it. Choose a single bin $v=\lceil(Y_j+h)/50\rceil$ in the maximum defining $f_j$. Its required high contribution is between zero and $h$. Put
$$
 Z(r)=\frac{\max\{126976h-448\cdot83776,\ 3(256\sqrt h-r)_+^2\}-3\cdot54.408u}{126976000}.
$$
This bounds $z_j(v)/1000$ from above and is positive even in its first branch. Both signed polynomials are increasing above their respective minima. At nonnegative arguments the larger polynomial is $g_*(x)=31(x^4+4(1.08)^3x+3(1.08)^4)+460(x+1.08)^2$. Thus the subtracted penalty is at most $g_*(Z(r_j))$. This function of $r_j$ is convex and nonincreasing. At the 9,633 integers $0\le x\le9632$ check $g_*(Z(17\sqrt x))\le c+H(x)$. Larger $x$ follow by monotonicity. Jensen with weights $1/17,16/17$ now gives a penalty at most $c+e_j$.

The [actual comparison curve](../../fourword/residual/README.md) for band 3 includes the intervals starting at 4224 and 5464. In either interval starting at $x$ its ratio at bin $v$ is at least
$$
 \frac{\mathrm{level}[v+\lceil(5(x+8)-1)/50\rceil]}{5(p_3(x)-1)} .
$$
Use the larger ratio, subtract $3/5$, multiply by $10^6$, subtract $c$ and take the positive part. The resulting lower bound on $f_j+e_j$ dominates $Q(X)$ for all 57,345 integer $Y_j$. [lower_bound.py](lower_bound.py) does this check on the original tariff. The tabled means follow from the preceding moment bounds. There is no maximization over unobserved physical image values in the lower estimate for $W_j$.

## Retaining the actual weights and the cap

Each of the five T2 cells in these columns belongs to blocks 0–28. In particular none is a split position of block 29. Set $w_*=345000000$. The [lower price guide](../../lowcost/low_charge.md) gives $W_j\ge5(p_3(\lfloor s_j/5\rfloor)-1)$. The tariff check at every floor implies
$$
 (1-W_j/w_*)_+\le (4000-s_j/5)_+/1000 .
$$
By convexity, average the five separate cell deficits. The 128-digit grid with weights one on 32 entries and two on 96 gives an upper mean below $1/400$ after density $201/200$ and division by 1000. No joint image assumption across these cells is used.

On $G$ set $a_j=W_j/w_*$ and let
$$
 N=\sum_{j=272}^{511}\left[Q(X_j)-e_j-K(1-a_j)_+\right].
$$
By (1), $N\le240K$ and $N\le\sum a_j f_j$. For $a_j<1$ split $Q-e_j$ at weights $a_j,1-a_j$ and apply its two bounds. For $a_j\ge1$ use $f_j\ge0$. Outside $G$ zero every summand and the normalized total $U=1_G V/w_*$, taking dummy $a_j=1$. With $T_\mathrm{raw}$ unchanged, either $T_\mathrm{raw}\ge b_0+2400$ or $N\le U(T_\mathrm{raw}-b_0)$. It follows that
$$
\begin{aligned}
 N &\le(1480-b_0)U+240K\,1_{\{T_\mathrm{raw}>1480\}},\\
 N &\le(1480-b_0)U+240d\,(T_\mathrm{raw}-1480)_+
\end{aligned}
$$
for $d\ge\max(850000/(240\cdot345), K/(b_0+2400-1480))$. Integrate using the lower bound on each polynomial mean, the two deficits and $\mathbb E U\le590000/345$. This proves the table in the statement.

[SignedEvent.original and SignedEvent.variable_energy](../pool/modules/SignedEvent.lean) prove the two conclusions from the exact finite hypotheses in `Fits`. All the Lean quantities are rational. Use the smaller quote $q_j^*=1_G(Q(X_j)-e_j)_+$ and set the Lean score to zero off $G$. On $G$ set it to
$$
 b_0+\min\left(2400,\frac{\sum_{j=272}^{511}a_jq_j^*}{U}\right).
$$
Here $U=V/w_*>0$. This score satisfies `Fits.bill` by splitting at the minimum. It lies below $T_\mathrm{raw}$ since $B\ge b_0$, $C_V\ge2400$, $q_j^*\le f_j$ and the omitted prices are nonnegative. Take `minor` and `loss` to be $1_G Q$ and $1_G e_j$. For the exact remainder use the adjusted rational minorant and loss from [the supplement](remainder.md) in the same construction. Monotonicity transfers both conclusions to the real score. The proof of the physical hypotheses uses the written source arguments and integer checks above. The Lean gate does not verify the sampler or the physical comparisons.
