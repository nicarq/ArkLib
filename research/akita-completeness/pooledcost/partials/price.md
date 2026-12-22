# Paying for the choices at the opening point

Use the [two-mean comparison](../eightrows/means.md#integrating-the-line) with the same retained weight u, total v above w, and $w_0=.003982<w$. Charge only nonnegative tests after dropping unrelated restrictions and transporting from earlier selections at $d_0=1.000421$. All opening images here are class 3 with five partners including themselves.

## A single position under the projector estimate

For $x=(E-4816)/400$ and the actual tariff $b_3$, [partial_price.py](partial_price.py) verifies the convex upper bound on a plane at every integer energy
$$
 \frac{1000(b_3(E)-\nu_3)}{512m_3}
 \le a+bx+cx^2+g x^k,\qquad k\in\{4,6\},\quad c,g\ge0 .
$$
The coefficients are $(426699-465368,215154,C,G)/(1000\cdot512m_3)$. Take C from the table in the code, multiplying the tabulated entry by 1,000. Choose the smallest nonnegative integer G giving the displayed upper bound by rounding up the largest necessary ratio. The convex polynomial is evaluated on twice the energy of each half. Averaging the two answers dominates its value at the true energy, as in [the half comparison](../lanes/README.md#a-lower-degree-price-for-two-targets).

On one doubled half put $A=\sum(a+bx+cx^2)$ and $J=g\sum x^k$ over the eight planes, with $o=1/4$ and $r=2$ or 4. For any $h>0$ use
$$
 u(A+J)\le u\left(o+\frac{r-1}{r}h\right)
              +\frac{(A-o)^r}{rh^{r-1}}+J.
$$
This is the tangent inequality of [WindowMeans.two and four](../pool/modules/WindowMeans.lean), followed by dropping u on the two nonnegative terms. Denote their sum by P. On the independent digit grid compute its mean M by the signed [moments of a doubled half](../upperdigits/plane_prices.py), combining the eight independent plane polynomials by binomial expansion. The Fourier norm bound N uses the same single-plane bounds, now applying absolute coefficients and the triangle inequality before raising to the power r. The sum of absolute norms of the eight monomials $x^j$ is at most eight times the average in `monomial(j)`. There is no assumption of independence of actual half outputs.

For each fixed transcript use [the two coefficients](projection.md#conditional-bound) $G(c'),D(c')$ of the projector bound at projection rank $c'$. On the smallest widths instead use $12/Q,0$ from [the short test](exposure.md#a-short-test-for-width-at-most-508). Each nonzero frequency on a half has both signs. Thus P costs at most
$$
      \rho M+G(c')N +D(c')N Y,\qquad \rho=q/(q-99\cdot128).
$$
Here $\rho$ is an upper bound on the density needed for the 64 independent field readings of the constant frequency. The other terms multiply the actual conditional absolute bias bounds. The two halves have identical estimates.

Form three prices in thousandths of the original score. Use the coefficient of u, then $d_0(\rho M+G(c')N)/w_0$, then $d_0D(c')N/w_0$. [The table](partial_price.log) rounds each up in trillionths of the original score. For the last position in block 14 use cap 2,048 and the parameters of `single`. For block 15, use the first width at least $p_a$ for every retained position in the zero-rank case. The tabulated t fixes $o+(r-1)h/r=t/10$ in the thousandth units. These parameters only choose the comparisons.

## Partners when an omission can follow the setup

The [column replacement](../overlap/price.md#the-new-column-payments) adds at most .044410246 to the center per omission plus twice the scores of its four partners. For image $150+a$ these partners have indices $22+a,86+a,214+a,278+a$. The omitted residues are distinct. The choices depend on observations, so all **potential** partners must be included when dropping a selection indicator from a nonnegative excess.

For cap k on the number of omissions choose the [single whole-image threshold](../eightrows/excess.md#whole-groups-and-split-images) t at share $kw_0/10$, with grid excess f. Three partners per omission have whole comparisons. Charge $6t$ per omission and $60d_0\rho_{1280} f/w_0$ once in all, including two copies of each of thirty possible individual excesses. On the remaining partner use [the seven prices](../pairgrid/price.md#summing-over-the-ten-bands). For the coefficient of u charge twice the maximum threshold over every possible width, per omission. For each of the other six coefficients maximize the sum over **all** four candidates in block 8 and all six in block 9 separately, using the same width constraints, then charge twice their sum once. In these bounds a candidate contributes the same nonnegative tests as before. Each common random quantity is integrated after taking the deterministic coefficient bound.

The [calculation](opening_cases.log) gives a price per omission and a total additional price. At $k=1$ these are .055038596 and .016763664. At $k=3$ they are .054258596 and .018171110. The cost of the exceptional leaves of the whole comparisons already covers the additional copies, as [checked earlier](../fullgroups/README.md#cost-on-the-retained-histories).

## Using all three rank cases together

For $d\ge2048$ use the joint uniform half comparisons on all ten targets. For $d=1024$ use up to ten single-target uniform half comparisons plus one possible omission. These cases use the [uniform grid prices](../eightrows/excess.md#whole-groups-and-split-images), applied to either half by convexity. For a result restricted to $d\ge1024$ the latter price also works at the higher ranks, by using the individual comparisons everywhere.

For $d=0$ use the three prices above. For each column maximize the sum over the ten positions. The first width costs zero in the enumeration. Each later width costs the preceding cap plus one. An omitted target costs 2,451 in width and contributes the per-omission price only to the coefficient of u. At each step keep the largest sum at each total width up to 9,458. Thus all choices allowed by [the direct-sum bound](exposure.md#zero-d) are included.

The resulting maxima before adding partner remainders are .189275788 for thresholds, .039047404 for the conditional means, and .000012837 for the coefficient of Y. The first two also dominate the separate threshold and mean sums for ten single-target comparisons and one omission at positive d, using the same $k=3$ partner comparison. The third is nonnegative and no Y term is needed for positive d. Hence **one set of bounds** works across the three cases. Multiply the threshold bound by v. For the other two drop u on nonnegative terms, transport and use the raw mean of Y at most one, then divide by $v>w_0$ as included in their prices. In particular the rank partition does not incur multiple copies of the retained weight or an assumption that the component weights separately exceed w. The total block 15 price including the partner remainders is at most .246507138 after rounding the sum once.
