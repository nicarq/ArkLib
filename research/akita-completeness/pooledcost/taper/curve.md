# A price for one uncertain image and four partners

Use [the designated-row function](../population/prices.md#the-designated-row-also-limits-the-image-sum) of class zero, interpolated at integer sums with the final chord extended to $5L$, $L=14336$. Call it J. It is increasing and convex. Use $b=b_0$ and $\nu=1.130349$ from [the original scores](../bridge/README.md#what-to-measure). Set $\kappa=3/2$. For an energy y in one chosen image define
$$
 f(y)=\frac1{64}\left(\max_{0\le e\le L,\ e\text{ integral}}
     \big[J(y+4e)-(4\kappa/5)(b(e)-\nu)\big]-\nu\right).
$$
Each term is convex and increasing in y, so the maximum is as well. For the four other actual enlarged energies $e_i$ of this column, Jensen gives
$$
 J\left(y+\sum_i e_i\right)
 \le\frac14\sum_i J(y+4e_i)
 \le\nu+64f(y)+\frac\kappa5\sum_i(b(e_i)-\nu).
$$
The same argument works if y itself exceeds 7,800 because J is extended. Only the true sum must stay in the range of the original designated-row comparison.

Apply this to images 290–293. Their four distinct residues and all partners are in class zero. They are not the [designated structural zero positions](../rotations/grid.md). After dividing by 512 and summing over the eight planes of one target, replace its original centered score by the **average** of the eight f values. Multiply each partner score by $\kappa$. Other positions keep their previous coefficients, including the disjoint block 15 replacements whenever needed.

[The calculation](column_curve.py) forms the exact J on every integer and checks nonnegative, increasing successive slopes. To evaluate f, choose the largest maximizing e at each y. This choice is nondecreasing because $J(y+4e')-J(y+4e)$ is nondecreasing in y for $e'>e$. After evaluating the midpoint of an interval of y, restrict the two recursive searches accordingly. Round the resulting f values up in trillionths.

## A nonnegative price on a full interval

Use a separate quartic on $X=(y-4816)/400$ for each combination of digit level and width interval. The last five levels use the same mesh and the same coefficients. [The table](quartics.txt) has four sets of eight rows ordered by increasing width in [the rank table](../maskrank/response_rank.log). Each row gives the coefficients of powers one through four in trillionths. They are numerical choices from a linear optimization. No optimality is required.

Let R denote the resulting polynomial with zero constant. Choose z as the upward rounding to trillionths of the maximum of $-R(X)$ on the integer y grid. Choose t the same way from $f(y)-R(X)-z$ using the rounded f. Both are nonnegative. For $R(X)=aX+b'X^2+cX^3+dX^4$, round up
$$
 \epsilon=\frac{2|b'|+6\cdot24|c|+12\cdot24^2|d|}{8\cdot400^2}
$$
in trillionths and put $P=R+z+\epsilon$. Since $|X|\le24$, the second derivative bound on each unit y interval makes $\epsilon$ sufficient for the interpolation error. Indeed adding and subtracting a quadratic with second derivative equal to this curvature bound brackets the error by that bound times $\theta(1-\theta)/2$ at fractional position $\theta$. Convexity of f gives on the entire interval
$$
                       P(X)\ge0,\qquad f(y)\le t+P(X).
$$

## Conditional comparison

Take the two actual doubled halves of a plane. Their average is its true energy. Apply convexity of f, then monotonicity at the [upper half energy](planes.md#exact-arithmetic-and-the-physical-half), then the quartic estimate. For retained weight $u\in[0,1]$ the result is at most $u t$ plus the unweighted average of the two nonnegative test values. Keep the common indicator I of [the four-output comparison](../maskrank/comparison.md#character-cancellation) on these tests. Drop the other restrictions, using first-passing transport on nonnegative quantities.

At a fixed pre-mask transcript and point, write $m_j$ for the moments of one upper half on the uniform field grid and N for its Fourier norm bound in the same normalization. Write $P(X)=\sum_j P_j X^j$. The raw integral of I times one test is at most
$$
              \sum_{j=0}^4 P_j m_j+\eta(p)\sum_{j=1}^4 |P_j|N^j .
$$
The constant coefficient is nonnegative. Every other character of that half is covered by the conditional bound with I inside the integral. The Fourier norm of a product is bounded by the product of the norms. The signed coefficients in the first term and absolute coefficients in the second are essential here.

Use the average over all eight levels. Multiply the second price, the entire last display, by $1.000421/w_0$ with $w_0=.003982$. Maximize the sum of the four thresholds and the sum of the four second prices **separately** over intervals whose lower endpoints sum to at most 9,458. The selection of a width is measurable at the transcript. Thus the first maximum multiplies $v=\int u$, while the second multiplies $w_0$ with no assumption that v reaches this value. The [result](column_curve.log) for these four scores together is
$$
                   .034668763743 v+.019450847124 w_0 .
$$
This excludes the additional half-copy of each partner, which enters [the aggregate calculation](README.md#the-aggregate-calculation) separately. There is no use of joint uniformity over masks, targets, halves or planes.
