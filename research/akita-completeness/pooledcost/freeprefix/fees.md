# Paying on the retained prefixes

Use the [two-coefficient estimate](../population/prices.md). Write $X_\ell$ for the scaled response fee and Y for the image fee with scale $\alpha$, on the original reached L2 submeasure. Both are clipped at one. For every input we start with
$$
 \Pr[H_3]\le 2307/10^9+\frac{200}{199}
       (1/65536+X_\ell+Y).
$$
Use [the activity charges](../activity/scaled.md#the-scaled-response-fee) including the full allowance for exceptions. With B equal to 1,988,606 or 3,899,891 billionths according as all rows or at least 977 are active, take $10^9X_\ell\le 1+\lceil \ell(B-1)\rceil$. This follows by scaling the actual hinge calculation before clipping, as in that proof.

## One optional omission

Use the [actual five prices](../bridge/README.md#what-to-measure), the enlargement on the designated row and $B_0=19190611/32000000$ for the center of the 300 scores. Without omission use the unmodified sum. With omission allow any energy in image $u=150$, target zero of block 15. It has class 3 and its four partners are $22,86,214,278$. Apply the [designated-cell inequality](../overlap/price.md#the-new-column-payments) with $m=5$ and maximum energy 14,336. Replace the omitted image by deleting its centered term and tripling each of the other four centered terms. This raises the upper center by at most
$$
 (h_3+7\nu_3/5)/64 = 16431791/370000000 .
$$
Here $h_3$ is the intercept computed by [omitted](../overlap/payments.py). This price uses the 7,800 ceiling at the designated plane and the existing exception charge. All other columns are unchanged. Thus the center c can be .600 without omission or .645 with omission.

## Numerical envelopes

Group the first 29 blocks jointly **within each block** for the joint test. Use one group per physical image for the marginal test. In either case exclude the omitted image if applicable. Let $v_j$ be the sum of centered terms in a group, using their indicated multipliers. On a structural zero we can take zero, since both zero and 4,816 at the designated cell have price at most the reference. For block 29 use ten separate groups and take $v_j$ and the nonnegative correction $e_j$ from the [quadratic comparison](../bridge/comparison.md#the-tests). On the earlier blocks put $e_j=0$.

Use [column_law.py](column_law.py) on the independent **reference digit grid**. It forms the first six signed moments of each centered group by the binomial identity, including the factor $3^k$ on moment k of a partner. Use weights $w_j$ proportional to $1+\lfloor10^{10}\sqrt{\mathbb E_{\rm grid}v_j^2}\rfloor$. The grouping, omission choice and weights are fixed before seeing any coins.

For each row [prefix_cost.py](prefix_cost.py) uses a polynomial $P(x)=a+bx+dx^2+fx^6$ with coefficients divided by $10^{15}$ from `PROFILES`. It checks the chosen $(\alpha,\ell)$ and uses the [supporting lines and derivative brackets](../bridge/comparison.md#one-supporting-line-for-the-full-sum) on the full real line for
$$
 P(x)\ge \Psi(\alpha(c+x/20)).
$$
Since P is convex with positive leading coefficient, the two endpoint tangent checks bracketing each minimizing argument suffice. In particular it is nonnegative. With weights summing to one, the image fee is bounded by the clipped sum of $w_jP(20v_j/w_j)+44e_j$ using convexity of $\Psi$ and slope at most 44. This remains valid for the modified payment before separation, since the omission bound applies to every supporting inequality.

## Returning to the honest law

Discard failures of the [prefix test](README.md#a-test-before-the-later-masks) once. On raw L0 passage their cost on the reached L2 measure is at most $1.000421p$ by [first success](../centered/selection.md). For the [first 29 blocks](prefix.md) discard the stated losses using 240 individual allowances on the ordinary blocks. For the [last block](opening.md) also discard the two common exclusions. [The aggregate check](prefix_layout.log) gives a total less than $2^{-60}$ after transport, besides $1.000421p$. Dropping later restrictions on each remaining nonnegative group test allows its own observation order and extension where the response fails.

Write $d=1.000421$, $\rho_n=q/(q-99n)$ and $M_j$ for the grid expectation of the group test. Charge $d\rho_{1280}\max(M_j,w_jP(0))$ for each of the first groups, allowing a structural zero. On each final image the bias $2^{-170}$ applies to every nonconstant character on the retained submeasure. Use the [Fourier norm calculation](../bridge/comparison.md#comparison-on-the-original-output-law) with the full spectral sum $N_j$. The cost is at most $d(\rho_{128}M_j+2^{-170}N_j)$ by Fourier inversion. Indeed its constant coefficient has weight at most one and is the mean on the uniform field grid, dominated by the indicated independent digit grid since the test is nonnegative. The calculation also checks $N_j\le2^{96}$. No group law is required after conditioning on later success.

[The output](prefix_cost.log) lists ceilings in billionths before adding the cost of p. It includes both response columns for each pair of coefficients. Take the smaller joint bound independently in each column. The coefficient on p in the final estimate is $200d/199$.
