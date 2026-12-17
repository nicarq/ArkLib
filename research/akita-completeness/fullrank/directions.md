# A separate sufficient test for smaller partial-opening bias

[Question](question.txt) · [Independent suggestion](opus.json) · [Rank check](directions.cpp) · [Moment comparison](directions.json)

This test is optional. It is absent from the 174-bit estimate. Claude Opus 5.5 suggested the three-variable summation and the simultaneous quadratic-span test. Below the exceptional set is bounded directly by counting lines and singular points.

## Statement

Take a fixed multilinear table $F:K^9\to K^{32}$ with $K=\mathbb F_{q^4}$ and $Q=q^4$, evaluated on a fresh independent uniform endpoint. Write $P=\lambda\cdot F$ for a nonzero direction $\lambda\in K^{32}$. By the trace pairing all nontrivial scalar additive characters are of the form $\psi(P)$ for one fixed nontrivial character of $K$. For three distinct axes $a,b,c$, let $\delta_{a;bc}$ denote the determinant of the two-by-two coefficient matrix of $\partial_a P$ in $b,c$. It is also the determinant of its Boolean square of values, since passing to differences is unimodular.

Fix axes $i,j,k$. Suppose $\delta_{k;ij}$ and all seven $\delta_{i;jl}$ with $l$ outside $i,j$ are nonzero polynomials in their six remaining variables for this direction. Then
$$
 |\mathbb E\psi(P)|\le 2Q^{-3/2}+117Q^{-2}.
$$

## Summation and exceptional points

Write $P=Axy+Bx+Cy+D$ in axes $i,j$. For fixed remaining variables, character orthogonality gives the average over $x,y$ as
$$
 Q^{-1}\mathbf 1_{A\ne0}\psi((AD-BC)/A)
 +\mathbf 1_{A=B=C=0}\psi(D)
$$
with the first term set to zero where $A=0$. The coefficient of $t^2$ in $AD-BC$ for $t$ on axis $k$ is $\delta_{k;ij}$. It vanishes on a fraction at most $12/Q$ of the six other inputs by the degree bound. Their contribution to the first term is at most $12/Q^2$.

Otherwise a nonzero constant denominator gives a quadratic Gauss sum of magnitude $\sqrt Q$ by squaring and using orthogonality. An identically zero denominator contributes zero. For a nonconstant denominator, substituting $z=A(t)$ gives a constant plus $az+b/z$ with $a\ne0$ on $K^\times$. When $b=0$ the sum has magnitude one. Otherwise rescale by $a$ and use [Weil's bound as stated by Katz, page 1](https://web.math.princeton.edu/~nmk/clauscar53.pdf#page=1) to bound it by $2\sqrt Q$. Division by $Q$ for averaging and by $Q$ for the preceding two-axis sum gives $2Q^{-3/2}$.

For the second term it suffices to count $A=B=0$. At a common zero where $\partial_l A\ne0$, write $A=a t+b$ and $B=c t+d$ in that variable. Then $ad-bc=0$, which up to sign is $\delta_{i;jl}=0$, and $t$ is uniquely determined. The cost is at most $12/Q^2$ per axis. Union over seven axes costs $84/Q^2$.

For any nonzero multilinear polynomial on $m$ variables, the mass where its value and all first derivatives are zero is at most $\binom m2/Q^2$. For the induction, a constant is immediate. Otherwise split off a variable with nonzero coefficient polynomial $g$, writing the expression as $xg+h$. Singularity requires $g=0$. When its gradient is nonzero the remaining derivative equations determine at most one $x$, costing at most $(m-1)/Q^2$ by the degree bound for $g$. Singular zeros of $g$ cost at most $\binom{m-1}2/Q^2$ by induction. Apply this with $m=7$ to $A$, which cannot be identically zero under the determinant hypotheses. This adds $21/Q^2$. The total coefficient is $12+84+21=117$.

## All directions and controls

At each of the $3^6=729$ settings of the other six coordinates in $\{0,1,2\}$, expand the determinant as a quadratic form in $\lambda$. Keep its $32\cdot33/2=528$ coefficients. If these rows have rank 528 for each of the eight determinants, no nonzero $\lambda$ can vanish throughout, since the vector of its degree-two monomials contains a nonzero square. Thus the bound holds simultaneously in every direction. This sufficient test requires the full nine-axis endpoint.

The [control program](directions.cpp) uses synthetic tables over the prime subfield. Ranks are unchanged by extending scalars to $K$. The first table has 32 small prime-field coordinates per vertex with a fixed pseudorandom seed. The second is constrained to a line, and the third is zero. [All eight ranks](directions.log) are respectively 528, 1 and 0. These tables carry no claim of honest reachability. Applying the test to a genuine extension-valued table needs arithmetic in $K$.

As an illustration, [replacing the bias coefficient](directions.py) in the [previous harmonic majorant](../coupling/rows.md#a-trigonometric-majorant-on-the-prime-field) at tilt .0006 reduces the log of the single-partial upper estimate from about 55.18 to 27.68 on a passing table. This is the change in a moment bound. It does not measure a probability of admission or the fraction of histories satisfying the test.
