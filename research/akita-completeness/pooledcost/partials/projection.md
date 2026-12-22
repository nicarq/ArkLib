# Pricing a hit chosen after seeing the setup

Let n be 4,096. Use the [actual partial opening V](phase.md) of one row. Write l for the n balanced hexadecimal digits of its 512 scalar readings, each in $[-8,7]$. Suppose success requires l to belong modulo q to an F-linear space of dimension at most p, chosen before the opening point. This space and p may depend on the native products and all the other pre-point observations.

For example take an output character nonconstant on both small components in block 14 or 15. Observe all data needed to fix the source as a function of the point while leaving an affine uniform setup fiber. If the character does not cancel on this fiber, its pullback belongs to the observation dual restricted to its band. Project this intersection onto the two big entries for the chosen row. Undo the common small multiplier and the packing to get the stated necessary condition with p the dimension of that projected space. A character supported on 64 consecutive coefficients, either half of a target, automatically has both components active. For a joint character use the restriction to the entire set of bands, then project to one such target.

## A real projection

Choose $p<s<n$ with $q^{2(s-p)}>(64s)^s$ and set $c=n-s$. Form the matrix with columns the integer vectors l at hits. Its minors of size s vanish. Indeed rank at most p after reduction makes the determinant divisible by $q^{s-p}$, while each column has squared norm at most $64s$ after restriction. See [the determinant comparison](../eightrows/detector.md#two-reductions-of-a-minor). Choose an orthogonal projector P of rank c killing all these vectors and the constant vector. This choice can use every possible hit for the current pre-point observations. With
$$
 x_i=(2l_i+1)/\sqrt{85},\qquad Z=(x^\intercal P x/c-1)^8 ,
$$
Z is nonnegative and equals one at every hit.

Take Fourier transforms on the **512 field readings**. The constant of Z is at most
$$
 M(c)=\rho_{512}H_8/c^8,\quad
 d=\lceil c-3c^2/(5n)\rceil,\qquad
 H_0=1,\ H_1=0,\ H_j=2(j-1)(dH_{j-2}+H_{j-1}).
$$
Indeed the uniform field grid has density at most $\rho_{512}$ relative to the independent hexadecimal grid under the [canonical digit rule](../../law/prefix.hpp#L11). On the latter grid x has independent entries formed from four independent signs weighted by $1,2,4,8$ divided by $\sqrt{85}$. Their squared weights sum to one and fourth powers to at least $3/5$. Apply [the even moment estimate](../eightrows/detector.md#an-even-moment-on-the-independent-grid). Each monomial in Z contains at most sixteen individual digits, so its frequencies touch at most sixteen times, as required in the phase estimate.

## Two different bounds for the Fourier coefficients

Write $h_i$ for the pointwise absolute value of the Fourier transform of $x_i$ and $\ell_i=\sum h_i$. The [linear digit calculation](spectrum.md) gives $\sum_i\ell_i^2\le nR$, $R=1507$. The diagonal part of the quadratic form has Fourier norm at most nR. Its off-diagonal part has norm at most $nR\sqrt{c-c^2/n}$, by Cauchy on the entries and $\sum_i P_{ii}^2\ge c^2/n$. Thus
$$
 \|\widehat Z\|_1\le N(c)^8,\qquad
 N(c)=1+nR(1+\sqrt{c-c^2/n})/c.
$$
This bound is valid pointwise in the observations, for all projectors.

We need a separate **common** coefficient bound to pay for the events $B_u$ in [the phase comparison](phase.md#a-stronger-estimate-for-a-fixed-frequency). Define the nonnegative array
$$
 L=n\,1_{\{0\}}+\sum_i h_i*h_i+\frac12\sum_{i\ne j}h_i*h_j,\qquad
 L_* = n+nR(1+n/2).
$$
Convolution is on the frequency group. Since $2P-I$ is orthogonal, every off-diagonal entry of P has magnitude at most half. Its diagonal lies in $[0,1]$ and $c\le n$. Consequently $c^8|\widehat Z(u)|\le L^{*8}(u)$ for every frequency, where the right side is the eightfold convolution. Cauchy gives $\sum L\le L_*$. These arrays have no dependence on the tape, the width, the character, or the chosen projector. With $b_0=2^{-105}$ put
$$
 Y(U)=(b_0 L_*^8)^{-1}\sum_{u\ne0} L^{*8}(u)1_{B_u}(U).
$$
Then $Y\ge0$ and $\mathbb E_U Y\le1$ on the original law by the per-frequency probability bound. Frequencies outside the specified support size have zero weight. All uses of the same row and the same eight slots can use this same Y.

## Conditional bound

Outside the single common exception C the conditional hit mass at fixed pre-point data is bounded by
$$
 \begin{aligned}
 \mathbb E_{\rm point}[1_{C^c}1_{\rm hit}]
 &\le G(c)+D(c)Y(U),\\
 G(c)&=M(c)+3Q^{-3/2}N(c)^8,\\
 D(c)&=(6/Q)b_0(L_*/c)^8 .
 \end{aligned}
$$
Use the constant of Z multiplied by at most one. Apply the two terms of the last [phase inequality](phase.md#algebra-of-the-three-variables) with the respective coefficient bounds above. In this application the whole S1 row is observed, including the native digits on which $B_u$ depends. Thus Y is fixed on the fiber being used. The inequality bounds the integral of a nonconstant target character there as well, in absolute value, because off a hit its fiber mean is zero. For adaptive widths, the coefficients of Y must be bounded before using its raw mean. The comparison does not condition the law on avoiding C.
