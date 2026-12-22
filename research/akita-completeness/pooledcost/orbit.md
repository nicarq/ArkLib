# Which short periods supply three templates?

Fix one of the nonzero [periodic rows](reach.md), with an admitted ordinary query, either unsigned or with the listed row signs. Work with the [raw L0 masks](../fiveactive/sources.md#the-common-mask-sum) before selection, absorbing each fixed row sign into all signs of that row. Use the same 73,231-byte schedule. For the digit-column period $p$ write $k$ for its largest power-of-two divisor, $g=2k$, $m=6p/g$. The list gives $m=3,9,15,21,27$. Write $P_j$ for the 2,048-entry integer coefficient polynomial at position $j$ in the period.

Here is a sufficient condition for the [three-template prices](periods.md). At least one of the following must hold.

1. $P_{j+k}\ne P_j$ for some $j$, with indices modulo $p$.
2. Some coefficient of $\sum_{j=0}^{p-1}P_j$ is nonzero modulo 63.

The argument works separately in both large field factors and excludes a single collection of early events on the raw law. In the first case we prove that six consecutive shifts are independent, starting anywhere. In the second case, if the first condition fails, the shortened string has three independent templates. The conclusions are on an L0 pass off the stated exclusions.

## Lifting the missing orders

The 60 early S1 rows come from the repeating string of $6p$ slots, each holding one of the six balanced radix-eight digits of $P_jR(X^{32})$ on the L0 pass. Here $R$ is the common stride-32 mask sum. Restriction to 256 successive slots is injective on such strings. Steps 256 and 1,024 each generate the translations by $g$. Work in one degree-1,024 field factor $K$ of $X^{2048}+1$ over $\mathbb F_q$, $q=2^{32}-99$. An element $X$ here has order 4096. The rank of the orbit of the entire string is the number of active $m$-th roots over a splitting field. To see this, separate the $g$ sequences of length $m$, traverse each at step $g$, and diagonalize the cyclic shift. A root is active if any sequence has nonzero evaluation there. Distinct roots give a Vandermonde matrix on those components. Rank is unchanged by scalar extension or by changing the generating step.

Suppose the rank is at most five. For an order $n\mid m$ with $\varphi(n)\ge6$, at least $\varphi(n)-5$ primitive roots must be missing. We will show that the corresponding evaluations vanish on the integer sequences at *all* primitive roots of that order, including for the other large factor. We will also use the same lift for orders one and three if any such root is missing. Order five needs a different argument below.

The coefficient field matters when separating coordinates. Put
$$
 f=\operatorname{ord}_n(q),\quad h=\gcd(f,1024),\quad T=X^{1024/h},
$$
with $f=1$ for $n=1$. The order of $T$ is $4h$, and $q$ has order $h$ modulo $4h$. The subfields $K$ and $\mathbb F_{q^f}$ intersect in $\mathbb F_{q^h}=\mathbb F_q[T]$. The basis $1,X,\ldots,X^{1024/h-1}$ over this intersection remains a basis over $\mathbb F_{q^f}$ in the compositum. This follows since $1024/h$ and $f/h$ are coprime. In particular a relation with a primitive $n$-th root permits separation in **this** basis. Separation into 1,024 coordinates over $\mathbb F_q$ would fail when $h>1$.

For any sequence and basis index the corresponding evaluation is that of
$$
 A(t,z)=\sum_{j=0}^{m-1}\sum_{b=0}^{2h-1}a_{jb}t^bz^j,\qquad |a_{jb}|\le4 ,
$$
at $t=T$ and each missing root $z$. The coefficients come directly from the 2,048 integer positions in the original slot. Consider multiplication by $A$ on the integer ring
$\mathbb Z[t,z]/(t^{2h}+1,\Phi_n(z))$. Its rank as a free module is $d=2h\varphi(n)$. Over the rationals this is a field, since $4h$ and $n$ are coprime and $h$ is a power of two. The determinant is the product of all $d$ complex evaluations.

Each missing root gives a surjective reduction map onto $\mathbb F_{q^f}$ killing $A$. With $T$ fixed, two maps have the same kernel exactly when their roots are conjugate under powers of $q^h$. Each such class has size $f/h$. Consequently there are at least
$$
 L=\left\lceil\frac{\max(1,\varphi(n)-5)}{f/h}\right\rceil
$$
distinct maximal ideals when applying the lift. The product map is onto by the Chinese remainder theorem. Modulo $q$ the multiplication matrix has rank deficiency at least $fL$. Hence its determinant is divisible by $q^{fL}$, for example by Smith normal form.

For each complex $t$ average over all $m$ roots of unity in $z$. Parseval gives $\sum_{z^m=1}|A(t,z)|^2=m\sum_j|\sum_b a_{jb}t^b|^2$. Averaging over the $2h$ choices of $t$ then gives at most $16(2h)m^2$. Keeping just the primitive $n$-th roots and applying the arithmetic-geometric mean inequality to squared magnitudes bounds the absolute determinant by
$$
     \left(\frac{16(2h)m^2}{\varphi(n)}\right)^{d/2}<q^{fL}.
$$
[The integer check](periodic/constant_checks.py) verifies the strict inequality in every required case. In particular the squared-mean bounds for $(m,n)=(15,15),(21,7),(21,21)$ are 3600, 4704 and 2352. The corresponding exponents $fL$ are 12, 6 and 18.

Thus the determinant is zero. Multiplication in the rational field is singular only for zero. Since $A$ has degree below $2h$ in $t$, every polynomial $\sum_j a_{jb}z^j$ is divisible by $\Phi_n$ over the rationals and hence over the integers. This proves the simultaneous integer vanishing. The calculation for one or three uses only the assumption that at least one root of that order is missing.

## A difference when the orbit has length fifteen

If $m$ is 3, 9, 21 or 27, the only orders left under rank at most five divide three. The slot string therefore has period $3g=6k$ over the integers. With $m=15$ the remaining orders divide three or five and may occur together. In all cases consider the difference of the string with its translate by $6k$. The period-three part cancels. In the first cases the difference is zero. For $m=15$ it has period dividing $5g$. This argument needs no assertion about a single missing fifth root.

Suppose $P_j-P_{j+k}$ is nonzero somewhere. For $m\ne15$, recombination forces $R=0$ because $X^{2048}+1$ is irreducible over the rationals and there is no wrap on recomposition. This is covered by the [invariance loss](../oneextension/masks.md#exchanges-and-the-early-cyclic-rows) below $2^{-53}$. For $m=15$ fix a lane where the vector $U$ of lane polynomials of $P_j-P_{j+k}$ is nonzero. Its coefficients have magnitude at most 127. Use $\delta$ with $6\delta\equiv2\bmod 5g$, and write $(Pv)_j=v_{j+\delta}$ for cyclic permutation of column indices. Taking differences of slot digits **before** recomposition gives
$$
 UR=(I+64P+4096P^2)F
$$
in the dimension-64 negacyclic ring. Here $F$ is the difference of the first two digits combined at weights 1 and 8. The next two differences are exactly the translated first two by the period of the difference string. No digit operation on a difference is being assumed.

The linear map on the right expands the maximum norm by at least $4096-64-1=4031$. Take a nonzero component $W$ of its rational inverse applied to $U$. All coefficients of $W$ have magnitude at most $127/4031$ and $WR$ has to be integral.

Use the [60 unit-zero exchanges](../oneextension/masks.md#exchanges-and-the-early-cyclic-rows) at distinct pivots against one common reference. Off the loss $\Pr[\mathrm{Bin}(1024,0.175)<60]$, they give 60 conditionally independent fair bits, with
$$
 R=R_*+\sum_{j=1}^{60} b_j(e_j-e_{\rm ref}).
$$
At a fixed Hamming weight two successful words must be at distance at least 32. Otherwise their difference has no reference component and at most 31 entries of magnitude one. Multiplication by $W$ makes every coefficient strictly smaller than one in magnitude since $31\cdot127<4031$. Integrality forces the product to vanish, impossible for distinct words by irreducibility of $Y^{64}+1$ over the rationals.

Encode the bits by signs. A set of $N$ such words has squared norm 60 on the diagonal and inner products at most $60-2\cdot32=-4$ elsewhere. The squared norm of the sum is nonnegative and at most $60N-4N(N-1)$. Thus $N\le16$, as checked in [OrbitDistance.sixteen](pool/modules/OrbitDistance.lean). Across 61 weights the total exception is below
$$
       \Pr[\mathrm{Bin}(1024,0.175)<60]+61\cdot16/2^{60}<2^{-50}.
$$
The selected component $W$ is fixed by the request and applies to either field factor. The exclusion is common, with no count of field roots charged to the probability.

## The shortened period

If $P$ already has period $k$, the string has orbit length at most three. A missing primitive cube root forces invariance by $g$ by the lifting argument. Use the earlier $2^{-53}$ comparison. If the constant root is missing then every triple sums to zero over the integers. Since $g$ is even, recomposition modulo 63 with $8^2\equiv1$ gives
$$
       \left(\sum_{j=0}^{p-1}P_j\right)R(X^{32})=0\pmod{63}.
$$
The unshortened sum just repeats the shorter one.

Under condition 2 take a lane surviving modulo 7 or modulo 9. Modulo 7, multiplication by this lane in $\mathbb F_7[Y]/(Y^{64}+1)$ has rank at least 16 since 7 has order 16 modulo 128. Modulo 3 the corresponding minimum is 32. If the lane vanishes modulo three but survives modulo nine, divide the identity on that lane by three and work modulo three. These rank statements use the equal degrees of the irreducible factors of $\Phi_{128}$ over the two prime fields.

After the [support loss](../fiveactive/sources.md#the-common-mask-sum) below $2^{-84}$ each coordinate of $R$ uses at least 320 independent unit signs. Conditional on supports, Fourier inversion bounds the largest atom modulo 7 and modulo 3 by $(1+6(0.91)^{320})/7$ and $(1+2\cdot2^{-320})/3$. This uses $\cos(\pi/7)<0.91$. Expose the nonpivot coordinates first. The pivot probabilities multiply on this fixed sign fiber. Their powers 16 and 32 are below $2^{-43}$ and $2^{-50}$ respectively.

## Using the prices

For rank at least six, the first six consecutive shifts in the order of the step 1,024 are independent starting anywhere. Any shorter dependence would express one shift using its predecessors and bound the full orbit rank by five. In the shortened case take the three templates. Join the required early products to ten late products using [the signed determinant test](../signedcopies/rows.md). Its conditions use $6p+11\le256$, coprimality of $6p$ and eleven, and a loss below $2^{-504}$. For the long orbit, [the grouping into three, two and two blocks](../fewlanes/sources.md#when-to-use-the-three-template-price) permits the same moment prices. For the high cells take consecutive layers of three, joining the first layer to the ten late rows. This only uses the local marginals of each group. All the extra exclusions fit the $2^{-39}$ early reserve as checked in [the arithmetic](periodic/constant_checks.py).
