# Two targets at ranks three and four

Use the minimizing contraction in interiors/quotients.md. Write $n=1024$, $m=2n$. The strict inequality $h(I)<2\rho(I)$ holds for each nonempty set with rank below the remaining rank. Every interior is active on both signs and no two interiors are parallel on both signs. A whole interior has $m$ scalar words. Each endpoint contributes $n$ retained words. All statements use the uniform affine law before selection, with choices fixed from the linear directions.

The tests below concern one physical row and one fixed nonzero character. They use the directional differences and the scalar constants $B_d$ of faces/README.md. Only the last rank-three case requires $B_8$, with a sufficient value specified below.

## Three cyclic intervals of pivots

Use any direction space $V$ over the two sign fields, including after fixing whole products. Denote multiplication by $X$ by $S$. On a whole interior this is a cyclic shift of its $m$ words with a minus sign on wrap, since the modulus is $X^m+1$. On each sign the shifts $S_+,S_-$ differ only at the wrap. A retained endpoint $E_i$ is a coefficientwise sum of field-linear forms on the two signs, with the constant factors for the retained half absorbed in those forms. Thus
$$
 E_i(Sv)-S_+ E_i(v)
$$
is supported on coordinate zero. Let $K$ be the kernel of the retained endpoints, at most two. It follows that $\dim(K+SK)\le\dim K+2$. Indeed the image of $SK$ under the endpoints has dimension at most two. If $W$ is the projection of $K$ onto a whole interior, then
$$
 \dim(W+SW)\le\dim W+2
$$
since the projection commutes with $S$.

Let $P$ be the leading positions of nonzero vectors in $W$, with scalar words ordered $0,\ldots,m-1$. By row reduction $|P|=\dim W$ and the projection onto $P$ is bijective. Require the final coordinate to vanish. This gives a subspace with leading set $P_0\subseteq P$ missing at most one position of $P$. Both $P$ and $P_0+1$ are leading positions of $W+SW$. Thus at most three positions of $P+1$ lie outside $P$, using cyclic addition. Hence $P$ has at most three cyclic intervals. To keep fewer pivots, truncate in cyclic order starting at an interval boundary. For the full set start at zero. For each fixed size strictly between zero and $m$, the number of choices is at most
$$
 L=2\sum_{i=1}^3\binom{2048}{2i}<2^{58}.
$$
Indeed specify the boundaries and the membership of position zero.

## The last average for two targets

Remove $d$ groups through the shift and Cauchy–Schwarz step in faces/README.md. With $s$ the independent shifts and $f_s,g_s$ the two remaining differentiated target functions, Jensen gives
$$
 |b|^{2^d}\le
 \mathbb E_s\left|\mathbb E_{x,y} f_s(x)g_s(y)H_s(x,y)\right|.
$$
The pair $(x,y)$ is uniform on its affine image. The optional $H_s$ has modulus one. Any extra linear phase has disappeared for $d\ge2$.

Suppose the pair law splits into uniform cosets of $U\times V$ on each of which $H_s$ is constant. Conditional on one coset the two points are independent. Apply the triangle inequality, then Cauchy–Schwarz over both the coset and the shifts. Thus
$$
 |b|^{2^{d+1}}
 \le C_f(U) C_g(V),\qquad
 C_f(U)=\mathbb E_{s,x}\big|\mathbb E_{u\in U} f_s(x+u)\big|^2,
$$
with the analogous definition for $g$. Each target has a full uniform basepoint in its own space. Expanding the square gives the directional cube with the $d$ earlier shifts on that target and a last independent shift uniform in $U$. The two targets may have correlated shifts. Only the marginal cube on each target enters the product.

When the $d$ earlier shifts are uniform on the whole target, a product of scalar phases $f=\prod_\ell f_\ell$ gives
$$
 C_f(U)=\mathbb E_{u\in U}\prod_\ell M_d(\Delta_{u_\ell} f_\ell)
 \le \prod_{\ell\in P} M_{d+1}(f_\ell)
$$
for any independent coordinate set $P$ on $U$. Each discarded moment lies in $[0,1]$ and the chosen coordinates are independent uniform.

A second version uses $x=(x_1,x_2)$ with independent full basepoints, and $f=f_1 f_2$ on the separate blocks. Suppose each of the $d$ earlier shifts projects onto a uniform shift of each block. Hold $u$ fixed, split the basepoint averages into their two factors, and apply Cauchy–Schwarz over the $d$ earlier shifts. The expected squared absolute basepoint average for block $i$ becomes $M_{d+1}(\Delta_{u_i} f_i)$, by taking the two independent basepoints as one basepoint and one extra uniform step. Apply Jensen over $u$. Thus
$$
 C_f(U)^2\le
 \mathbb E_{u\in U}\prod_{i=1}^2 M_{d+1}(\Delta_{u_i} f_i)
 \le\prod_{\ell\in P} M_{d+2}(f_\ell)
$$
for any independent set of scalar coordinates on $U$. The last inequality uses factorization within each block. Both siblings at one index are allowed in $P$. If all $d+1$ shifts have uniform marginals on both blocks, split the basepoint averages directly over all the shifts to get
$$
 C_f(U)^2\le M_{d+2}(f_1)M_{d+2}(f_2).
$$

## Two signs of rank two

Consider $k+e=8$ or $9$, with $k$ interiors and $e$ endpoints. Join two interiors by an edge when they are parallel on a sign. Each sign class contains at most two interiors. Three would use six slots at rank at most three, contrary to strictness. Thus the graph has degree at most two. Incident edges use opposite signs, so there is no triangle.

With $k+e-7$ disjoint edges, merge each such pair in a group on its shared sign. At least three interiors remain outside those pairs. Choose one with no common parallel among the endpoints. Each merged group leaves it free on the shared sign. Give the other rows individual groups and apply the existing mixed test on the resulting six groups.

For eight rows without an edge choose an interior $T$ so that for each endpoint at least one active sign is nonparallel to $T$. Each endpoint excludes at most one interior. With seven interiors the other six interiors and the endpoint individually leave $T$ free on both signs. Apply the ordinary seventh-order estimate on $m$ words. With six interiors put the two endpoints in one group. They have rank at least $n$ when $T$ is fixed, since one such retained endpoint is onto there. Fixing both endpoints therefore leaves at least $n$ free coordinates on $T$. Use $n$ pivots and assign the discarded words to one of the five other interior groups.

For nine rows without two disjoint edges, at most three interiors have any neighbor. If two edges meet, a third edge would create a disjoint pair, a triangle or degree three. Choose two isolated interiors $T,J$. They are independent uniform whole products and determine all rows. Each other interior can be held fixed by a shift with full $T$ and full $J$ marginals. Use these five independent shifts.

Write the retained endpoint pair as $AT+BJ$ up to a constant. Let $d_T=\dim\ker A$ and $d_J=\dim\ker B$. If both are at least 420, use the two-target inequality with $U=\ker A$ and $V=\ker B$. The endpoints are constant on each product coset. Take 420 pivots per kernel, which is allowed by the shift proof after fixing $J$ or $T$ respectively. This gives a product of 840 ordinary sixth moments bounding $|b|^{64}$.

If $d_T<420$, target $J$ alone. On fixing both endpoints, its remaining projection is $\{J:BJ\in\operatorname{im} A\}$, of codimension at most $d_T$. Use 1,629 pivots. Give the two endpoints one group and the six other interiors one group each. Add the unused target words to any one interior group. That group leaves the target words free since the two whole interiors are independent. Apply the ordinary seven-group bound. Exchange the targets when $d_J<420$.

## One rank-two sign and one rank-one sign

Call the rank-two sign the first. Interiors have distinct projective classes there. If at most eight nonzero projective classes occur among all rows on that sign, choose two interiors $T,J$ in classes containing no endpoints. At the sizes under consideration there are at least six interiors. Put each remaining class into its own group and add zero forms to any group. Use shifts of the first sign alone. Pad to six groups if needed. Each step projects onto an independent uniform first-sign step in each marginal. The two targets share their second-sign coordinate up to an invertible multiplication and offset. Condition on this shared coordinate. The two first-sign coordinates are now independent uniform. Use the two-target inequality with a last shift on the first sign in each factor. Each marginal cube has seven shifts on one fixed sign and a full basepoint on both signs. It depends only on the target octets and the sign. The argument in faces/README.md gives a product of two $B_7^n$ bounds after setup averaging.

The only other case has seven interiors and two endpoints with nine distinct nonzero first-sign directions. Choose an interior $T$ and take the two retained endpoints together as the second target $H$. Each target is uniform on its own $2n$ coordinates. For $H$ this follows from the independent first-sign endpoint directions. Use the six remaining interiors as groups, again with first-sign shifts only. Each such shift has a full marginal on each half of $T$ and on each endpoint of $H$.

Write $U$ for the direction on $T$ with $H$ fixed, and $V$ for the direction on $H$ with $T$ fixed. The joint affine image is a disjoint union of cosets of $U\times V$. Here $U$ has dimension $n$. Indeed with $H$ fixed, the first-sign variables are determined by the free second sign, which projects bijectively onto the second sign of $T$. Fixing $T$ instead leaves a first-sign line. Both endpoints are nonzero on it, so $V$ projects onto either endpoint separately.

Apply the two-target inequality, then the two-block inequality to both factors. For $T$ use $n$ independent coordinates of $U$ in at most three cyclic intervals. For $H$ all seven shifts have uniform marginals on each block. Use all $2n$ endpoint coordinates. The resulting pointwise bound on $|b|^{256}$ is a product of $3n$ ordinary eighth moments. No section or multiplier choice remains apart from the target positions.

## Costs and scope

For a fixed target family apply the pointwise estimate on its chosen event, drop the indicator only after removing all offsets and direction parameters, sum the nonnegative moments and take the indicated root. The setup orthogonality argument of faces/README.md extends to order eight since $2(15\cdot128)^2<q$. It applies to both targets together, even when octets in the selection are matched. For the two fixed-sign seventh moments, average first over all their octets, then drop one sibling equality at each index in each target. The bound is the same as for independent octets.

| Order | Word factors | Choices at most | Mean below |
|---:|---:|---:|---:|
| 6 | 840 | $42L^2$ | $2^{-104}$ |
| 6 | 1,024 | $7L$ | $2^{-128}$ |
| 7 | 1,629 | $7L$ | $2^{-104}$ |
| 7 | 2,048 | $7+84$ | $2^{-132}$ |
| 8 | 3,072 | $7L$ | $0.72\cdot 2^{-99}$ by [the eighth moment](../eighth/README.md) |

For the two-target fixed-sign test the 2,048 factors count one per index on each target. The 84 choices overcount both sign orders and all ordered interior pairs. The ordinary whole-interior test adds seven choices. The final line uses $B_8\le0.003147954053$ before taking the 256th root in [the joint price](price.md). The other rows use the exact rational bounds of faces/bounds.py. The older mixed six-group estimate retains its own fee.

Run python3 -B rank_tests.py ../faces/faces.log with the path to the existing face counts. The script checks the price arithmetic, all pairs of allowed interior matchings, the shift and pivot claims on degree-two and degree-four examples over the field with five elements, and the coset and two-block inequalities on small scalar grids. The eighth-order lines test the threshold arithmetic only.
