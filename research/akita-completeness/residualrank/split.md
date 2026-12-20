# Which positive ranks are covered?

Use the [cube test](cubes.md) on the [affine laws](../affine/README.md#rank-after-fixing-a-target) after fixing the active target entries. In particular $t'$ sums the ranks on the two large components. All choices depend on linear maps or previously fixed observations.

## Every nonzero endpoint increment

Fix the seven interiors. If either component still has a nonzero endpoint direction, use a line in that direction. Hold the other directions fixed by taking parallel affine cosets. A line moving just one endpoint has the old [single-product comparison](../reverse/moment.md#smaller-parts-of-the-window). Otherwise write the retained halves along the line as
$$
 x,\quad \lambda x+b,\qquad
 x\in F[X]/(X^n-\sigma),\quad n=1024,\quad \sigma^2=-1.
$$
Here $F=\mathbb F_q$, $q=2^{32}-99$, and $\lambda\ne0$. The projections onto retained halves on one varying component only introduce nonzero scalar factors. The offset $b$ can depend on all held values.

**Monomial.** If $\lambda=cX^k$, there are at most $nq$ choices and $q^n$ offsets. The [earlier collision moment](../reverse/moment.md#a-finite-moment-estimate) with $k_{\rm moment}=16$ and actual dimension $n$ gives a $2^{-256}$ bias bound except on a raw event of mass at most
$$
 60\cdot2\cdot n q^{n+1} 2^{450+8192-48n}<2^{-7500}.
$$
The union includes both moduli and every offset at every position. The active endpoint positions specify the setup entries needed to test this event.

**At least two terms.** Let $m$ be the largest power of two such that all exponents occurring in $\lambda$ agree modulo $m$. Thus $1\le m\le512$. Remove the common power $X^s$, $0\le s<m$, by replacing $x$ with $X^s x$. This permutes and scales the scalar coordinates of the first endpoint. Its phase is still a product over those coordinates. No output coordinate is moved.

Put $Z=X^m$ and $K=F[Z^2]$ inside the component field. The normalized multiplier has the form $a+Zb'$ with $a,b'\in K$ both nonzero by maximality of $m$. For each residue $0\le j<m$ the input has the form $X^j(v_j+Zw_j)$ with $v_j,w_j\in K$. The two output coordinates over $K$, up to the offset, are
$$
 a v_j+Z^2 b'w_j,\qquad b'v_j+a w_j .
$$
These formulas use the basis of monomials of degree below $n$. The subalgebra $K$ is a finite integral domain and hence a field. The two-by-two matrix is invertible since multiplication by the nonzero normalized multiplier is invertible on each invariant summand.

Choose the first output coordinates as target, i.e. the 512 scalar positions with index modulo $2m$ less than $m$. Use three groups for everything else.

1. Fix the first endpoint's $v$ coordinates. Vary $w$ to set the target.
2. Fix the first endpoint's $w$ coordinates. Vary $v$ to set the target.
3. Fix the second output coordinates. Use the inverse matrix to set the target.

[The two section identities](Split.lean) check the scalar equations. [The three-group bound](cubes.md) costs at most $2^{-194}$ in mean absolute bias for each of ten choices of $m$. The bounds hold uniformly over the held values, so they also hold after averaging them. **A miss now requires that the interiors already span all nine rows on each sign.** This includes rank one when that rank would disappear on fixing the interiors. In higher ranks we can also use the three-group test on any half-endpoint projection of the indicated shape whenever the three required surjections can be checked directly.

## Groups at ranks one through eight

An endpoint can be used if the eight other rows can be partitioned into at most five groups, each leaving it independent on at least one sign. A whole interior can be used with at most six groups, each leaving it independent on both signs. These are tests on the actual projected forms.

For example, suppose that on one sign an endpoint is nonzero and every set of at most $s$ rows is independent there, where that sign has rank $s\ge3$. Split the other eight into groups of at most $s-1$. At most four groups suffice. The [rank-eight example](../affine/bases.md#what-this-test-leaves) has $s=4$ on each sign, so three groups suffice even though all 512 earlier cuts were inconclusive. At ranks three through eight this applies with ranks $(3,t'-3)$ and generic first-component evaluations. At rank two, a nonzero endpoint on one rank-two component with at most five other live rows, none parallel to it there, can use singleton groups.

## A rank-eight consequence

Suppose a rank-eight position survived the [slot inequalities](../affine/bases.md#conditioning-on-any-complement). All sixteen halves vary. If either endpoint $e$ is nonzero on both signs, the five-group test for $e$ succeeds **unless another row is parallel to it on both signs**. Here parallel excludes the zero form. Such a row by itself prevents any group containing it from leaving $e$ independent on either sign.

For a subset $I$ of the other rows, let $a(I)$ and $b(I)$ be its two ranks after quotienting by $e$ on the corresponding sign. For an originally zero row on a sign, use its own new independent coordinate on that sign instead. A set independent in either of these augmented systems leaves $e$ free on that sign. Write $k=|I|$. By the slot condition,
$$
 a(I)+b(I)\ge\rho(I\cup\{e\})-2\ge k-2 .
$$
Indeed the set including $e$ uses at least $2k$ slots. In the absence of a common parallel row, every nonempty $I$ has $a(I)+b(I)\ge1$.

To partition using three groups of the first sign and two of the second, it suffices that $3a(I)+2b(I)\ge k$ for every $I$. Take three copies of the first space and two of the second in a direct sum. Each index may choose its form in any one copy. Apply the [independent choice proof](../affine/bases.md#why-these-inequalities-give-the-bases) to these options. Each copy gives one group.

Failure of the inequality requires $(k,a,b)=(3,0,1)$ by [`packing_split`](Split.lean). If the reversed choice fails too, it gives a triple with $(3,1,0)$. They must be disjoint, since a shared row would be a common parallel. Their union has rank sum at most two by subadditivity, contradicting the lower bound four. Consequently one of the two choices works. This argument does not assert that a rank-eight miss must be realizable.
