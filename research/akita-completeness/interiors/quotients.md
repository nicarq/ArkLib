# What a positive-rank miss requires

Use the [earlier target exposures](../reverse/README.md#tests-before-observing-the-target) in blocks 23–28. Keep only products with nonconstant retained words on the remaining affine law. All tests below use the honest experiment before first-success selection. They do not assume that the observed multipliers are fresh.

## Choose the contraction first

Fix any subset of whole products, retaining a positive whole rank $t$. Delete constants. Write $k$ for the remaining interiors, $e$ for the endpoints, $h=2k+e$, and $\rho$ for the sum of the two component ranks. Among such choices minimize $h-2t$, breaking ties by fewest rows and then lexicographically. The direction spaces suffice to make this choice. The values fixed later may affect all offsets.

A negative minimum uses the [earlier affine test](../affine/bases.md). Zero uses [the equality proof](theorem.md). Otherwise each nonempty subset $J$ with $\rho(J)<t$ satisfies
$$
 2\rho(J)>h(J). \tag{1}
$$
Indeed fixing $J$ changes the difference by at most $2\rho(J)-h(J)$ and reduces the number of rows. Hence every interior is active on both signs if $t\ge2$. No two interiors are parallel on both signs if $t\ge3$. We have already used [the endpoint test](../residualrank/split.md#every-nonzero-endpoint-increment), so the interiors span the total rank on each sign. This persists on every contraction.

## All ranks at least three

Here $k\ge3$ since $2k+e>2t$. Choose an interior $T$ without a common parallel, meaning a row parallel and nonzero on both signs. Each endpoint excludes at most one interior. A whole interior is uniform on $2n$ words for $n=1024$. By the [mixed-direction estimate](../faces/README.md), six groups suffice if each leaves $T$ free on either sign. With at most seven rows use singleton groups.

For $t\ge5$ take three copies of each sign's quotient by $T$. Replace any originally zero row on a sign by a new independent coordinate there. If a subset of $l>0$ other rows has quotient ranks $a,b$, then $a+b\ge1$ by the choice of $T$. If adding $T$ gives full rank, then $3(a+b)\ge3(t-2)\ge9\ge l$. Otherwise the set with $T$ uses at least $2l$ slots. By (1) its original rank is at least $l+1$, so $a+b\ge l-1$. Again $3(a+b)\ge l$. By [independent choice](../affine/bases.md#why-these-inequalities-give-the-bases) assign the rows to the six copies with independence within each copy. This gives the required groups.

For $t=4$ with sign ranks three and one, any three interiors are independent on the larger sign. Otherwise their rank is at most three in six slots, contradicting (1). Pair the at most six other interiors on that sign, and give each endpoint its own group on a sign leaving $T$ free. The remaining ranks four and three with eight or nine rows use the [two-target estimates](ranks.md), with the last rank-three case requiring the [eighth moment](../eighth/README.md).

## Nonmonomial triples on one sign

For dyadic $1\le m\le1024$ put
$$
 G_m=\{X^j c:c\in F[X^m]^\times,\ j\in\mathbb Z\}
$$
inside either component field. The indicated subalgebra is a field, being a finite integral domain. These groups are nested. $G_{1024}$ consists of monomials. Three moving products on one free sign, with some nonmonomial ratio, have a largest $m<1024$ for which every ratio lies in $G_m$. Partition the three by ratios in $G_{2m}$. There is a singleton class. Relative to either other row its ratio has exact level $m$, i.e. belongs to $G_m\setminus G_{2m}$. Thus both [splits](../residualrank/split.md#every-nonzero-endpoint-increment) use the same 512 output coordinates.

Each input uses two groups. When it is an interior, put corresponding positions of both halves together. Two inputs in one class use just two groups in total. Indeed after a monomial permutation one is a nonzero multiplication over $F[X^{2m}]$ of the other on this sign. Their first and second coordinates over that field depend only on the respective input coordinate. Holding the other sign fixed makes their remaining parts constant.

With a single varying sign and three products, at least one an endpoint, choose a singleton endpoint if possible. Four input groups and the target complement give the [ordinary five-group estimate](../faces/README.md#coordinate-choices). If no endpoint is a singleton the two other products are in the same class. Target the singleton interior, using the two merged input groups and its remaining positions as the third group. Use the [paired estimate](../paired/README.md) with an empty fourth group. Two products with a nonmonomial ratio use just one input split and the target complement, taking paired words if targeting an interior.

For monomial ratios on one sign use [up to four moving halves](../monomial/README.md) or [two interiors and one endpoint](../five/five.md). Consequently at rank one all cases with at most five halves have a comparison.

## Difference one

Here $e=1$ and $t=k$. Only $k=2$ needs more work. The two interiors and the endpoint can all be handled on one free sign if a component has a nonmonomial ratio, by holding the opposite sign fixed and using the triple or two-product argument. When every ratio on each component is monomial, the [list bound](../monomial/README.md#a-list-of-affine-directions) applies with $h=5,t=2$.

The following one-sibling selection also works when another retained endpoint $F$ must be held for a separate group. Choose an interior as target with 512 prescribed output indices of a split. The groups using just one sign can move either sibling at each index. On the kernel of $F$ at least one sign projection is still full since the endpoint is a sum of two multiplications, each zero or invertible. On any $j$ of the 512 indices the $j$ sibling pairs therefore span at least $j$ forms, since they determine the corresponding words on that free sign. By independent choice one can take one sibling per index independent on this kernel. Give $F$ its own group and all unused words of the target another. Holding the latter group uses the full two-sign law. The [four-group price](../faces/price.md) includes all $2^{512}$ choices when the other inputs use two merged groups.

## Difference two

For $e=0$ we have $t=k-1$, and for $e=2$ we have $t=k$. Rank one and ranks at least three were covered above. At rank two with three interiors and no endpoints, use the list estimate with $h=6$ if all ratios are monomial on both signs. Otherwise apply the singleton split on a sign with a nonmonomial ratio. Use 512 positions of the singleton interior's low half as target. Its remaining words form one group, since the whole interior is free. The other rows occupy at most four groups on the chosen sign. At rank two with two interiors and two endpoints use [the joint endpoint rank](two.md).

## Three interiors and one endpoint at rank two

This case has difference three. The following proof works whether the endpoint is active on one sign or both.

If all interior ratios on both signs are monomials, use the list estimate with $h=7$ when the endpoint also has monomial or zero slopes relative to one interior. Otherwise choose a sign on which the endpoint has a nonmonomial ratio. All three interiors merge into two groups in their monomial order. Target the 512 endpoint words of that split and give the rest one group.

Otherwise let $m$ be the greatest dyadic level common to all interior ratios on **both** signs. Partition the three interiors by the condition that their ratio is in $G_{2m}$ on both signs. Choose a singleton $T$. For each other interior the ratio to $T$ has exact level $m$ on at least one sign. Use the [interior split](two.md#at-least-600-joint-kernel-pivots) for each independently. This gives four groups, with each shift projecting uniformly to each of the same two blocks of $T$. The last group is the retained endpoint. Its kernel on $T$ has dimension $n$. The two-block estimate uses $n$ independent positions in at most three cyclic intervals. This is the $7L$ family already priced at order six in [the two-target table](ranks.md#costs-and-scope).

## Outstanding positive-rank cases

With the [eighth moment](../eighth/README.md), a remaining positive-rank miss has a minimizing contraction of rank one with at least six halves or of rank two with at least three interiors and at least eight halves. In particular the difference is at least four. These are necessary conditions. A comparison on such a contraction also covers a higher starting rank that reduces to it. No estimate of the mass of the remaining directions follows just from this classification.

[The finite checks](quotient_checks.py) exercise the rank inequalities, one-sibling selection on all 624 nonzero pairs of endpoint multipliers in degree two over the field of order five, and preservation of groups by all subfield multipliers at degree four. [The separate tests](two.py) exercise the joint rank and common split. These arguments use the earlier comparisons with their own hypotheses, including exposure of every active multiplier for the monomial and list estimates.
