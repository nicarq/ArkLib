# A necessary condition on the remaining ranks

Consider a positive whole rank $t'$ in a [T1 window](README.md#rank-after-fixing-a-target) after fixing $z,U_K$. The following condition concerns the nine **whole** product maps. It involves only two rank tables on 512 subsets. It rules out some cases even when all sixteen retained halves vary.

Give each varying interior product two slots and each varying endpoint one slot. Omit products constant in both components. A slot here just counts one retained half. On each of the two large components, restrict the nine coordinate forms to the remaining direction of the products.

**A missed comparison requires four bases.** On each component one must be able to choose two bases from the coordinate forms. Each use consumes a slot of that product, shared across all four bases. A component of rank zero takes two empty bases. At $t'=8$ the four bases use all sixteen slots. For instance, two interior products of joint whole rank one already force a comparison at rank eight.

## Conditioning on any complement

Let $E$ be the remaining product indices, $h(I)$ the number of slots of $I\subseteq E$, and $\rho(I)$ the sum of the ranks on the two components for $I$. Write $h=h(E)$, so $\rho(E)=t'$. For a miss we must have, for every $I$,
$$
 2(t'-\rho(I))\le h-h(I). \tag{2}
$$
Indeed expose the whole products in $I$. The remaining whole dimension is $t'-\rho(I)$. Before this additional exposure at least one component had zero increment on the kernel of the interior projection, since the two-endpoint case has already been covered. This persists after any exposure of whole products. Once the remaining interiors are fixed, the endpoint direction is a restriction of the original endpoint direction. Thus the retained scalar dimension is at least $1024(t'-\rho(I))$. The varying word count is at most $1024(h-h(I))$. A strict violation of (2) supplies at least 1,024 surplus pivots by [`slot_criterion`](Affine.lean). Choose a violating set by index using only the directions. The [good product bound](argument.md#one-exceptional-event-for-all-these-spaces) is simultaneous for all of them, with no new fee.

## Why these inequalities give the bases

Each pair of bases on a component uses at most twice the component rank on $I$. All four bases together use $2t'$ slots. This proves necessity of (2) for the packing.

For sufficiency identify the two large fields with a common field of cardinality $q^{1024}$. Take two separate copies of each component's dual coordinate span and $h-2t'$ additional dimensions. The empty-set inequality makes that number nonnegative. In each slot allow the four copies of its coordinate form in their respective summands, together with each individual vector of a fixed basis for the additional dimensions. Any nonempty set of slots with underlying indices $I$ has options spanning
$$
 2\rho(I)+h-2t'\ \ge\ h(I)
$$
dimensions. This is at least its cardinality.

For completeness, independent choices exist whenever every subset of the slots has options spanning at least its size. Induct on the number of slots. For zero or one slot the claim is immediate. If a proper nonempty subset attains equality, solve it first. Its choices span its entire option space. Quotient by that space and use induction on the rest, since applying the inequality to the union with the tight subset gives the required dimensions in the quotient. Otherwise choose any nonzero option in the first slot. Quotient by its span. Every remaining nonempty subset had one dimension of slack, so induction applies again. Lift the chosen vectors in either case. The $h$ independent choices form a basis of the direct sum. Each of its four original summands therefore gets a basis. This proves the equivalence.

## What this test leaves

Consider an abstract direction given by evaluating a polynomial of degree below four at nine distinct points of the prime field, using one independent polynomial on each large component. This gives $t'=8$. Fix any $k$ whole products. The conditional rank per component is $(4-k)_+$ by interpolation, and the remaining interiors supply that entire rank. For $k<4$ the remaining capacity is at least $16-2k$, enough for $4(4-k)$ basis uses. The [earlier affine chart cost](../reverse/moment.md#smaller-parts-of-the-window) in field elements for both components is $2(9-k-(4-k))(5-k)$. Neither chart inequality passes. For $k\ge4$ there is no variation left.

Even the scalar pivot test with arbitrary additional fixed words can fail here. Since the evaluation points lie in the prime field, in ordinary polynomial coefficients the direction splits into independent scalar evaluations. Each coefficient occurs at seven interior points and exactly one endpoint. Within each group of eight, any four evaluations are independent. After fixing $j<4$ coordinates the remaining dimension is $4-j$ and any $4-j$ remaining words are independent. The nonpivot words still span all $4-j$ dimensions. For $j\ge4$ the group is fixed. Thus the graph estimate need not gain a single pivot. This example tests the rank argument alone. No claim of an honest input, a missed earlier setup test or a large price follows.

[The controls](controls.py) scan all 512 subsets for this example. They also compare the inequalities with direct enumeration of pairs of disjoint bases for each of 65,536 pairs of binary four-row, two-column matrices. Exactly 8,677 pairs admit a packing with capacities $(1,2,2,1)$.
