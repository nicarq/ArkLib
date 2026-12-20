# A miss needs at least two interior dependencies on each sign

Continue `full_sign.md` with eight or nine live products. Let n count live rows, e live endpoints and h live interiors. At zero remaining rank both interior ranks modulo L before revealing the target must satisfy
$$
                         f,g\le h-2
$$
outside the paid comparisons and count exceptions. Run `python3 two_short.py` beside `check.py`. The argument uses `two_lifts.md`, `disjoint_lifts.md`, `monomial_graph.md`, `one_sign.md` and the one-pivot and pair estimates of `interior_projection.md`.

## The boundary case of the sibling argument

The sibling test of `full_sign.md` applies to a set of interiors independent on one sign even if it is a proper subset. Its additional need for a single-slot row is that the offset in a chosen 256-word slot is locally uniform. This follows from the boundary proof of `shifts/argument.md` with the following dimensions.

Let s be the multiplier in the sole active slot. Hold only the 256 field words supplying its eight consecutive digit planes. To project the opposite **component** of this T1 product onto any 256 consecutive coordinates, a failure of surjectivity would give $s_\sigma g\in W$ on that component for some nonzero g in a span of 256 consecutive reversed monomials. Here W is fixed of dimension at most 256. It is the restriction of the observation row space to the one tape entry, followed by component projection, using the same dual convention. The relevant slot of the sibling offset is a fixed nonzero scalar multiple of this projection.

Enlarge W to dimension 256. Over the algebraic closure, the projected component has 1,024 distinct roots. For g vanishing at j of them, $j\le255$ and its projective parameter space has dimension at most $255-j$ by Vandermonde interpolation. The preimage of W in the original 2,048 scalar coordinates of s has dimension at most $1024+256+j$. Thus the rank-drop variety has dimension at most 1,535. The 768 by 256 projected matrix is linear in s, so the same linear-section degree argument of `shifts/argument.md` gives degree sum at most $\binom{768}{255}$. The grid-section bound there gives hit probability at most
$$
          \binom{768}{255}8^{1535+768}/q^{256}<2^{-570},
$$
where 768 scalar digits complete the three omitted planes. This uses the scalar marginal before imposing any later rank test. The ordinary rows already have the stronger local law there.

Consequently if a row is free on one sign given all other products in a chosen subset, a missing equation on that subset involving the row is covered. For a row varying on both signs use the sibling and the other products as two groups. For a row varying only on this sign use the sibling monomial comparison with the local offset test. In particular any subset of interiors independent on one sign has full projection in $W_s=P_s\cap Z_K$ on both signs.

## The unique interior dependence

By `full_sign.md` the case to exclude has rank $a=h-1$ on a chosen sign, with opposite rank at most a. Let D be the support of the unique dependence on the chosen sign. Remove any one row of D and call the remaining independent set I. Its $8a$ coordinates have full projection on both signs.

A missing equation on all interiors, necessary by `interior_projection.md`, can involve only D. Indeed an interior outside D is free on the chosen sign given the others. Any proper subset of D is independent on this sign, so a missing equation must involve every row of D.

* When D consists of one row, that row must be fixed on both signs. Otherwise apply the sibling test on its varying sign.
* With at least three rows in D, any row also varying on the opposite sign would have a three-group half test. Use its sibling and split the other rows of D into two nonempty sets. Each set leaves the chosen sign free. Thus every row of D is fixed on the opposite sign.
* With two rows, either both are fixed on the opposite sign or both vary there and are parallel on both signs. Otherwise take a row free on the opposite sign given its partner and use its sibling and that partner as groups. In the parallel case both rows are uniform whole products at z, and one is an affine function of the other with a unit multiplier. The nonmonomial comparison of `interior_projection.md` and the monomial comparison of `monomial_graph.md` leave only a monomial with whole row difference in the local space $L_{ij}$ on both signs.

Set $p=\max(x,y)$, $k=4(2h+e)$, and o equal to the smaller of the actual ranks of L off K. All rows have the unconditional cap $H=k+o$. In the first type of case every row in D has cap p on one sign. We allow $p+1$. In the monomial type allow one row in D cap H. For the other row j use the conditional cap
$$
       t+1+\lfloor(t+21)/10\rfloor,\qquad t=\lfloor(H+20)/11\rfloor
$$
after the other interiors are held. This is the local T0 estimate of `monomial_graph.md` using at most twenty missing slots in either interior.

## How many other interiors need cap H?

Call the interiors outside D the remaining rows. Each is free on the chosen sign even given all other interiors. Let U be the maximum endpoint increment on either sign after the interiors. No endpoint can be free on a sign given all other products, since it would have three lifts with empty companion sets. Thus $U=0$ or 1, with 1 possible only for two live endpoints. We give an integer c between U and e such that the projection onto the coordinates of I and the endpoints together has dimension at least $8a+4c$ on both big signs. The table bounds the number of remaining rows that lack the unconditional cap $p+1$.

| Choice | Bound |
|---|---:|
| $c=0$ | e |
| $e=1,c=1$ | 2 |
| $e=2,U=1,c=1$ | 3 |
| Other cases | 4 |

On the chosen sign set all interior changes other than those on the remaining rows to zero. If both endpoints have zero increment on this sign, their changes are specified by columns $v_i\in F_{\rm big}^e$, one for each remaining row i. These are the coefficients on i in the endpoint expansions in I. They do not depend on which row of D was removed.

A zero column gives a lift moving i alone. A projective class of at least four nonzero columns gives three lifts moving i with three different single companions, canceling all endpoint changes. Either situation gives cap $p+1$ by `two_lifts.md`. Indeed, if i is inactive on the opposite sign, it already lies in that sign's L. Otherwise the two-lift inclusion on the chosen sign gives $Z_{K_i}\subseteq L_s+B_{i,s}$ by intersecting over the companion choices. The comparison there applies if $Z_{K_i}\subseteq L_s$.

With one endpoint, three nonzero columns would give that endpoint three disjoint lifts moving one interior apiece. With two endpoints there are at most six remaining rows. If at least five columns are nonzero and a projective class has size four or more, at most two nonzero columns are outside that class. If every class has size at most three, six nonzero columns pair into three pairs from different classes. Sort by class and pair positions three apart. Each pair can move a chosen endpoint while fixing the other. With five nonzero columns remove a member of a largest class and choose an endpoint on which that column is nonzero. The four others pair across classes. The removed column alone gives the third lift, allowed to move the other endpoint. Both configurations have a comparison by `disjoint_lifts.md`. Thus four remaining rows always suffice for the higher cap in the zero-increment case on the chosen sign.

If $U=0$ and more than e columns are nonzero, at least one endpoint expansion uses two different remaining rows. Its target half can vary when either of two groups of I is held, by separating those two rows. The one-pivot test gives $c=1$. Otherwise take $c=0$. This proves the first two entries of the table.

If the chosen sign itself gains one direction after the interiors, both endpoints must use it. Express the second endpoint in terms of the first and the interior basis. At most one remaining row can occur. Otherwise moving just the first endpoint with the second, or compensating with either of two different interior rows while fixing the second, gives three disjoint lifts of the first. Every other remaining row can vary alone and gets cap $p+1$. Take $c=1$, justified by the endpoint projection after the interiors are held.

Finally suppose the chosen sign gains zero and the opposite sign gains one. If the two chosen-sign endpoint rows have rank at most one modulo L, all nonzero columns belong to a single projective class. At most three lack the smaller cap. Take $c=1$. If instead they have rank two, take $c=2$ as follows. Hold all interior products. The two retained endpoint halves are now affine copies on one free component with a nonzero multiplier. For a nonmonomial multiplier in that component field apply the three-group split of `interior_projection.md` on the chosen 256-word slot. In the field version both parity coefficients in their subfield are nonzero and invertible. The same 128-word count suffices. For a monomial multiplier the offset is uniform at z **before** observing the interior values. Indeed the two chosen-sign endpoint outputs were independent, each contributing bijectively to the retained half on varying only that sign. The monomial graph calculation applies using this offset marginal. An equation involving either endpoint is now covered, and the projection on I alone was already full. This proves $c=2$ and completes the table.

## Count the labels

The rank bound on I and the endpoints gives
$$
       7a+4c-U+o\le p,\qquad
       11p\le nH+m,\qquad m=(0,10,17)_e .
$$
Indeed each total increment is at most $a+U$ and restricting off K has rank at least o. The second bound comes from the independent T0 basis on the sign of rank p. In particular $o\le(nk+m-77a)/(11-n)$. Each endpoint has conditional cap $\min(H,p+a+5U)$ after all interiors are given, by the endpoint space in `seven.md`.

The replay uses the actual layouts. In the first type of case all interiors have cap $p+1$ except at most the number in the table, and all interiors are encoded before endpoints. In the monomial type allow one further interior cap H and one special row at the local cap, reading that row after the other interiors and before the endpoints. At any such priority order extend the T0 basis first through labels touching each successive group. On each row impose the stated slot cap on fragments of labels first touched in its group. On **all** fragments of the full chosen basis impose the outside cap o.

In `capacity` the state remembers whether the crossing label on the left was selected, how many cap-H choices were used, and whether a special row has been used. Try both choices for the crossing label on the right. A selected crossing label adds one to the count on its left row and charges its actual fragments on both rows. The conditional cap of a special row omits a fragment shared with an earlier interior. An endpoint likewise omits its fragment shared with an interior. The outside cap never omits such fragments. Try the possible outer cut separately. Among complete labels take those with least outside cost first. This maximizes their count within the two caps. Allowing these choices, even when the selected label set is not independent, can only overestimate p.

The check tries 480, 4,536 and 1,584 physical layout and outside-rank combinations for the three mask families. Both types fail in every case. Projection tests use the fixed input's actual labels and deterministic bases given the chosen groups. There is no union over the hypothetical choices in the dynamic program. The same $2^{45}$ allowance in `interior_projection.md` suffices for this further family, each at $2^{-137}$, with the boundary projections smaller. The comparison terms have the costs in `two_lifts.md`, `disjoint_lifts.md`, `monomial_graph.md` and `interior_projection.md`. Repeated use of a pointwise fixed-character bound with a deterministic choice of directions needs only one such price.
