# Six projected interiors when an earlier rank is five

Use `../six.md`, including exclusion of the local two-sign pairs. The claim here uses **post ranks one and one**, with at least three moving interiors on each. Both earlier interior ranks are below six. Choose a sign with earlier interior rank five, and call its post movers M. The claim is that this is impossible. This is a result about the original honest proposal only.

## Tests on a chosen sign

Retain the notation $P,W=P\cap Z_K,p,Q$ of `../six.md`. The seven positions of I have bits 1 through 7, the two endpoints bits 0 and 8. An absent interior may be represented by a zero row in the interior matroid and no live columns. Every true maximum T has six interiors. It spans both earlier interior signs, so any omitted row is a noncoloop on both signs. Here and below “both signs” in a projection always means joint success of the two projection requirements, with separate row spaces.

Write $T_j=I\setminus\{j\}$. For the chosen sign the kernel of the seven earlier interior rows modulo L has dimension two. Form a two-row basis matrix of this kernel and partition its nonzero columns by projective class. Write C for the zero columns. For each $j\notin C$ let $N_j$ consist of all nonzero columns outside its own class.

* C is the set of primal coloops. The genuine bases omit exactly two positions in distinct nonzero classes. The only circuit on $T_j$ is $N_j$, by taking the unique kernel direction vanishing at j. A circuit of size one is a loop, and one of size two a parallel pair.
* The post functional gives a dependence of these dual columns with support M. When only one or two nonzero classes meet M none of these may meet M just once.
* Every genuine basis projects fully. For $h\notin C$ active on both signs every $T_j$ with $j\in N_h$ projects fully. It is a basis plus h. The unique circuit test of `deficient/two_short.md` would otherwise give a local pair on both signs. The same rule applies to a chosen-sign loop h active on the other sign, since a missing equation would use h alone. These statements require h live.
* At any true maximum, an omitted interior active on both signs has a common parallel in T by `projections/successor.md`. Any member i active on both signs occurring in a missing equation on seven interiors needs a common parallel in its support. Extend i to a chosen basis. The other basis elements, each of the two extras and the sibling give four groups, unless one extra is such a parallel.

The numerical tests of `../six.md` with a chosen moving sign require just that sign to have post rank one. This includes mode 4 whenever the chosen sign itself has zero gain and $\dim W\ge56$. Its endpoint cap $p+5$ follows on that sign alone. For mode 0 any omitted interior must be a loop or in a parallel pair there.

## Ordinary interiors and marks

Use D for the union across both signs of the following rows, allowing the absent row.

1. Rows inactive before K on a sign.
2. Rows with a lift moving no other product on a sign, or coloops on a sign with three alternative single coloop companions there that cancel endpoint changes.

Every row in D has unconditional width $p+1$ and is stationary on at least one sign. For the second assertion in case 2 with the opposite sign active, intersect the two-companion inclusions as in `deficient/two_lifts.md` and `deficient/two_short.md`. This gives $Z_{K_i}\subset L+\operatorname{span}(B_i)$ on the chosen sign. Containment in L alone is covered by the paired comparison. Otherwise $B_i\in L+Z_{K_i}$. If the opposite sign is inactive case 1 already applies. No row in a common parallel pair of interiors belongs to D. A row in D omitted from a true maximum must be inactive before K on at least one sign.

Call $J=I\setminus D$ the other rows and $H=C\cap J$ the marks. Each mark has to occur in an endpoint expansion, or in the residual relation of the endpoints in case of gain. For zero gain the coefficients on C are independent of the basis. Use the following bounds.

| Mode | Chosen sign requirement | Maximum marks |
|---|---|---:|
| 0 | zero gain, some W dimension less than 52 | 2 |
| 1 | zero gains, some W dimension less than 56 | 3 |
| 3 | chosen gain one | 1 |
| 4 | chosen gain zero, chosen W dimension at least 56 | 4 |

Mode 0 uses the one-direction endpoint restriction of `../six.md`. Mode 3 uses the three disjoint lifts of `deficient/two_short.md`. For mode 4, among five used columns in two endpoint coordinates either four are proportional, giving the alternative lifts, or the pairing argument there gives three disjoint lifts.

In mode 1, if both expansions use at least two marks each and are independent on this sign, split T into two groups each omitting a used mark and give the other endpoint its own group. Each endpoint adds four positions, impossible. If proportional, use the two-group endpoint argument of `deficient/two_groups.md` with this split of T and the opposite sign held fixed. A remaining local monomial relation on the chosen sign would give the joint T0 rank five of `../seven.md`. The numerical mode 2 test in `../six.md` already fails for this situation, with weaker Q and endpoint caps. This last application uses only the relation and the lower bound 52 on both dimensions. If an endpoint uses at least three marks and the other uses at most one, move three of those marks individually, with at most one of the moves changing the other endpoint. This is the disjoint-lift comparison. It follows that at three marks we have exactly two used by one endpoint and one by the other, disjointly. A sole endpoint using three marks also has the comparison.

## A restriction from an endpoint using a mark

In mode 0 fix any mark i and a live endpoint e using it. In mode 1 at three marks take i and e from the singleton side of the split. For **every** true $T_j$, a necessary equation on $T_j$ and e involves e. In mode 1 start with both endpoints. The other endpoint, which uses two marks, cannot occur by the split of T and the separate e group. This leaves the asserted equation.

On the chosen sign e must be parallel to i, since i is a coloop and otherwise the basis split of `../six.md` applies. If e is nonzero on the opposite sign and independent of i there, the groups $T_j\setminus\{i\}$ and i give a comparison targeting e. If e is zero there, first exclude i from the equation using those other interiors, e and the sibling. Then e is free given the remaining terms on the chosen sign. Thus e and i are parallel on both signs.

Any other interior active on both signs in this equation requires a common parallel within the other interiors. This uses the same four groups as for seven interiors, with e one of the extras. The only possible such pair is $N_j$ of size two. An interior inactive on the chosen sign but active on the other would instead be the singleton circuit $N_j$. The remaining terms contribute nothing on the other sign and leave i free on the chosen sign. If i were still free on the other sign given those terms, hold them all and apply the whole-pair comparison to i and e. The local alternative was excluded by `../six.md`. Consequently
$$
 |N_j|\le2,\qquad
 \text{every member of }N_j\text{ is active and parallel to i on the opposite sign.}
$$
In particular the same i is used across all maxima in the mode 1 assertion. This argument also applies to a necessary translated equation when a fixed row has been deleted.

## Numerical classification

Run `classify.cpp` with `evidence.hpp`. Use the profiles of `../six.cpp` on the chosen sign. Try all 4,012 partitions above, obtained by assigning each column zero, an existing class or a new class. Require all genuine bases and every actual maximum, not merely a single passing basis. The low mask in the code denotes D or a proved subset of D.

Use all moving pairs as in `../six.md`. A stationary interior on the chosen sign gets exterior cap $Q-1$ unconditionally. In modes 0, 1 and 3 both signs have exterior dimension bounded by Q since the other rank is at most five. Thus any ordinary interior also gets this cap. In mode 4 take the decrease only for chosen-sign stationary rows. A second test starts with one moving ordinary anchor when it has first priority. Its unconditional width is $p+1$ and it has exterior cap $Q-1$ in the common-budget case. Other rows use Q on fragments avoiding that anchor, except for unconditional decreases, using the crossing convention of `twolive/positive.md`. In mode 4 a moving ordinary anchor needs exterior cap Q, valid if the opposite dimension is at least 56 since its gain is at most one. For zero gains with the other dimension less than 56, first use mode 0 or 1. Every survivor there has $M\cap D$ empty, so no such single anchor is needed in the additional mode 4 pass. The start using moving pairs is unaffected.

Use the following orders after any initial pair, or for the separate single-anchor test.

* `common` takes interiors then endpoints. `every` takes any genuine basis A and ordinary rows, then remaining interiors and then endpoints. The latter interiors have cap $p+5$. Give ordinary rows the unconditional width on all charged fragments.
* `order` takes A and ordinary members of T first, the remaining T next, then all other rows as in `../six.md`. Test every basis contained in a true T. The zero outside cap bounds both T0 ranks touching T.
* In mode 1 use a missing equation on T and both endpoints, choosing its nonempty endpoint support F. For the last member e of F put $U=T\cup(F\setminus\{e\})$. The endpoint argument of `projections/successor.md` gives the after-U cap
$$
 \min(p+1,\ x+\lfloor(x+b_e(U))/10\rfloor),\qquad x=r_U+|U|-5+1 .
$$
The projection is known from T and the half comparison forces local membership on both signs. If e were neither zero nor parallel to a member of U, use two basis groups, the extra interior and the other endpoint, all on the chosen sign. Intersecting with the specified partner direction loses four dimensions. Use the same F for every basis of this T and both orders for a two-member F. For singleton F the other endpoint may be counted first at $p+5$, retaining $r_T$ in this formula. If an endpoint is absent one may instead assign the singleton test to that absent row, whose first-touch count is zero.

The omission mask E is an upper bound on possible true omissions. Reject coloops there and in mode 0 keep only loops or members of parallel pairs. If there is a mark in mode 0 require $|N_j|\le2$ for omissions. For every $h\in J\setminus C$ require all of $N_h$ among the omissions. For any omission in J require a partner in J parallel on the chosen sign with matching motion. These are necessary conditions above. The intermediate calls with partial D merely test other valid priority and width choices.

After 37,424 input profiles, `classify.log` has 4,546 cases in mode 0 and 10,952 in mode 1. All have $M\cap D=\varnothing$. Modes 3 and 4 leave none. Therefore both endpoint gains vanish and the chosen W dimension is less than 56. The recorded mode 1 profiles use the first two gains zero and minimum dimension at least 52. The output fields give mode, block, band, p, M, initial options, partition index, E, D, C, loop mask, parallel member mask and the dual classes.

The remaining possibilities are treated in `growth.md` and `opposite.md`.
