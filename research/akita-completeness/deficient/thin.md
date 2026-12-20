# A sign with two interior dependencies needs an extra full projection

Work on an eight- or nine-row miss at zero remaining rank. Keep the notation and earlier comparisons of `two_short.md`. Suppose one sign has interior rank $a=h-2$ modulo the local T0 space L. Both signs then have rank at most a. For a miss there must exist **a set of $a+1$ interiors containing a basis on this sign** whose $8(a+1)$ target addresses have full projection from $P_s\cap Z_K$ on each sign s. The statement uses the same fixed input and honest shared setup. It also uses the arbitrary-character one-interior, one-endpoint test of `modulation/one.md` for a single varying sign.

## Two conditional caps

Call a row free relative to the interiors on the chosen sign if it can vary there while every other interior is fixed. It is a coloop of the vectors modulo L. An endpoint which gains zero rank after the interiors has a unique coefficient on each such row, obtained using any interior basis.

Suppose a coloop i varies also on the opposite sign, and exactly one endpoint j uses it on the chosen sign. Suppose the endpoints gain zero on this sign. Let
$$
        P_0=L_s+\operatorname{span}(B_{\rm other\ interiors,s}),
        \qquad P_s=P_0+\operatorname{span}(B_{i,s})
$$
on the chosen sign s. In a miss
$$
                    B_{i,s}\in P_0+Z_{K_i\cup K_j},\qquad
           \dim(P_0+Z_{K_i\cup K_j})\le p+a+3 .                 \tag{1}
$$
Here $p=\max(\dim L_+,\dim L_-)$ and the twelve positions belong to i and j.

For the inclusion fix all variables on the opposite sign and the other interior products on s. The second endpoint is constant under these restrictions. Expose the twelve entries belonging to i and j. If i still varies, it varies on an entire component, and j is its affine multiple. Every other term contributes only a linear phase and a constant. For a nonmonomial ratio use the three-group split targeting the endpoint, merging both words of each input sibling into its assigned input group. For a monomial ratio use `modulation/one.md`. Both give a comparison with the setup coefficients averaged at their original law. Thus the inclusion follows from the annihilator criterion on this component.

For the dimension, before exposing the twelve entries use the same restriction to the opposite sign and the other interiors. Integrating the character over the remaining kernel after fixing i requires the pullback on these twelve entries to lie in an affine translate of $P_s\cap Z_{K_i\cup K_j}$. All other digits are fixed on this restriction. If its projection onto the eight entries of i fails, a necessary equation uses i alone. Its two halves are affine monomial copies. The sibling offset is uniform marginally at z because i varies on both signs there. Apply `monomial_graph.md` to the two halves, taking the offset average before imposing further restrictions, as in `two_short.md`. Hence the intersection has dimension at least eight. The intersection with $P_0$ has dimension at least seven since $\dim(P_s/P_0)=1$. The space in (1), known once the other interiors' T0 labels have been read, then has dimension at most $p+a-1+12-7$. These are separate conditional tests with choices depending only on z and the directions.

The second cap is the duplicate cap of `monomial_graph.md` and `two_groups.md`. When a row on one sign belongs to the local T0 space of a pair plus the first row's span, its new T0 label slots after that first row have cap
$$
              t+1+\lfloor(t+21)/10\rfloor,\qquad
                   t=\lfloor(H+20)/11\rfloor,\quad H=k+o.
$$
Indeed the local T0 ranks at the first row are at most t by the unconditional one-sign test. The additional rank in the second row on either sign is at most $\lfloor(t+21)/10\rfloor$. These use at most twenty omitted slots at each row. The space remains known if more rows have already been read. A nonzero monomial relation can be used in either orientation.

## Circuits if the conclusion fails

Assume no such set of $a+1$ interiors exists. Let C be any circuit of the chosen interior vectors modulo L. Extend C with one element deleted to a basis A, then restore the deleted element. This set has the unique dependence C. The proof in `two_short.md` applies to that set alone. Its projection would be full except in the following cases.

* A singleton is fixed on both signs.
* A circuit of size at least two has all its members fixed on the opposite sign.
* A pair varies on both signs and satisfies the local duplicate condition.

In the last case the two elements are parallel modulo L on the chosen sign. Every circuit meeting this pair at either element is a pair of the same type. This follows directly from the list since both members vary on both signs. The projective class containing the pair is thus isolated from every other circuit. Keep one arbitrary representative per such class and give the others the duplicate cap after the representatives. Write d for the number of these duplicates in total. The nullity is two, hence $0\le d\le2$. There are at most d representatives.

Call rows with unconditional cap $p+1$ ordinary. A row inactive on at least one sign is ordinary. The only possible exceptions to this cap, apart from duplicates and their representatives, are the coloops. In particular all representatives and coloops together number at most a, since they are independent on the chosen sign.

## Endpoint restrictions

Let u be the endpoint increment on the chosen sign. Write c for the certified number of endpoint halves in addition to the $8a$ coordinates of A on both projected signs. The necessary rank and slot inequalities are
$$
         p\ge 7a+4c-u+o,\qquad 11p\le nH+m,\qquad
         k=4(2h+e),\quad m=(0,10,17)_e .
$$
The first uses only the increment on the chosen sign, regardless of the opposite increment. After the interiors both endpoints have conditional cap $\min(H,p+a+5u)$ on this sign as in `two_short.md`.

If $u=1$, both endpoints must vary after the interiors. Write the second in terms of the first and A. At most one coloop occurs, by the three disjoint lifts of the first endpoint described in `two_short.md`. Any other coloop can vary alone and is ordinary by `two_lifts.md`. Take $c=1$ by the projection after holding the interiors. A larger increment is already excluded.

Let $u=0$. Consider the endpoint expansions in A. As in `two_short.md` the number of coloops lacking the ordinary cap is at most four. A zero column is ordinary by `two_lifts.md`. The following refinement supplies c.

1. If each endpoint has at most one nonzero term, take $c=0$. At most e coloops occur. If exactly e lack the ordinary cap, each such coloop varies on both signs and occurs in just one endpoint. Each admits (1).
2. If one endpoint has at least two nonzero terms, it adds its four positions by splitting A into two groups, each omitting a supported basis index. Take at least $c=1$. With one endpoint at most two coloops occur by the disjoint-lift test. With two endpoints, suppose the other has at most one nonzero term. At most three coloops occur. Indeed three uses of the first endpoint by coloops give three disjoint lifts moving at most one other endpoint once. Thus if three coloops lack the ordinary cap, each occurs in just one endpoint and each admits (1).
3. Suppose both have at least two nonzero terms. If the two expansions are independent, each endpoint can be tested with the other in a third group by itself. Any equation involving either endpoint is thereby covered and $c=2$. If the expansions are proportional, `two_groups.md` gives $c=2$ or the local endpoint duplicate cap. In the latter case use $c=1$ and at most three exceptional coloops. All nonzero coloop columns are then proportional, and four members of one projective class would all be ordinary by `two_lifts.md`.

## Slot count

Run `python3 -B thin.py` beside `check.py` and `two_short.py`. The code uses the physical layouts, the caps just proved and the one-sign rank test as in `two_short.md`. It tries the three mask families, every block and band and all outside ranks $o\le(nk+m-77a)/(11-n)$. The actual T0 basis of rank p is extended in priority order. Each row's conditional cap applies to fragments of labels first touched in that group, with the outside cap o applying to every fragment of the full basis.

The first pass lets a duplicate ignore all crossing fragments shared with interiors. It counts both endpoints after all interiors. This relaxes the cost for two duplicates next to each other. In every endpoint duplicate or single-endpoint-per-coloop case still present, try all assignments using the exact priority test in `pack`. Use the ordinary interiors including all representatives first, duplicates second, endpoints last. For an endpoint duplicate, take endpoint 0 after endpoint 8. For a coloop using exactly one endpoint, move this coloop to immediately after the interior duplicates and use (1). Such a coloop is never needed to specify an interior duplicate, whose partner is in its own isolated parallel class. In the surviving cases requiring (1), the first pass already rules out one fewer exceptional interior. Thus at least the full number of exceptional coloops must permit this separate reordering, with a new T0 extension basis for each. The code tests them all.

The replay covers 13,152 layout and outside-rank combinations. No eight-row record remains after the first pass. At nine rows it rules out all 140 single-endpoint-per-coloop and 68 endpoint-duplicate candidates after the exact checks. The remaining six have $u=0,c=2,d=0,p-o=43$ and require four exceptional coloops.

## The six equality records

Let D be the union of interior circuits. Every row of D is fixed on the opposite sign since there are no duplicates. On the opposite sign the intersection has dimension at least $8a+8=48$, and L contributes at most $p-o=43$. The interior rank there is at least four because the endpoint increment is at most one. Thus $2\le |D|\le3$.

If $|D|=3$, the four remaining rows are independent on the opposite sign, and both endpoints use the one additional direction on that sign. As before, at most one of these four rows occurs in the relation expressing the second endpoint from the first and the four rows. The other three are ordinary by `two_lifts.md`, contradicting the required four exceptions.

If $|D|=2$, the two dependencies force both rows to be loops. They are fixed on both signs. Delete their sixteen target positions and write V for the 48 remaining addresses. The same projection argument now works in an affine translate of $P_s\cap Z_V$, since the deleted rows' digits were fixed at z. This applies to the basis and both endpoint tests and gives $\dim(P_s\cap Z_V)=48$ on the chosen sign. The rank of $P_s$ off V is at most $p+a-48=o$. The rank of L there is already at least o, so all rows belong to the known space $L_s+Z_V$ of dimension at most $48+o$. This implies $11p\le9(48+o)+17$, contrary to $p=43+o$.

The new row projection tests allow six blocks, four bands, 512 masks, $5^9$ priorities, nine rows, four sign pairs and 128 space and partner choices. This is fewer than $2^{48}$ tests at $2^{-137}$ apiece. The local scalar hit bounds and the comparisons on the original tape retain the prices in the cited notes. A fixed-character envelope is charged only once for each family of tests, since the choice uses the earlier directions before the remaining draws.

## Eight live rows

In fact eight live rows now require both signs to have interior rank at most $h-3$. If $a=h-2$ on the chosen sign, the extra full projection gives $8(a+1)$ coordinates. The endpoint comparison with the interiors held supplies at least $4u$ more, on disjoint positions, where u is the chosen sign increment. Thus $p\ge 7a+8+3u+o$. The two earlier slot counts with unrestricted interior cap H and endpoint cap $\min(H,p+a+5u)$ suffice. Run `python3 -B eight_more.py`. It excludes all 4,320 outside and layout choices.
