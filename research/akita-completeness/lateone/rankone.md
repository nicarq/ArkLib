# One remaining direction requires two earlier interior directions on each sign

Use the ideal shared tape at the fixed honest request and setup-independent coins of `reverse/README.md`. In blocks 23 through 28, suppose the whole rank after observing the local T0 images z and the active target entries $U_K$ is one. The earlier endpoint comparison of `residualrank/split.md` requires this remaining direction to move an interior.

**A miss requires a low band and at least two interior directions on each sign before exposing $U_K$.** This holds for any number of moving interiors and either, both or neither endpoint. No assumption on ratios of products is needed. It leaves earlier interior ranks at least two on each sign open.

The argument uses the one-sign T0 projection of `deficient/one_sign.md`, the endpoint restriction of `deficient/six.md`, the forward projection of `deficient/halves.md` and the sibling case of `deficient/two_short.md`. The last reference matters when the earlier interior ranks differ. This is an analysis of honest rejection at the original proof size. All comparisons occur on the single-proposal law before applying the early selection multiplier.

## Coordinates before the target

Write $L$ for the span of z, $P_0$ for L plus the whole interior products, and $P$ for $P_0$ plus both whole endpoints. Denote the surviving sign by $+$, with the other sign $-$. On these two signs put
$$
 x=\dim L_+,\quad y=\dim L_-,\quad p=\max(x,y),\quad
 (f,g)=\dim(P_0/L),\quad (u,v)=\dim(P/P_0).
$$
Pairs denote the two component dimensions over their respective large fields. Here $1\le f\le h$, $0\le g\le h$, where h counts live interiors. Write e for the number of live endpoints, $n=h+e$, $U=\max(u,v)$, $k=|K|=8h+4e$ and E for the endpoint addresses. The active set consists of whole big addresses. For a set of such addresses A let $Z_A$ be the dual supported there. Let $W_s=P_s\cap Z_K$.

For a miss the endpoint restriction gives
$$
 P\subseteq P_0+Z_E,\qquad \dim(P_s\cap Z_E)\ge4U.
$$
Its first part follows by exposing only the endpoint target entries after the interiors. Its second part uses the independent retained endpoint halves on the sign of greater increment. In particular the projection of $W_s$ to interior addresses is exactly the corresponding projection of $P_{0,s}\cap Z_K$. Subtract the endpoint-supported part to obtain this identity.

The sibling projection implies full projection onto the eight addresses of each member of any set of interiors independent modulo L on a single sign, simultaneously on **both** projected signs. To recall its use, a missing equation involving one of these rows has a free component of that row given all others in the set. For a doubly active row split its sibling half and the other rows into two groups. For a singly active row use the monomial sibling comparison with its offset averaged under the smaller row observation, including the boundary case of `deficient/two_short.md`. The projection argument uses the directions at z alone and applies at every residual rank. Adding the endpoint kernel gives
$$
 R=8\max(f,g)+4U\le\dim W_s.
$$
If $f=g$ this already follows from the separate-sign test in `deficient/halves.md`.

Writing $a_s=\dim(L_s\cap Z_K)$, rank-nullity before and after exposure gives
$$
 \dim W_+=a_++f+u-1,\qquad \dim W_-=a_-+g+v.
$$
Thus $p\ge\max(R-f-u+1,R-g-v)$. On the frozen sign all rows belong to the fixed space $L_-+Z_K$. Its dimension after deleting K is at most
$$
 o=p-R+g+v.
$$

## Counting independent T0 labels

A label means a nonzero T0 image row, with all eleven slots before any cuts. Indices with identical rows can be retained separately. The basis always uses independent indices. For a subset of product rows A let $L_A$ be the span of **all** T0 images meeting A, including cut labels in full. These spaces and their ranks are fixed by the request.

Take a T0 basis on either sign, adding independent labels by priority groups of product rows. First add labels meeting the first group, then those meeting the second, and so on. For ties use increasing T0 index. A boundary label is one choice. The selected labels first touched at a group are independent conditional on all T0 images meeting previous groups. For any set of these labels and any one product row j, their slots in j must have onto projection from each known candidate space containing that row. Otherwise a fixed relation on the selected fragments is tested by `deficient/one_sign.md` after revealing just the earlier labels. The same holds for the projection outside K. Consequently a space of dimension c known then permits at most c of their slots. The actual candidate event need not be conditioned upon. A label independent after the earlier groups is independent unconditionally as well.

For a high band $Z_K$ is disjoint from the low support of every product row. The frozen space restricted to that support therefore has dimension at most $o\le p-4$. Each of the p selected independent labels supplies eleven slots, except at most 17 omitted at the outer cuts altogether. This would give $11p\le9(p-4)+17$, impossible. This high-band argument also works with $R=4(f+g+U)$ alone.

For a low band every row has the unconditional cap $H=k+o$. The same full basis has at most o slots outside K in each row. After revealing all interior labels, an endpoint has cap
$$
 J=p+\min\{f+u+1_{u>0}4(e-U),\ g+v+1_{v>0}4(e-U)\}.
$$
For zero increment it belongs to $P_0$ on that sign. Otherwise $P_0+Z_E$ has dimension at most $p+f+4e-(4U-u)$ on the first sign, using the endpoint restriction. The other sign is identical with g and v.

## A local test for a known projection

Let I be a set of interior rows. On one sign suppose the projection of $W_s$ onto interior addresses is known after just the labels meeting I. It suffices to have a candidate space known at that time which agrees with the projection on the event being studied. Choose a subset T of interiors containing I on whose addresses this space projects onto. Suppose j is another interior and projection fails on $T\cup\{j\}$. Then outside a paid comparison the row $B_j$ belongs on at least one sign to
$$
               L_{T\cup\{j\}}+\operatorname{span}(B_i:i\in T).             \tag{1}
$$

Indeed on the full fiber at z and the product values, failure of the forward comparison requires the pullback of a nonzero sparse character to belong to W. Its projection to $T\cup\{j\}$ must satisfy a linear equation involving j, because projection onto T alone is full. That equation is available from the labels of I. Estimate its hit probability by holding only the labels meeting $T\cup\{j\}$ and the products indexed by T. Unless (1) holds on some sign, the whole product j is uniform on both signs. The equation then has the projected-half bound of `deficient/halves.md`, including the sparse-character union. Fixed terms from T only translate the equation. This estimate drops all later conditions, including the event on which the candidate space is the right one. No choice after seeing an output enters the comparison.

Let $r_T$ bound either rank of $L_T$. After holding its labels put $d=\max_s\dim(L_{T\cup\{j\},s}/L_{T,s})$. Let m bound the number of slots of the new labels meeting j which lie outside j. At most two boundary labels can lose slots. The right side of (1) is a known space of dimension at most $r_T+d+|T|$ on the witnessing sign. The one-sign projection on a conditional independent set of size d implies
$$
 11d-m\le r_T+d+|T|,\qquad
 C_j=r_T+|T|+\left\lfloor\frac{r_T+|T|+m}{10}\right\rfloor .             \tag{2}
$$
Thus $C_j$ is a cap for the independent slots in j **after T**. The same space is known if still more rows have been held. The T0 sign on which d is attained may differ from the sign of (1).

Use a maximal T by inclusion. Then (2) applies to every remaining j in the family being extended. The same argument works if projection is required on both signs and both are known after I. A failure on either sign suffices. More generally this local test works with arbitrary residual rank and any column space that gives a necessary pullback equation under the stated smaller observation.

## When a sign has interior rank one

Fix an interior i nonzero modulo L on a sign with interior rank one. Call i the anchor. At least one exists. When f is one, every interior moving after $U_K$ is an anchor. The space $P_0$ on this sign is known as soon as the labels meeting i have been exposed. All other interiors then have cap $p+1$. Projection of W onto the eight addresses of i is full on both signs by the sibling result.

When $f=1$, the positive increment of $P_{0,+}$ survives K. Hence
$$
 P_{0,+}\cap Z_K=L_+\cap Z_K.
$$
Its projection onto **all interior addresses** is fixed even before z. This stronger identity is why a separate test for fixed interiors works below.

1. If $g=1$, start with any anchor on the frozen sign. Maximize T containing that anchor with full frozen projection. If $f=1$ too, require both projections onto T. The space on the frozen sign is known after this anchor, and the moving-sign space in the latter case is fixed. Writing $s=|T|$, the dimension on the frozen sign is at least $8s+4U$. Hence $8s\le p+1+v-4U$ and the unconditional outside cap drops to $\min(o,p+1+v-4U-8s)$. If both projections are used, also impose $8s\le p+u-4U$.
2. If $f=1$, separately start with each moving-sign anchor and maximize T for the positive projection. Then $8s\le p+u-4U$. On the positive sign the whole space P has dimension at most $p+1+u$. Its projection outside K has dimension at most $p+1+u-4U-8s$. All product rows project there into the known outside projection of $P_0$, since $P\subseteq P_0+Z_E$. Impose this extra outside cap on all selected labels **not meeting i**. They are jointly independent after the anchor. The unconditional frozen-sign cap still holds on the full basis. When the preceding frozen test also applies use the largest outside cap of any of its surviving choices.

In each test first read i, then $T\setminus\{i\}$, then the other interiors, finally the endpoints. To bound $r_T$ count labels touching T alone, with the same anchor-first rule. For the whole basis apply (2) on the third group together with the known $p+1$ cap. For a possible single-slot anchor the checker also permits the weaker alternative of skipping the local test and using cap one at that row.

## A second choice of T

Suppose $f=1$. Let A be the surviving positive anchors and F the remaining live interiors. Every member of F is fixed on that sign before K, hence has the unconditional cap p. If F contains a row i without a possible one-slot contribution, choose one such i. The positive projection is full on i even if it is fixed on both signs. Indeed a live ordinary row is uniform given just its own labels by `carry/argument.md`, and this projection is fixed before any label. A deficiency therefore gives the same sparse forward exception.

Maximize T containing i now **within F** for that positive projection. Apply (2) as before, with cap p for all of T. If T already has the largest permitted cardinality $\lfloor(p+u-4U)/8\rfloor$, all remaining interiors have cap $C_j$ after T. Otherwise use it just on $F\setminus T$. Read those first. Some row of A must be a positive anchor, so read one such row at unrestricted width, then the rest with cap $p+1$. Endpoints always come last. This last argument does not require three moving interiors.

## Replay and error budget

Run `python3 -B rankone.py` and `python3 -B controls.py`. Both need only the standard library. The first enumerates every mask, block, low band and retained rank profile with $\min(f,g)\le1$. The rank search uses $p\le211$, the number of possible local T0 labels on either sign. With $a=\min(f,g)$ and $m=(0,10,17)_e$ it first requires
$$
 11p\le nH+m,\qquad
 11p\le aH+(h-a)(p+a)+eJ+m+20a+10e.
$$
For $a=1$ take a basis anchor on that sign first. For $a=0$ every interior lies in the frozen L. At most two crossings at an anchor and one at each endpoint need an extra allowance of ten slots when a label has already been charged to an earlier group.

The layout places label l at positions $16768+11l$ through $16768+11l+10$. A window begins at $256(8b-124)$. A label touching an inactive row is omitted. Unknown active sets are bounded by allowing every other label. The target coordinates of relative row i are offsets $[8i-4,8i+4)$ clipped to $[0,64)$ in the chosen band.

The packing state records whether a crossing label was selected at the previous boundary. Each choice pays its outside slots in both rows. A conditional cap pays its slots only on rows at its earliest priority. A crossing need not be paid again at a later priority. A cap after the anchor omits both fragments of a label touching that anchor. Try each outer cut separately. Complete labels cost eleven slots, so sorting first by outside cost maximizes the count fitting both constraints. No independence is required of the hypothetical choices in the search. At the real input an independent basis exists and would have to fit.

The independent check reconstructs slots by absolute row and column and verifies all masks. It checks 864 packings by direct enumeration of internal and outer cut choices, including restrictions to a subset. Altering the outside budget, priority order or second outside cap changes the expected answers. This is a written proof with finite checks.

To count the one-sign T0 tests allow six windows, ten bands, 512 masks, four sign pairs, nine next rows, $5^9$ priority assignments and 256 choices of known space and exposure. A greedy basis by priority gives its prefix at each earlier group. The spaces are L, L plus the target, L plus one of seven anchors, $P_0$ with or without E and the spaces in (1) for any of 128 interior subsets. Each space uses its indicated observation. The independent set in (2) can be chosen with T first and j second. All row projections after deleting K follow from the corresponding projection on the original slots. The choices total less than $2^{49}$. At $2^{-137}$ each the sum after $251/250$ early selection is below $2^{-88}$.

The local sparse comparisons allow six windows, ten bands, 512 masks, four sign pairs, nine next rows, 128 subsets and eight possible anchors, including no anchor. This is below $2^{36}$ choices at $2^{-3645}$ apiece. Previous activation, local uniformity, endpoint and sibling comparisons retain their own costs. No global estimate of the uncovered prices or of the recursive completeness probability follows.
