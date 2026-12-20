# Two surviving signs in a high band

At the fixed honest request of `rankone.md`, suppose one direction survives on **each** sign after z and $U_K$, with at least three interiors moving on each. In a high band a miss now requires all of the following.

* The block is 24 through 28. Before exposing $U_K$ the interior ranks already satisfy $f=g=1$.
* The two moving sets of interiors agree. On this common set each pair is related modulo the local T0 space of the pair by a scalar monomial in the whole big ring. Every live interior outside the set has just one variable slot and no fixed entry.
* Writing p for the larger local T0 rank and m for the size of the common moving set, the following bounds hold.

| m | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| Maximum p | 23 | 24 | 24 | 34 | 36 |

Here a high band means any of the six bands whose addresses miss the first 256 big entries. The conditions do not rule out all high bands. Nothing is assumed about which endpoints move. We give the argument for a single surviving component first. It does not need a fixed component. The partial observation tests can also be applied away from K in low bands with the actual retained widths there.

## When most old dimensions lie on the target

Fix a sign s on which the rank after exposing K is one, moving a set D of at least three interiors. Let
$$
 Q=\dim(P_s|_{K^c})=1+\dim(L_s|_{K^c}).
$$
In this note q denotes an upper bound on Q. It is a slot count unrelated to the scalar field order. Let $H_0=L_s|_{K^c}$. For any $i\in D$,
$$
                    P_s|_{K^c}=H_0+\operatorname{span}(B_{i,s}|_{K^c}).
$$
Every other row belongs to this space after restriction off K. Every interior outside D belongs to $H_0$ there. In particular a nonmoving interior has unconditional cap $q-1$. The main claim is that **$Q>p-14$** in a high band. Only this sign, the actual T0 layout and the single-sign projection bound of `deficient/one_sign.md` are needed for this claim in blocks 24 through 28.

For any anchor i in D we may reveal only some of the T0 labels meeting i. On columns C where this determines $B_{i,s}$, the projected right hand side is known. Regardless of whether the event making this the right space has occurred, it defines a conditional projection test on C for any other row j. After holding those labels, a set of labels in j independent modulo the held ones on either T0 sign can contribute at most q slots on C. Use the conditional test on a deterministic choice of labels. In high bands all 256 columns are available for C.

Fix one T0 sign of rank p. Use $r_i$ and $r_{ij}$ for the ranks of the labels meeting i and meeting i or j, respectively, on this T0 sign. A column set never changes which **whole** T0 labels qualify as independent. We first bound these ranks from below, then test them by observing selected portions of i.

### Whole anchors

For a nonempty subset S of D of size at most two, form a T0 basis starting with the labels touching S. After these labels are held every row has cap q. Use $q-1$ on nonmoving interiors. Let F be the maximum number of labels avoiding S that can fit. As in `rankone.md`, charge a crossing in both rows but count it only once. Then the T0 rank of S is at least $p-F$. The function `remaining` computes F. To bound it from above we allow every physical label that does not meet S, including labels from rows that could be inactive. We also permit q on each endpoint.

### Adjacent label pairs

Write $n_i$ for the number of physical labels meeting row i, allowing every active choice. In blocks 24 through 28 they tile the entire row, with cuts at the ends. The T0 boundaries of distinct rows i and j differ by a nonzero shift modulo 11 since the row width is 256. Put
$$
              d=\min\{3(i-j)\bmod11,3(j-i)\bmod11\}.
$$
For either offset, pair successive labels of j disjointly, starting at label zero or one. Each pair has a label of i crossing the boundary between its two members. If that label meets the two fragments in widths l and h in increasing order, then $l\le d\le h$. This holds even with a cut at an end, since only one of the widths can be shortened. Different pairs have distinct crossing labels on i.

Choose a T0 basis of the labels in j by index on the sign of rank p. Keep the pairs for which both members belong to this basis. If t pairs remain, reveal their t crossing labels of i. This determines the row of i on their slots, including structural zeros. At least t of the $2t$ labels in j remain independent after the revelation. They supply at least the sum of the t smaller widths l, since every larger width is at least every smaller width. Thus this sum is at most q. There were at most $n_j-r_j$ pairs lost. For a pairing with b pairs sort all b smaller widths and let a be the number of cheapest ones fitting within q. Necessarily
$$
                             r_j\le n_j-b+a .
$$
The function `upper` takes the smaller bound from the two pairings. These tests are applied in both orders to each pair in D.

### Alternating labels

Partition the labels of i by the two parities in their physical order, giving two disjoint column sets $C_0,C_1$ covering the row. Write $V_0,V_1$ for the spans of these labels on the selected T0 sign and $V_j$ for the span of the labels of j. Let $t_a=\dim(V_a\cap V_j)$. The rank on the quotient by $V_j$ gives
$$
                 t_0+t_1\le n_i-(r_{ij}-r_j).
$$
Indeed the sum of the two separate quotient ranks is at least the joint quotient rank, and the sum of the two original ranks is at most $n_i$.

Start with the same basis of $r_j$ labels in j in both tests. On exposing parity a of i, delete $t_a$ basis labels to retain a basis modulo $V_a$. Each deletion loses at most $11-d$ slots from $C_a$, since a j label meets at most two consecutive i labels. The uncut basis has eleven slots per label and the two end cuts lose a total of at most $m_j=11n_j-256$. Summing the two conditional tests yields
$$
   11r_j-m_j\le 2q+(11-d)(t_0+t_1),
   \qquad d r_j+(11-d)(r_{ij}-n_i)-m_j\le2q.                    \tag{1}
$$
Use the preceding whole-anchor lower bounds for both ranks. This is a necessary inequality for each ordered pair. The labels and deletions depend only on the input T0 matrices, with ties by index.

### The high-band count

Run `python3 -B twosigns.py`. For blocks 24 through 28 set $q=p-14$. Try $15\le p\le211$ and every D of size at least three. A first filter permits q on every row, so no anchor with $r_i>n_i$ need be included even hypothetically. Of 16,086 remaining choices, 15,294 pass the whole-anchor rank limits and 30 pass the adjacent-pair limits. None passes (1). This proves the single-sign claim for these five blocks.

For block 23 use the weaker $q=p-7$. It follows directly from the sibling and endpoint projections for any surviving sign here, since $\dim(P_s\cap Z_K)\ge8\max(f,g)+4U$ and the total increment on s is at most $\max(f,g)+U$. The only first-filter possibilities are $D=\{5,6,7\}$, $8\le p\le13$. Use the adjacent test with i equal to 6 and j equal to 5. The variable labels of row 5 start partway into it, and these pairs still have the stated overlaps with the full row 6. Every case fails. No alternating estimate is used on the partial row.

## Consequences when both signs survive

Put $a=\max(f,g)$. The sibling and endpoint projections of `rankone.md` give $Q\le p-7a-3U$ on each sign. Hence $a=1$ and $f=g=1$. Further, no pair of interiors can have full joint projection onto its sixteen addresses from W on both signs. Otherwise the same argument with $16+4U$ in place of $8a+4U$ gives $Q\le p-15$.

On each sign the interior rank survives unchanged, so an interior varies there before exposing K exactly when it varies there afterwards. An interior varying on just one sign would have full projection on both signs by the sibling result. Another interior varying on the opposite sign is free there given the first, supplying a joint projection. This is impossible. Thus D is common to both signs. On every pair in D the directions are proportional on both signs. The nonmonomial and monomial pair comparisons of `deficient/interior_projection.md` and `deficient/monomial_graph.md` apply at z. The one input product is uniform on both signs there. A miss therefore requires
$$
                  B_j-cX^kB_i\in L_{ij}
$$
on both signs for one whole-ring scalar monomial, with $L_{ij}$ the span of the T0 labels meeting i or j. The notation here acts on the corresponding big components exactly as in the pair comparison.

Since $P_{0,s}\cap Z_K=L_s\cap Z_K$ on both signs, the projection of W onto interior coordinates is fixed before observing z. Any ordinary live interior has full projection onto its addresses by the smaller-observation argument of `rankone.md` using its local whole-product law. If it is outside D, any member of D is free given it and adds eight addresses. Thus all live interiors outside D have only one variable slot and no fixed entry.

Finally run the second count at $q=p-7$. On each pair i,j in D the T0 rank increment at j after i on either T0 sign is at most $\lfloor(n_i+21)/10\rfloor\le4$ by the local duplicate estimate. Indeed $n_i\le25$ and at most twenty slots are lost at two cuts. Thus $r_{ij}\le\min(n_i,n_j)+4$. After i, give every other moving interior cap $n_i+5$ from $L_{ij}+\operatorname{span}(B_i)$. When two anchors are held use the better cap. This also improves both **partial** tests for the ordered pair i,j to $\min(q,n_i+5)$ because the same projection of this space onto C is known from the held fragments of i. No conditioning on the monomial is needed. Every other interior has cap one. The new scan leaves 6,319 numerical profiles and gives the bounds in the table. These are overestimates of possible profiles, with no claim that any of them occurs.

## Controls and error allowance

Run `python3 -B twosigns_controls.py` beside `twosigns.py`, `rankone.py` and `controls.py`. It reconstructs the physical slots directly, checks the overlap bound for alternating labels, uses an independent subset optimization for the two pairings and replays the count with transfers in the opposite row order and exact subset counts within a row. It checks 235,902 packing calls and 15,546 pair bounds.

For each additional one-sign test allow six blocks, six high bands, 512 masks, four sign pairs, nine next rows, 128 subsets of interiors and 64 space and exposure choices. For whole observations the subset identifies the one or two held rows, and the additional choices allow an anchor within that set, the spaces $L_s$, $L_s+B_i$ or $L_{ij,s}+B_i$, and the deterministic basis or extension. For partial observations the subset identifies i, the next row identifies j, and the choices include the two pairings, both parities and both candidate spaces. The only independent labels needed are determined by the fixed input and the specified observations. There is no union over D, the retained pairs or arbitrary subsets of the labels in a row. These are fewer than $2^{33}$ applications at $2^{-137}$ each, costing less than $2^{-104}$ after early selection. Earlier activation, endpoint, local, sibling and pair comparisons retain their own stated costs.
