# Zero remaining rank requires a deficient interior projection

Use the honest experiment and notation of `seven.md`. In any surviving eight- or nine-row case, on at least one big sign the projection of $W_s=P_s\cap Z_K$ to the positions of all live interiors is deficient. This applies to **arbitrary endpoint directions**. In particular, every surviving case fails the following sufficient condition on interiors alone.

* Each live interior varies on both big signs before revealing the target.
* For each such interior split the other live interiors into at most four groups, each leaving it free on both signs. Alternatively use at most three groups each leaving it free on at least one sign. Different groups may use different signs.

The alternatives can depend on the chosen interior. For example, every triple of live interiors independent on both signs suffices. Use pairs of other interiors as groups. The result also allows some dependent triples. A more general sufficient test is to order the interior rows and apply this condition to each row against only the earlier rows.

This is a conditional comparison or a small exceptional event. No change is made to the shared setup, the proof size or which proposal is accepted. Run `python3 interior_projection.py` beside `check.py`. All layouts and ranks used below are deterministic upper bounds. The only source inputs for the arithmetic are the order-three and order-four counts identified below.

## One missing pivot

Apply `cube_forward.md` to one whole target slot where an equation has nonzero coefficient. With both small factors active, the hit test costs the scalar cube atom raised to the 256th power before taking the $2^d$-th root. With one small factor active 128 independent word tests suffice. The improved inputs are
$$
 A_3=4310388124879127346294362976003323888/q^4,
 \qquad A_4=12677/10^6
$$
from `interiors/cubes.md` and `faces/count.md`. Thus at d at most four, on one missing pivot the fixed-character bound is below $2^{-100}$ for two active factors and $2^{-50}$ for one. Empty groups are legal. With the three-group alternative above use one half of the interior as target and the sibling half as a fourth group. The full product is uniform at z, so holding its sibling leaves this half free. A deficient equation must have a nonzero coefficient on at least one of the two halves.

This proves the implication from the stated condition to a full projection on both signs, outside a comparison. In the ordered version use the last row appearing in a deficient equation. Fixed-character estimates use `frequencies/prices.log` for the full Fourier norm and `factor.md` for the restricted norm. As long as the actual test is chosen before seeing the output, a single allowance covers all such choices.

## A pair with a nonmonomial multiplier

Suppose the other interiors are held, interior i is uniform and an endpoint or another interior j satisfies $Y_j=(\lambda Y_i+b)_{\rm retained}$ for a unit $\lambda$ in $F[X]/(X^{2048}+1)$. Assume $\lambda$ is not a scalar monomial. An equation with nonzero coefficient on any one chosen slot of j has the same $2^{-100},2^{-50}$ bounds as above.

Use the largest power of two m such that the exponents of $\lambda$ agree modulo m. After a signed permutation of the input by a monomial, write $\lambda=a+Zb'$ where $Z=X^m$, and $a,b'$ are nonzero in $D=F[Z^2]$. Here $1\le m\le1024$. For each of the m input residues the two coordinates $v+Zw$ over D map to
$$
              (av+Z^2b'w)+Z(b'v+aw).
$$
The two input groups are all v positions and all w positions. The third group comprises all the retained j words outside a target set T in the chosen 256-word slot.

If $m\le128$, take the 128 positions of even parity in the slot, meaning index modulo $2m$ below m. If $m\ge256$, the whole slot has constant parity and may be taken. Varying either input group alone is onto T. For completeness, $D=F[Y]/(Y^{1024/m}+1)$. For $m=1024$ this is F. Otherwise D has the two component fields of degree $512/m$, by the same factorization as the big ring. A nonzero coefficient may be a zero divisor. Its image still projects onto any consecutive run of at most $512/m$ coordinates, since varying one factor freely gives two scalar-multiple halves. Within each residue and parity the selected positions form such a run. For $m\le128$ their number is $128/m$, and for $256\le m\le512$ it is at most one. The third group leaves T free since $\lambda$ is a unit.

Apply the three-group calculation of `cube_forward.md` to T. Changing the input by a signed permutation never regroups the original input digits in this argument, since their contributions are still functions of individual scalar coordinates. In the mixed difference all words of the chosen output slot outside T contribute zero. For two active small factors the 128 or more selected digit vectors are individually determined. For one active factor select one word of T from each touched pair and hold its partner fixed. There are at least 64 independent tests. The order-three constant above gives the asserted bounds.

The scalar monomial case instead uses `monomial_graph.md`, with the same proof for a retained endpoint j. The chosen slot is still a set of 256 consecutive coordinates within one half. The offset condition concerns the **whole** product difference before restricting to the retained half. No conditioning on a favorable value of this difference is used.

## Count the slots

Assume a full interior projection on each sign. Let n be the live count, e the endpoint count, $h=n-e$ the number of interiors, $k=4(2h+e)$, and $p=\max(x,y)$. Write $U=\max(u,v)$ and let o be the smaller of the actual dimensions of L off K. The hypothesis of zero remaining rank gives $P\subseteq L+Z_K$. The projection on the interior slots has dimension $8h$ on each sign. Its kernel contains $P_s\cap Z_E$, of dimension at least $4U$ by `halves.md` with the interiors held. Adding back the outside dimension yields
$$
       p\ge 7h+3U+o,\qquad H=k+o.
$$
Indeed the sign increment is at most $h+U$. For a fixed independent T0 basis on the sign of rank p, projection onto its fragments in each row is onto in the known space $L_s+Z_K$ on the sign giving o. Thus those fragments have combined length at most H per row, with at most o outside K. This uses `one_sign.md`. Each of the p labels contributes eleven positions apart from the outer cuts, so
$$
             11p\le nH+m,\qquad
             (11-n)o\le nk+m-77h,
$$
where $m=10$ or 17 for one or two endpoints.

The function `packed` uses the actual layouts from `check.py`. A list of priority groups specifies which rows are exposed first. At each stage extend the chosen T0 basis by taking independent labels touching its rows before looking at the next group. Within the group impose the known-space cap on the labels first touched there. Always impose the outside cap o on **all** selected labels in each row, since the full basis is independent unconditionally. A boundary label is a single choice. Enumerate the at most eight internal choices, and in each row consider its possible outer cut. Complete labels cost eleven slots. Taking those with least outside cost first maximizes their number. All sets of actual active labels are covered by allowing every label that avoids inactive rows.

The initial count leaves no eight-row case. All nine-row survivors have $p<52+o$ and hence $U=0$. After all interiors are known each endpoint lies in the span of L and the interiors, giving cap $p+7$ for its new labels. With this extra count the 30 remaining records satisfy
$$
         49+o\le p\le 50+o,\quad f,g\ge6,\quad
         \dim W_s\le57.
$$
In particular no endpoint can add all four of its coordinates beyond the interiors on either sign.

## Both interior ranks seven

All seven interiors are jointly uniform given z. If both endpoints are fixed given z, each endpoint row belongs to L on both signs. Give those rows the unconditional cap p. This eliminates every remaining record.

Take a varying endpoint. Express its whole product in the interior basis on each sign, with an affine offset. If its supports across both signs together involve at least two different interiors, split the interiors into two groups, each excluding at least one supported row. Either group leaves a full retained endpoint half free. A missing pivot is then covered. If just one interior i is used and only one sign is active, hold all other interiors and split the two halves of i as the two groups. Either half alone can vary the endpoint. Thus the only remaining possibility uses the same i on both signs with nonzero coefficients. This is exactly a unit multiplier of i. The nonmonomial case was treated above.

For a monomial the only uncovered case has the whole row difference in $L_{ij}$ on both signs. Use the last paragraph of `monomial_graph.md`. The row i has T0 rank at most $t=\lfloor(H+20)/11\rfloor$ on either sign, since two partial images omit at most twenty positions. The additional T0 rank of j given i is at most $d=\lfloor(t+1+20)/10\rfloor$. After all interior images are held the endpoint j has the stronger cap $t+d+1$ from $L_{ij}+\operatorname{span}(B_i)$. Keep cap $p+7$ for the other endpoint. This excludes every record in `late`.

## A sign of interior rank six

On that sign delete one interior i so the others give a basis. The three remaining rows cost at most $p+6$ each after this basis. The check leaves exactly block 28, band 0 or 3, $o=16,p=66$. On any sign of rank six the *only possible deletions* are among indices 2, 5 and 6. Thus rows 3, 4 and 7 occur in every basis on both signs, including a possible rank-seven sign. Their three coordinates in any basis expansion are intrinsic. Each of these rows is free on either sign given all other interiors.

On the chosen rank-six sign, suppose a row j among 3, 4 and 7 is absent from **both** endpoint expansions. It is then free on that sign even given all other products. A missing equation involving j on either sign is covered by choosing one half, using its sibling as one group and all other products as the second. It follows that $Z_{K_j}\subseteq W_s$ on both signs. Hold all other products and expose the target entries belonging to j alone. If j still varies, use the single-interior arbitrary-linear-phase comparison of `endpoint.md`. Otherwise
$$
             B_j\in L+\operatorname{span}(B_{\ne j})+Z_{K_j}.
$$
On the selected sign the right side is exactly P since it contains every row and $Z_{K_j}\subseteq P$. Its dimension is at most $p+6$.

Now encode the five interior basis rows other than j, the deleted row i and the endpoints, then j. The respective caps are H, $p+5$, $p+6$. The check excludes every deletion and every such j. Therefore each of 3, 4 and 7 occurs in at least one endpoint expansion. One endpoint uses two of them. Partition the interiors into two groups, each missing a different one of those two rows. Each group leaves the endpoint free on the selected sign, so it adds all four coordinates, a contradiction.

## Costs and verification

The fixed-character estimates use the reference sum of `frequencies/prices.log` below $2^{75}$ for the 36 weighted slots including selection and the physical-row choices. The two-active contribution of $2^{-100}$ costs below $2^{-25}$. The single-active contribution costs below $2^{-41}$ by `factor.md`. These uniform bounds need no union over directions, partitions or missing pivots. The offsets, single-interior comparison and their own costs are as in `monomial_graph.md` and `endpoint.md`.

For the one-sign rank tests the actual labels are fixed by the input. For each priority assignment choose one T0 extension basis by index. Condition only on the images of earlier groups. All spaces used for projections are then known, including the space with $Z_{K_j}$ added, even before checking whether the predicted rank event is true. Allow six blocks, four bands, $2^9$ masks, $4^9$ priority assignments, nine rows, two signs at each of the two levels and 128 choices of space or special partner. This is below $2^{45}$ tests at cost $2^{-137}$ each. There is no union over the possible values of z, the unknown active-label subsets or the values of slopes in the rank tests.
