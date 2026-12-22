# Two projections of the partial opening

Use [the setup condition](README.md). A permitted change of two tested entries by $s v,t v$ needs $c_js+c_{j'}t=0$. Fix some nonzero pair $(s,t)\in F^2$ satisfying this equation. It is chosen from c before U. Even when both coefficients vanish one can use $(1,0)$.

## Blocks 14 and 15

Use block 14 and the zero-rank branch of [block 15](products.md#the-product-strip-in-block-15). In 14 the opening part depends only on $T_0$ and fixed earlier data before drawing the L1 opening point. We can use all 64 offsets. In 15 the products do not change and we only test targets $a\ge1$. Take any whole active native label in $S_1$ rows 64–95 for 14 or 98–108 for 15. There are respectively 682 and 246 candidate labels. Let r be its containing row. On each target this opening row uses a pair of big entries at within-band offsets $2(r-64)$ and $2(r-64)+1$ for 14, or $2(r-96)$ and $2(r-96)+1$ for 15. Take the above nonzero pair for these two addresses.

If a nonzero character on this target annihilates all these changes, take one active small sign with square root $\sigma$ of minus one. The same field functional acts at the two addresses. For each of the sixteen small cells their packed multipliers in this sign obey the linear relation with coefficients s and t. Invert the [linear part of packing](../../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) on this sign. The relation now holds between the logical digits projected at distance 64. The two big entries each store the eight radix-sixteen planes of 256 words. Recompose with powers of sixteen. Writing $E_k(j)$ for the k-th field coordinate of $E_1[r,j]\in K$ at time j, this gives in particular
$$
 s(E_0(j)+\sigma E_0(j+64))+
 t(E_2(j)+\sigma E_2(j+64))=0,\qquad 0\le j<64 .
$$
Here k starts at zero and the subscripts refer only to point-field coordinates in this equation. [ScalarConflict.relation and recompose](../pool/modules/ScalarConflict.lean) check the underlying linear steps.

In the first slot of the selected label, lanes zero and one differ except on raw mass at most $2\cdot8^{-128}$ by the [grid exposure](../freeprefix/opening.md#the-source-of-uniform-differences). On success the difference is nonzero also after projection to either sign, since its entries have magnitude at most seven. Select the slot by Boolean values of the eight slot variables and leave only the lowest lane bit varying, with all other lane bits zero. The projected vector is now affine in this K coordinate. The coefficients of its four F coordinates include the nonzero projected lane difference times s or t. Thus at least one displayed equation is a nonzero polynomial in the actual independent point, of total degree at most 12 over F. Charge $12/q$ per sign and target, at most forty times, before any passage depending on this point.

This excludes rank failure on the stated opening branches. The condition in 15 that the product part is fixed does not require the point. All restrictions defining this test are fixed before the final translation on the setup fiber.

## Block 29

Apply [the paired proof](../freeprefix/opening.md#squaring-and-restricting-the-phase) using the same three low lane bits y and remaining coordinates $\rho$. Fix target a. The only setup addresses in the varying part of the paired character, besides the first 32 entries and the D1 observations, are
$$
 J=64a+\{12,13,26,43,\ldots,52\},\qquad W=64a+[43,47).
$$
Choose before U a complete live label in rows 66–108 so that its containing row r satisfies $\{2r,2r+1\}\cap J=\varnothing$. The [count](single_count.log) permits at least 783 labels per target before removing inactive ones. Write $D_1$ for the full ordinary opening product, with reduction in $R=F[X]/(X^{256}+1)$. All its reads are below 220.

### A nonzero coefficient outside the protected addresses

Suppose some $c_j\ne0$ for $j\in H$ outside $J\cup[0,32)$. For rank on W, change the four entries freely and compensate the one equation at j. This initial change can affect the two D1 products. After imposing them its cost on W is at most 1,022, fixed before observing the products.

For uniformity of the difference use a separate change. At addresses $2r,2r+1$ take $s v,t v$ as above with arbitrary big v. This fixes $S_1$ and all other D1 contributions at every point. Write
$$
 \tau(u)=(s u_0+t u_2,\ s u_1+t u_3),\qquad u\in K .
$$
It is a rank-two F-linear projection. We make the vector $(\tau(E_1[r,j]))_{j<128}$ injective in y for every retained $S_1,\rho$.

In the first slot of the chosen label subtract lane zero from 1–7 and lane eight from 9–15. The fourteen columns so obtained are independent except at cost below $2^{-344}$ by the [same grid count](../freeprefix/opening.md#the-source-of-uniform-differences), now fixing both reference columns. Select this slot by the eight Boolean variables and choose the high lane bit x in K so that
$$
 u\longmapsto (\tau((1-x)u),\tau(xu))
$$
is invertible. Indeed identify the F-dual of K with K by multiplying a fixed nonzero form. If L is the two-dimensional span of the two forms defining $\tau$, we need $L+xL$ to span the dual. Nonzero bad x are among ratios of two nonzero elements of L. Simultaneous scaling by $F^*$ gives at most $(q^2-1)^2/(q-1)$ such ratios, fewer than $Q-1$, $Q=q^4$.

At this specialization the seven nonreference K weights of y give a linear part of rank 28 over F. Independence of the fourteen columns recovers the two projections for each weight, and the displayed map recovers the weight. Therefore a minor of size 28 is nonzero with total degree at most $28\cdot9$ in the 36 base coordinates of $\rho$. Exclude its zeros at cost at most $252/q$. As in the earlier proof these tests precede y and its independent copy z. For different y and z, the projected opening arrays now differ. By radix recomposition, at least one of the eight differences of combined digit chunks with coefficients s,t is nonzero in R. It need only be nonzero in **one** factor. Varying the corresponding chunk of v makes that projection of the reduced D1 difference uniform in a field of size $q^{128}$.

The $9^{1022}$ possible patterns on W determine at most as many projected differences. The [cancellation count](../freeprefix/opening.md#counting-the-remaining-bit-patterns) therefore gives a squared bias at most $Q^{-3}+9^{1022}/q^{128}<2^{-340}$.

### All remaining coefficients zero

If c vanishes off $J\cup[0,32)$, both entries at the selected opening row are freely available. Use the [two-entry proof](../freeprefix/opening.md#the-source-of-uniform-differences) with a full uniform difference. Its seven lane differences are included in the fourteen tested above. Its smaller point cost $63/Q$ fits the same allowance.

On W the constraint and two D1 products cost at most $d=2048+1022=3070$. At two active signs the pivot count is $3^d$. For one sign the annihilator in that sign has dimension at most $d/2$. In fact all constraints are whole ordinary products of 256-wide chunks, including the eight scalar relations between corresponding chunks of the four W entries. In the kernel of projection to the chosen sign each 128-cell is divisible by the corresponding degree-64 factor. Divide in every cell, retaining the lower 64 coefficients and setting the others to zero. Multiplication back gives the original 256-chunk as an ordinary polynomial without wrap, so every zero constraint still vanishes after division. The projection is injective on those quotients. Thus on the permissible subspace its rank is at least half the dimension, proving the stated dual bound by subtraction from 4,096. See [HalvedComponent](../pool/modules/HalvedComponent.lean). The one-sign count is at most $9^{d/2}=3^d$. This gives squared bias $Q^{-3}+3^{3070}/q^{256}<2^{-340}$.

In each branch use one decision for all characters at the target. The projection chosen for the uniform difference in the first branch may depend on the fixed opening data and the two points. It is chosen before observing either product. Each point test uses only the observation data through $S_1$ and $\rho$, so the exclusions can be shared over targets by intersection and charged at most ten times.
