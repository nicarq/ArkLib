# Charging entire labels before individual words

Use the original setup, [digit order](../centered/rows.md#physical-rows) and [translated comparison](../residues/translation.md) for one nonconstant character of one image in response block b. Write $\delta$ for the sum of the two deficits on the 128 touched labels, $q=2^{32}-99$ and $F=\mathbb F_q$. Take any one of the eight classes r of positions modulo eight. Use **all words** of all 128 products for this argument, including untouched groups. In the phase their missing digits have coefficient zero.

We will lose at most $8\delta$ entire labels, the **same labels for all r**, and at most $2d$ other words per class. Here d is the [number of extra scalar observations](../residues/translation.md#linear-measurements-from-the-suffix). These counts apply separately to each character. They do not condition the actual experiment on the values of any unselected masks.

## The conditional linear equations

Write $T_D$ for the words at positions $8i+r$ and $T_C$ for the rest. First consider only the equations on $T_D$ given $T_C$. The direction space is the set of elements of the image of the 128 rows of M supported in D. This follows by taking differences on a nonempty affine fiber. In particular its codimension on D is at most $1024\delta$, the codimension before restriction. The law is uniform on each such affine fiber.

This direction space is invariant under simultaneous negacyclic shift by eight. Identify the 256 words per label with one entry of $F[Y]/(Y^{256}+1)$ by $Y=X^8$. The space is a submodule. Its description in these coordinates is identical for every r, since shifting the class zero by r is a bijection preserving the image. Use the two factors $Y^{128}=\pm\sigma$ with $\sigma^2=-1$. Each is a field of degree 128, since the order of q modulo 512 is 128. The submodule splits by the two idempotents. Thus over the two fields its equations have matrices $A_+,A_-$ with full row ranks $k_+,k_-$ and
$$
 k=k_++k_-\le8\delta.
$$
Indeed one field equation costs 128 base scalars. The two fields can both be viewed in an algebraic closure for the rank arguments below. We use their native scalar bases for the actual equations.

## A selection on the two signs

For a subset S of labels let $r(S)$ sum the ranks of the two column restrictions to S. When some S satisfies $|S^c|+r(S)<k$, freeze the values of the entire labels outside S in the conditional average. This uses a disintegration of the actual affine law. The frozen factors have modulus at most one and the remaining equations simply restrict their columns. Restart on S with redundant rows dropped and k replaced by $r(S)$. The number of frozen labels plus the new k is at most the old k. No choices in this recursion use the values observed or the class r.

When the recursion stops, write N for the remaining label count. There are disjoint column bases for the two signs. Indeed form one candidate set per label consisting of its two columns in distinct summands of dimensions $k_+,k_-$, together with the same $N-k$ dummy unit vectors in a third summand. Here $N\ge k$ by the empty-set test. For any nonempty S the union has rank $r(S)+N-k\ge|S|$. By [independent representatives](../openings/pivots.md#choosing-the-columns) one can select an independent list of length N. It must use exactly $k_+$ columns of the first sign and $k_-$ of the second. Mark the k labels used for these columns. Together with the frozen labels there are at most $8\delta$ marked or frozen labels.

## Two complementary choices of words

Pass to scalar equations over F. In each marked label pair its words at positions i and $128+i$ in the class for $0\le i<128$. Their two columns are of the form
$$
 (u,v),\qquad (\sigma u,-\sigma v)
$$
by the two field projections. The vectors u and v include the factor $Y^i$ in their respective fields. Over all pairs there are exactly $128k$ choices to make. There is a nonsingular square matrix made by selecting one of the two columns of every pair. To see this, first replace the choices by $(u,0)$ on the labels assigned to the first sign and $(0,v)$ on the others. These columns form a basis, since the chosen field columns are bases and the 128 consecutive powers are scalar bases. Each replaced column is a linear combination of the original pair, so multilinearity of the determinant proves the claim. The complementary choice also gives a basis, by changing sign on the second summand and rescaling the columns. This includes the empty case.

Finally include the d additional observations. On a first-list fiber, hold the second list and $T_C$ fixed inside the translated correlation. These are precisely the affine observations of [the original argument](../residues/translation.md#translating-one-source-class). The equations on $T_D$ are the previous equations with at most d independent scalar equations added. Indeed fixing the lists cuts the setup fiber by codimension at most d for their actual linear parts, and the dimension loss cannot increase under projection. This reasoning applies also after freezing the labels chosen above.

The $256k$ columns on the marked labels are independent in the [doubled column matrix](../openings/pivots.md#two-sets-of-pivots-with-limits-per-group), by the partition into the two scalar bases. They remain independent after adding the observation rows. Extend to a doubled basis with at most $2d$ more columns, since its rank is at most $2(128k+d)$. The [two pivot sets and the Fourier inequality](../residues/translation.md#eliminating-the-affine-conditions) therefore leave all other word factors available, with arbitrary linear tilts. The two sets may repartition the marked columns. Only their union matters. The additional choices may depend on the class and the linear parts fixed by the first list. They are independent of the translation and second-list answers.

This replaces the earlier scalar count of $2(1024\delta+d)$ erased words by the same or smaller number with a constraint on their locations. The spatial constraint is used in [the projection estimate](projections.md).
