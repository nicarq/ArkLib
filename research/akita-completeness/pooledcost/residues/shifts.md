# Eight residue classes of one response

Fix the root, ordinary query, setup-independent early data and the unselected masks. Use the [shared setup](../../historymass/README.md#experiment) and the [unchanged response layout](../centered/rows.md#physical-rows). The base field F has order $q=2^{32}-99$ and $R_n=F[X]/(X^n+1)$. The native groups feeding one response block b touch 128 labels. Denote the sum of the two row deficits of these labels by $\delta_b$. The complete raw observations of these **128** products have rank $128\cdot2048-1024\delta_b$. Each label means a row of the fixed root matrix M, including a row of zeros. No column deletion condition is used.

## Observations on a single class

For $r=0,\ldots,7$ let $D_r$ be the logical positions congruent to r modulo eight in each 2,048-word polynomial. The radix-eight layer and group origins are multiples of eight. So are the strides of all the L1 masks. Each class can therefore be computed from its corresponding native words and the other inputs in that class.

Identify a linear functional on a big tape entry with a polynomial using the **last coefficient** of its product with that entry. Let $V_r$ be the span of all observation functionals on class r of the 128 full products. In this convention a coefficient at index k has functional $X^{2047-k}$. Hence $V_r=X^{-r}V_0$ and $X^8 V_0=V_0$. Let Z be the dual space on the 64 big addresses for one target row a, and $z=\dim(V_0\cap Z)$. The eight intersections have equal dimensions. The map adding them has kernel dimension at most $1024\delta_b$, since representatives in the native observations can be chosen by linear sections and different classes use disjoint coordinates. Thus
$$
 8z\le131072+1024\delta_b.                                      \tag{1}
$$
This enlargement to full products is used only to count dimensions.

Test a nonconstant character on the 128 words of the actual output. Write its functional as the last coefficient after multiplication by $\lambda\in R_{128}$. For a fixed logical source this gives a functional on the big tape. Its small multiplier is $\lambda\,\mathrm{pack}(s)$ on each consecutive small entry of source s. A last-coefficient pairing just reverses the order of coefficients, since no wrapped term reaches the last coefficient of the product. Thus its representation on a big entry concatenates the sixteen small multipliers in reverse **chunk** order. There is no reversal inside a multiplier and no assumption that the two negacyclic shifts agree across a chunk boundary.

Let $W_r\subset Z$ be the space of these functionals for logical sources supported on $D_r$. Set $E_r=V_r\cap W_r$ and $e_r=\dim E_r$. The objective is a small $e_r$ for **some** r. We choose r separately for each tested character and target row.

## A change of variables on the 128 words

For $0\le r<8$ use
$$
 h_r(X)=X^r\begin{cases}
 1+(r+1)X^8 & r<4,\\
 1 & r\ge4.
 \end{cases}
$$
Write P for [packing at width 128](../../law/prefix.hpp#L32). First compute in the small ring. On the standard basis send $u_i$ to $h_{i\bmod8}(X)P(u_i)$. The determinant is 211979251 in F. At $X^{64}=\sigma$ with $\sigma^2=-1$, the column for $i+64$ is $\sigma$ times the column for i, $0\le i<64$. The determinants on the first 64 projected columns are 2266277933 and 2028737378. This calculation uses only [integer elimination](shift.py), with the [additional check](shift.log) that the product is the full determinant. Dropping the four extra terms gives rank 108. Giving them all weight one gives rank 126.

The column identities also hold without the factors $h_r$. Indeed P interchanges each pair of half-offset basis vectors in the same way as multiplication by $X^{64}$, as follows directly from the two sum and difference coordinates. For a character active on both small components, multiplication by $\lambda$ is invertible. On just one active component $\sigma$ it is invertible there and zero on the other. Hence the rank per class per small entry, before applying the filters, is respectively 16 or 8. In the second case a coefficient vector for the phase on the logical source has the ratio $\sigma$ between coordinates i and $i+64$.

## The actual big shifts

Apply the filters to **big** polynomials in each of the 64 addresses of Z. First suppose both small components are active. Define the linear map on the eight source classes by
$$
 (w_0,\ldots,w_7)\longmapsto\sum_r h_r(X)w_r,\qquad w_r\in W_r.
$$
On each big address represent the ring as $H[X]/(X^{128}-Y)$ where $H=F[Y]/(Y^{16}+1)$. The 16 chunks are the coefficients of $1,Y,\ldots,Y^{15}$. The domain is free over H on the 128 columns $\lambda P(u_i)$, computed **first at width 128**. These are basis vectors for the respective summands, repeated independently across chunks. The filter map is a square polynomial matrix evaluated in H. Only its first eleven rows can contain Y, to degree at most one, since all shifts are between zero and eleven. Its determinant has degree at most eleven. At $Y=-1$ it is nonzero by the small calculation followed by common invertible multiplication by $\lambda$.

The two irreducible factors of $Y^{16}+1$ have degree eight. This follows by taking the order of q modulo 32 for a primitive 32nd root. At most one factor divides the determinant and its exponent is at most one. Rank loss over that field is at most one. For instance, use a maximal minor invertible in the localization at the factor, eliminate its rows and columns, and observe that every entry of the remaining square is divisible by the factor. Its determinant contains the factor at least as many times as the width of that square. Thus the F-kernel costs at most eight dimensions per address.

Each $h_r E_r$ lies in $V_0\cap Z$. Rank-nullity on the restriction to the eight intersections now gives
$$
 \sum_r e_r\le z+512,\qquad
 \min_r e_r\le2112+16\delta_b.                               \tag{2}
$$

## Using both halves for a single component

Now $\sigma$ is the only active component. On each small entry write the multiplier as $(1-\sigma X^{64})p(X)$ with $\deg p<64$, by vanishing at $X^{64}=-\sigma$. At $X^{64}=\sigma$ its projection is $2p$. Use $H'=F[Z']/((Z')^{32}+1)$ and $X^{64}=Z'$ on one big address. Consider two independent copies of the eight spaces and send
$$
 (w,w')\longmapsto \sum_r h_r(X)(w_r+X^{64}w'_r).
$$
The common factor $1-\sigma Z'$ is a unit in $H'$, since its root has order four. The even powers of $Z'$ encode the small chunks of w and the odd powers encode those of $w'$ after extracting this factor. Thus we now have a square matrix on 64 columns over $H'$. Take the small multipliers belonging to $u_0,\ldots,u_{63}$ before extracting the common factor. They span the corresponding eight summands, as seen by the projection calculation. After extraction the determinant again has degree at most eleven and is nonzero at $Z'=\sigma$, by the projected determinant and the common active multiplier divided by two. Both irreducible factors of $(Z')^{32}+1$ have degree sixteen since q has order sixteen modulo 64. This time the map is injective on the whole doubled domain.

Since $X^{64}V_0=V_0$, both copies of the restricted map land in $V_0\cap Z$. Consequently
$$
 2\sum_r e_r\le z,\qquad
 \min_r e_r\le1024+8\delta_b.                               \tag{3}
$$
The dimension comparison and the passage from (1) to (2) and (3) are [ResidueRank.combine, two and one](../pool/modules/ResidueRank.lean). The filters act only in this proof. No coefficients are added to the setup or transmitted.
