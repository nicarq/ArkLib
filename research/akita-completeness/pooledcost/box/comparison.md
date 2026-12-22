# Block 29 on one setup tape

Assume [the two full row ranks](README.md). Use one unselected proposal at L0 and L1. Fix the setup-independent inputs through the passing L0 proposal, leaving the [L0 Stage 2 sumcheck point](../../independent/sources/akita-prover/src/protocol/prove/fold/sumcheck.rs#L597) fresh. It supplies the [next opening point](../../independent/sources/akita-prover/src/protocol/prove/suffix.rs#L552). Let U be the original uniform setup, with identical values at reused addresses. Use $F,K,Q$ as in [the nine-coordinate comparison](cubes.md). This argument is for each fixed target $0\le a<10$ and each nonconstant character $\chi$ of its 128-word image in block 29.

## The part depending on both draws

Let m be the 110 fresh L1 masks and $(\rho,y)$ the independent uniform L1 partial-opening point, split as in [the physical count](cubes.md). The three coordinates y are the three highest bits of the slot. For fixed U and $\rho$ the character factors as
$$
 A(m)D(y)C(m,y),\qquad |A|=|D|=|C|=1.                       \tag{1}
$$
Only C uses the consistency quotient Q1. Indeed by [the S2 assembly](../../moving/history.hpp#L155), block 29 contains the end of the T1 digits, Q1, the mask-response quotient, four ordinary product quotients on the T1 digits, the quotient on the partial-opening digits, two chains and padding. T1 and its four products are fixed. The response quotient needs m alone. Compute that ordinary product from the integer response reduced in F even when it does not fit its proposed digit width. The opening quotient needs y alone. The two [binary chains](../../moving/history.hpp#L74) are concatenated, each using only its own previous reductions. [Packing](../../law/prefix.hpp#L32) and the [output map](../../law/response.hpp#L4) are linear. This defines (1) everywhere and agrees with the actual output on passage. We may discard L1 stops on the nonnegative price before using this extension.

For $0\le j<128$ write $E_{r,i}(\rho,y)$ for the K entries in the [partial opening](../../moving/points.hpp#L87), where r is the row and i the coordinate. See [the two models of the opening](../../selectors/openings.md#constructing-e0-e1-and-e2). The [consistency calculation](../../moving/history.hpp#L40) uses the high part of the ordinary product, without a negacyclic wrap. In K notation it gives
$$
 V_j(m,y)=\sum_r\sum_{i=0}^{127}m_{r,128+j-i} E_{r,i}(\rho,y),
                                                               \tag{2}
$$
with missing entries of m set to zero. The last two $V_j$ vanish since 126 is the last possible mask position. All 512 base-field entries, including the zeros, use eight radix-sixteen digits each. They occupy small positions $[192,224)$ of the block, on big target addresses $64a+[12,14)$. Thus $C(m,y)$ is the character contribution of just these digits applied to these two big setup entries.

## The restriction before averaging

Restrict the original measure by three indicators. Denote their product by I.

1. The B0 linear map below must be onto. Failure has probability below $2^{-190}$. The test is a function of $T_0$ at fixed earlier coins.
2. Require every coordinate of y outside $\{0,1\}$. Failure costs at most $6/Q<2^{-120}$. For the remaining calculation take y uniform on this restricted set, omitting the factor of at most one.
3. Require the product bound (1) of [the common-coordinate calculation](cubes.md) for the erasures defined below. For each fixed U their choice precedes the independent $\rho$, so the omitted probability is below $2^{-20}$. This test depends on U and $\rho$, independently of m and y.

These costs apply on the clipped price. We claim
$$
 \left|\mathbb E[I\,\chi(\mathrm{image})]\right|\le 2^{-90}.     \tag{3}
$$
Let n and z denote independent copies of m and the restricted y. At fixed U and $\rho$ put
$$
 B(U,\rho)=\mathbb E_{m,n,y,z}
 C(m,y)\overline{C(m,z)}\overline{C(n,y)}C(n,z).
$$
This is nonnegative, being the mean over $y,z$ of the squared absolute average over m. Apply Cauchy first to remove $A(m)$ in (1), then to remove $D(y)\overline{D(z)}$ from the resulting average over $y,z$. The fourth power is at most B by [PointBox.fourth](../pool/modules/PointBox.lean) with the two probability laws and unit factors of (1). Jensen on U and $\rho$ therefore bounds the fourth power in (3) by the mean of B restricted by the first and third indicators. This order removes everything except the four Q1 contributions before any change to the setup observations.

## Replacing B0 after the two applications of Cauchy

Use [the B0 rank proof](../strips/repair.md#dimensions-available-for-b0) with the first 32 big addresses and the two big target addresses protected. Preserve $T_0$, A0 and D0. The projected dimensions sum to at least $s=2(1408-34)-2048=700$ before the $d=2047+511=2558$ scalar observations. Now refine just the count at maximum Hankel rank one.

If the nonzero functionals in the eight bands are multiples of evaluation at a common point, including infinity, there are at most $(q+1)q^8$ choices. Their formal digit rank is at least $4s-d=242$. Otherwise two different evaluations occur, by [the rank-one description](../centered/repair.md#replacing-b0-in-a-single-marginal). Their digit variables come from distinct bands. The two independent evaluation directions per chunk give rank at least $8s-d$ by [the two-direction count](../openings/projection.md#the-linear-space-before-the-ordinary-measurements). Use $2q^{16}$ choices here. At maximum Hankel rank $r\ge2$ keep the usual rank $4rs-d$ and count $2q^{16r}$. The [pivot estimate on native digits](../strips/repair.md#counting-actual-digit-solutions) gives total failure at most
$$
 2(q+1)q^8 4^{d-4s}+4q^{16}4^{d-8s}
       +4\sum_{r\ge2} q^{16r}4^{d-4rs}<2^{-190}.
$$

On success substitute independent uniform B0 products. Indeed all observations needed for C and the erasure choices are preserved. The [S1 suffix](../residues/translation.md#linear-measurements-from-the-suffix) uses the fixed L0 consistency output, A0, B0 and D0, followed by two binary chains using just the first 32 addresses. In particular T1 and the ordinary response quotient need no preservation. After substitution discard the first indicator on the **nonnegative** B, retaining the third. Now U has its original law and B0 is an independent uniform vector. The erasure test is recomputed with these substituted values.

## Affine observations and erasures

Fix B0 in this comparison. Observe A0 and D0 and both stages of both binary chains, in order. These observations cost at most
$$
 c=2047+511+2(255+127)=3322
$$
scalars. Each is linear in U once its multipliers have been specified by earlier answers. There is no observation of all the protected setup entries in this step. Freeze all native $T_0$ words outside the complete groups in rows 66 through 108. Thus S1 is fixed except for the eleven digits of the retained words. Before the c observations the native words were jointly uniform by full row ranks. On each resulting affine fiber the retained list therefore has codimension at most c in its full word space.

Choose the [two pivot sets](../residues/translation.md#eliminating-the-affine-conditions) in a fixed order for this affine space. These choices can also be made on the original data using the same linear parts and treating B0 as a supplied value. Erase the factors of the at most $2c$ selected words. Their locations are known from the observations before $\rho,m,n,y,z$. The third indicator is now constant on this fiber for fixed $\rho$.

For any additive tilt on U the [tilt inequality](../pool/modules/TiltPivots.lean) bounds the absolute average of a product of digit phases by the independent one-word bounds off the erased list. First average within each native-word fiber to remove tape directions. This gives either zero or an affine tilt on the retained words. The estimate then holds uniformly in that tilt. We use at most ten factors per erased word, so the sum of the erasure counts over all the tables is at most 66,440.

## Expanding the four consistency equations

Write $V=(V(m,y),V(m,z),V(n,y),V(n,z))$, using 126 entries of K in each. Its range is contained in $K^{504}$. At fixed $m,n,y,z,\rho$ expand the equality to a guessed $v\in K^{504}$ using frequencies $\lambda=(\lambda_1,\ldots,\lambda_4)$ in the same space. Identify additive characters with K by the nonzero form $\tau$ of [the cube calculation](cubes.md). Explicitly the product inside B is
$$
 \frac{1}{Q^{504}}\sum_v\sum_\lambda
 H(U,v)\exp\left(\frac{2\pi\mathrm i}{q}
             \tau\left(\sum_{b=1}^4\sum_{j=0}^{125}
                           \lambda_{b,j}(V_{b,j}-v_{b,j})\right)\right).
$$
Here $H(U,v)$ is the signed product of the four C characters at the guessed digits. For each v it is a linear character of U. The normalization pays the sum over v when the bounds below are uniform in v.

First take together all terms with $\lambda_{b,j}=0$ for $j<10$ in every array. By orthogonality this replaces the first ten K entries per array by independent uniforms while leaving the higher entries at their true values. Average just those ten entries of the first array. Their contribution separates multiplicatively, since distinct raw scalars are encoded separately before linear packing. Write its average as $F(U)$. Under **unconditional** U,
$$
 \mathbb E|F(U)|\le(\mathbb E|F(U)|^2)^{1/2}=q^{-20}.
$$
Indeed distinct draws among the $q^{40}$ possibilities give distinct digit strings by recomposition, and the packed difference contains a nonzero small entry with coefficients of magnitude at most 30. This is a unit by [shortness](../centered/rows.md#physical-rows). Orthogonality on its setup entry cancels the pair for any fixed nonconstant image character. Take the absolute value before discarding all restrictions for this term. The higher entries, other three arrays and all the observations can depend on U.

Before expanding, charge the cases $y=z$ and failure of either [mask estimate](masks.md) by their probabilities, using modulus one. Their sum is at most
$$
 (Q-2)^{-3}+2^{-367}+2^{-380}.
$$
They depend only on the two varying points and the masks, so they do not affect the affine calculation. The low-frequency replacement above is used only on the complementary cases.

## The remaining sum

For $0\le u<8$ write $w_u,w'_u$ for the interpolation weights at u on y and z. All weights are nonzero. Pair the eight indices by flipping a coordinate where y and z differ. In each pair the ratios $w_u/w'_u$ differ, because the two elementary weights are $1-y_i,y_i$ and $1-z_i,z_i$ there.

Use the row polynomials f and g of [the mask calculation](masks.md) and set
$$
 L_u=w_u\lambda_1+w'_u\lambda_2,\qquad
 N_u=w_u\lambda_3+w'_u\lambda_4
$$
with the frequencies in increasing degree order. In (2) the coefficient on opening entry i for a single column of frequencies is the coefficient of $x^{i-2}$ in the corresponding reversed mask times that column, zero at negative indices. For $t=16j+k<112$, the two adjacent digits for layer j use opening entries t and $t+16$. Thus the nonwrapping difference at the low nine-bit position $(h,i)$ of [the table](cubes.md) is exactly
$$
 \tau\big(\beta_{h,i} D_{r,t}(L_u,N_u)\big).
$$
Here i denotes the offset within the group of sixteen and h the lower part of the slot. This is the origin of $[x^{t+14}](1-8x^{16})$ in (1) of the mask calculation. The arbitrary tilt from H drops out of the adjacent digit differences.

Let $N(\lambda)$ count the nonzero entries D of all these tables. The bound on the retained fibers at this frequency is at most
$$
 2^{-9.1 N(\lambda)+.061\cdot66440}.
$$
For any remaining $\lambda$ some coefficient at index below 10 is nonzero. Within each pair of outer indices at least one projected pair $L_u,N_u$ retains an early coefficient by invertibility. The distance bound therefore gives $N(\lambda)\ge4\cdot740=2960$. Keep three bits of the exponent per nonzero entry for the sum. [AdaptiveCount.erasures](../pool/modules/AdaptiveCount.lean) uses the count and the deletion ceiling to give a remaining factor at most $2^{-14003}$.

Combine the four disjoint pairs of outer indices with eleven disjoint pairs of rows furnished by [the rank estimate](masks.md#eleven-disjoint-row-pairs). This gives 44 disjoint sets of entries. In each set the map on $\lambda$ has rank at least $2\cdot199=398$ over K, since the mixing of the two outer indices is invertible and each individual map has rank at least 199. Select 398 independent coordinates per set. Drop all other factors. Hölder with exponent 44 on counting measure bounds the sum over all frequencies by the largest of the 44 sums of powers. For one set the 398 coordinates take every value exactly $Q^{504-398}$ times. Thus the remaining contribution, with the preceding factor, is at most
$$
 2^{-14003}Q^{106}(1+(Q-1)2^{-132})^{398}<2^{-380}.
$$
The enlarged sum here includes frequencies with no early coefficient only **after** extracting the distance factor for those with an early coefficient.

Combining the four costs and the collision gives
$$
 \left|\mathbb E[I\,\chi(\mathrm{image})]\right|^4
 \le q^{-20}+(Q-2)^{-3}+2^{-367}+2^{-380}+2^{-380}<2^{-360}.
$$
This proves (3). See [rows.py](rows.py) for the exact arithmetic. The [price](README.md#repricing-all-300-images) uses this estimate only on the unselected measure. It accounts for the three earlier exclusions separately.
