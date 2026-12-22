# Which label can be removed

Use the [affine row comparison](../affine/rows.md), with the same unselected earlier masks, substitutions, complete slots, fixed first-list fiber and one output character active on both components. Write $\delta$ for the local deficit on the 128 labels in this block and $\Delta$ for the global deficit. Assume $\Delta\le10$. The [B0 bounds](opening.md) suffice throughout. We need the following two extra estimates, each for **every** target of the indicated block.

| Block | $\delta$ | Complete slots | Dimension $g$ | Weight $w$ | Bias at most |
|---:|---:|---:|---:|---:|---:|
| 6 | 9 | 21 | 3041 | 832 | $2^{-55}$ |
| 8 | 10 | 21 | 2800 | 608 | $2^{-50}$ |

The full table in [subset.log](subset.log) also uses the previous affine estimates. Those proofs apply unchanged at larger deficits whenever their dimension and price checks pass. We only use this for $\delta\le10$. Two images in block 6 or 9 when its own deficit is ten are instead paid for through the other images in their columns.

## Average the available dimensions

Let $L=\{0,\ldots,20\}$ number the complete slots from the left. For each of the eight residue classes r take the original translation space, writing $\Gamma_r$ for its image in slot coordinates. Let $b_r(I)$ be its projected dimension on $I\subseteq L$ and write $\bar b$ for the average over r. We have
$$
 \bar b(I)\ge g-224|L\setminus I|.                                  \tag{1}
$$
For block 8 this is [the projection inequality](../lanes/projections.md#averaging-a-dimension-over-the-eight-classes), with $a=304$. For block 6 apply [the boundary argument](../affine/boundary.md) with the following modification.

Write $d_0=|L\setminus I|$ and $t=64-d_0$. Inside the target addresses impose the $d_0$ triple relations of [the projection argument](../lanes/projections.md#averaging-a-dimension-over-the-eight-classes). Write Z' for this subspace. Each relation has coefficients $1,16,256$ on three separate big addresses, so Z' is t big entries and commutes with every common shift. Set $z'=\dim(V_0\cap Z')\le256t+128\delta$. The equations costing dimension on I lift to $(V_r+A_r)\cap W_r\cap Z'$ by the same annihilator argument. After the eight boundary filters their sums lie in
$$
 (V_0+H+L_{\rm low})\cap Z'.
$$
The low-degree space $L_{\rm low}$ has support in degrees 0 through 10. On projecting away from Z', including the $d_0$ triple combinations in this projection, the image of $V_0$ has dimension at most $32768-z'$ and is invariant under shifts by 8. Its low-degree part has dimension at most $\lfloor(32768-z')/128\rfloor$ by disjoint shifts by 16. The remaining low-degree space on Z' costs $11t$ and H costs 320. The filters on Z' are the direct sum of t copies of the same square map after eliminating one address per triple. Its cokernel is covered by those $11t$ low coefficients by [BoundaryShift.cokernel and absorb](../pool/modules/BoundaryShift.lean). Thus the sum of the eight obstructions is at most
$$
 z'+11t+\lfloor(32768-z')/128\rfloor+320 .
$$
This is nondecreasing in $z'$. Subtract from $8\cdot256(21-d_0)$. [subset.py](subset.py) checks (1) for both blocks and all 22 sizes.

## What the native equations cost

For each nonempty S of the 44 rows and $i\in S$, use the marginal equations of [the affine proof](../affine/rows.md#geometry-and-conditioning). Write $k_i$ for the increment on row i in the native rank K, in units of 128 field coordinates. Write $d_{ir}$ for the increment in additional scalar rank $D_r$ on the same row and residue class r. We have $K(\text{all})\le8\delta$ and $D_r(\text{all})\le d$, with $d=2047,638$ in blocks 6,8 respectively. All are monotone. Indeed the additional equation spaces modulo the native ones inject on enlarging the row set. K and the native column supports are common to all r, since the modules on the eight classes are identified by shifting, [as in the label calculation](../lanes/labels.md#the-conditional-linear-equations). This identification passes to marginal equations and to their restrictions to one row. The scalar observations may differ between classes.

Partition the marginal law into cosets of the direct sum of variations on individual rows. In each row take the same parallelogram calculation as in [the affine proof](../affine/rows.md#a-fourth-power-removes-the-tilt). For a nonzero difference of masks the formal equations on ten-dimensional word spaces have rank at least $b_r(L)-32h_i$ before eliminating any pivots. Here $h_i$ is the number of groups in the row with all eleven layers present. A word seen in j layers costs at most $\min(j,10)$ dimensions to eliminate. This restricts to equations **vanishing on the pivot variables**. Merely projecting general equations onto the other variables could leave terms involving those pivots.

Each row has one full label on the eleven slots $I_a=[a,a+10]$, and partial labels at its ends, counting also any with only incomplete slots. Each start $0\le a\le10$ occurs on four rows. Define $u_a$ as follows. On a partial label one can choose the first or the last 128 of the 256 words in the residue class. Sum $\min(j,10)$ on each choice and take the smaller sum. Use the largest such value among the partial labels in this row, zero for an absent contribution. The array by start is
$$
 (1056,832,608,352,128,0,128,352,608,832,1056).
$$
[The enumeration](subset.py) checks the complete-slot layers and the multiplicities. A label touching only incomplete slots contributes zero to this calculation.

We will choose S with $k_i\le2$ for all its rows. The following rules apply on each row and in each class before extending any pivot set to include the $d_{ir}$ additional scalar equations.

* For $k_i=0$ all native words are free. For $k_i=1$ use any scalar column basis at cost at most 1280.
* For $k_i=2$ with some nonzero column on a partial label choose its cheaper half first. Those 128 columns are independent by projection to one nonzero field column. They are 128 consecutive powers of Y multiplied by a nonzero vector in that field, as in [the two-sign basis argument](../lanes/labels.md#two-complementary-choices-of-words). Extend to a basis of the 256 scalar equations with 128 other columns. This costs at most $1280+u_a$. The other columns need no support restriction.
* Otherwise, when $k_i=2$, all 256 independent scalar equations are supported on the one full label. Its 256 words are constant on each row coset and their signed parallelogram sums are zero. Here we **can** project away that label. After projection the rank is at least $b_r(L\setminus I_a)-32(h_i-8)$. Indeed the mask transpose is invertible separately on each slot, and only the other complete groups can have geometric strings in the kernel. Relative to $g-32h_i$ the mean loss is at most $H_a=g-\bar b(L\setminus I_a)-256$.

In each case the extra equations cost at most $10d_{ir}$ by extending the scalar basis. This uses [AffineMaskRows.eliminate](../pool/modules/AffineMaskRows.lean). The native equations are included among the final equations. A basis on their rows stays independent on including extra rows. In the fixed-label case first remove the constant words, leaving at most $d_{ir}$ pivots.

## Total charge over the starts

Put
$$
 v_a=\max(1280-w,1280+u_a-2w),\qquad e_a=\max(v_a,H_a-2w).
$$
The native loss in the mean rank is at most $wk_i+e_a$ whenever $k_i\le2$. This includes the zero case since $w\le1280$. The arithmetic for the three cases is [OverlapRows.charge](../pool/modules/OverlapRows.lean) after scaling by eight.

For any t distinct starts the sum of their $H_a$ is at most
$$
 F(t)=(224-r)C(q,t)+rC(q+1,t)-256t,\qquad g=224q+r,\quad 0\le r<224.
$$
Here C is the [chain count](../lanes/projections.md#the-cost-of-deleted-intervals). To see this, apply (1) and [the ordered projection increments](../lanes/projections.md#from-projections-to-a-list-of-weights) to the t **complements** of the intervals. Order positions by decreasing multiplicity in the complements. Fill g units from the end at 224 per position. The sum of projected dimensions on these complements averaged over r is at least the sum of weights on them. Thus the removed weight is bounded by the sum on the t intervals. The counts on q and $q+1$ positions are bounded by [WindowChains.count](../pool/modules/WindowChains.lean), giving the formula. This step uses only the fixed full-label projections.

For t the number of starts where the second term in $e_a$ wins, write $V(t)$ for the sum of the largest $11-t$ of the $v_a$. The eleven starts therefore cost at most $\max_{0\le t\le11}(F(t)-2wt+V(t))$. Multiply by four to cover all rows. The two upper bounds are 22660 and 38720.


## Choosing one subset for all eight classes

Use $\bar D=\sum_rD_r/8$. For desired exponent b and size n use the integer [required rank](../affine/rows.md#recombining-rows) $R(n)$, including the excluded small sizes. Set
$$
 C(S)=wK(S)+10\bar D(S)+\sum_{i\in S}[32(h_i-14)+e_{a(i)}],
 \qquad P_n=\min(2w+1280,(g-448-R(n))_+).
$$
Multiply by eight to make all costs integral. The total group correction before scaling is 512 in each block. The two checks on the unscaled numbers are

| Block | $\sum_{n=1}^{44} P_n$ | Upper bound on $C(\mathrm{all})$ | Difference |
|---:|---:|---:|---:|
| 6 | 103995 | 103546 | 449 |
| 8 | 95241 | 94252 | 989 |

[OverlapRows.totals, threshold and select](../pool/modules/OverlapRows.lean) give a nonempty S with every row increment below $P_{|S|}$. In particular $k_i\ge3$ is impossible, since $3w+e_a\ge2w+1280$. The rank remaining after eliminating pivots, averaged over the eight classes, is at least $R(|S|)$ on every row with unequal masks. The proof uses the previous interpolated carry gain multiplied by 8,000. Its integer threshold is $32000b+8$ before multiplying by eight for the classes.

For clarity, fix the first-list fiber and choose this S **before** the mask pair. In the Cauchy bound on the pair correlation, each class gives an upper bound for the same squared absolute correlation. Use the geometric mean of these eight bounds. On each class the [carry and Hölder estimate](../affine/rows.md#recombining-rows) applies with exactly the same S. Since its exponents are linear in the remaining ranks, this replaces them by their means. Take the square root and average over the mask pairs with equality probability $2^{-129}$ per row as before. This gives the displayed bias estimates. The estimates use no independence among the eight comparisons.

The modules verify the dimension and price implications with the indicated inputs. Identifying the actual constant labels, the averaged projections, the moment comparison and the layout calculations requires the written argument and executable checks.
