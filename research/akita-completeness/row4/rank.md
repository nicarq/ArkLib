# Row 4 on the shared tape

[Statement](argument.md) · [layout check](address.py) · [concentration](concentration.md)

## What the row reads

Use the [fixed family](../placement/argument.md#honest-inputs) and [one-draw model](../carry/argument.md#probability-model). Let $q=2^{32}-99$, $K=\mathbb F_{q^4}$, $Q=q^4$, $R_d=\mathbb F_q[X]/(X^d+1)$. Each big slot contains 2,048 scalars. It consists of eight native B1 or D1 taps and sixteen A3 taps. Work first with independent uniform setup scalars. Repeated addresses always agree.

The [response layout](../independent/sources/akita-params/src/witness.rs#L337) sends position $j$ to columns $3j,3j+1,3j+2$ across S3 rows of width 512. Rows 0, 3, 4 and 5 read $[0,170]$, $[512,682]$, $[682,853]$ and $[853,1023]$. In any independent source variation below hold the triples crossing a row boundary fixed. They are 170, 682 and 853 on these rows. Even when a triple is complete in a row, use it in a slot or tile count only if all its digits are in that slot or tile.

S2 block 29 has the following [suffix](../independent/sources/akita-params/src/witness/tail.rs#L442). Intervals exclude the right endpoint.

| Interval | Data |
|---|---|
| 0–192 | End of T1 |
| 192–432 | Consistency, A1, B1 and D1 quotients |
| 432–688 | Bits of the four reduced B1 products |
| 688–752 | Bits of the reduced D1 product |
| 752–768 | First F and H compression quotients |
| 768–832 | Bits of the first compression outputs |
| 832–840 | Second F and H compression quotients |
| 840–1024 | Padding |

The four rows avoid all ordinary quotients. Keep the four reduced B1 products $B_0,\ldots,B_3$ (subscripts here denote slices), the reduced opening product $D$, and the first formal F1 compression product. That last observation has at most 256 scalars and uses big slots below 16. H1 and the two second maps use only the first four big slots. Those stay fixed. The [earlier size check](../placement/rank.md#what-can-change-with-these-variables) then fixes the entire compression suffix. No full B1 or D1 product has been exposed.

## The additional opening observation

As in the [three-row proof](../midrows/rank.md), keep the active root reads $I=\{43r\}$ and early A1 reads $P=\{2r\}$ for $4\le r\le59$. Leave $O=\{33,35,\ldots,119\}$ free. This fixes S1, all T1 and the L1 opening point at fixed coins. The joint observations of the slices and $D$ are affine. The first F0 product is supported below 32, active B0 slots begin at 264 and the H0 input vanishes.

The root response in early S1 row $r$ is zero except at column $2r$ where it is a signed challenge $A_r(X^{32})$. The L1 packing has stride $2048/128=16$. In [equation (57)](../refs/akita.pdf#page=41) this gives
$$
 E_{1,r}(Y)=\pm\lambda_r A_r(Y^2),\qquad
 \lambda_r=\mathrm{eq}(\rho_{\rm pos},2r)\,\mathrm{eq}(\rho_{\rm pack},0).
$$
Here $\mathrm{eq}(\rho,b)$ multiplies $\rho_i$ for each one bit of $b$ and $1-\rho_i$ for each zero bit. Use the eight position bits and four low coefficient bits. This proof assumes their independent uniform $K$ values at fresh ideal labels of the outgoing direct stage-2 sum-check point, before later gates, as in [the direct transition](../reachability/prefix.md#source-of-the-prescribed-tape). This is a separate point from the nine coordinates used for the S3 partials. The ordinary point at the root remains zero.

By [equations (67)–(70)](../refs/akita.pdf#page=43) each partial has four consecutive basis coordinates of 128 scalars each. A native 256-scalar group consumes eight planes. Big slot $2r$ therefore reads the first two basis coordinates, slot $2r+1$ the last two. Since $A_r$ has a nonzero signed coefficient, vanishing of the $D$ coefficients throughout $O$ requires every $\lambda_r$ for $16\le r\le59$ to belong to the span of the first two basis elements. This span has size $q^2$.

Call a coordinate degenerate if it is 0 or 1. Two or more degeneracies cost at most $4\binom{12}2/Q^2$. With exactly one, if it is 1 on position bit 0 or 7, or any pack bit, **all early partials vanish**. Keep the true $D$ as an observation in this case. Its direct coefficients vanish on all slots 32 through 119, including the even ones. The same reasoning covers the early rows before 16.

Otherwise choose four indices in 16–31 or 32–47 with a common base and three distinct one-bit flips, all compatible with the possible lost bit. The [finite enumeration](layout.json) checks each case. Fix all but those three axes and one regular pack coordinate. The ratios of the three flipped weights to the base give the odds or inverse odds of their coordinates. These determine all three. The remaining nonzero common scale then determines the fourth coordinate. Thus the four weights in the span cost at most $q^8/Q^4$ in unnormalized mass, including regularity indicators. Allowing a choice of one degenerate coordinate gives the exceptional charge
$$
 264/Q^2+(1+24/Q)q^8/Q^4 <2^{-247}.
$$
Outside this exception either the whole early contribution vanishes as described or $D$ has a nonzero coefficient on $O$. That coefficient is nonzero in both CRT components of $R_{256}$ by the shortness of the balanced digits.

## Joint rank on odd slots

Use both CRT fields of $R_{256}$. A projected eight-tap coefficient tuple determines its native raw group. For a difference the two halves have entries of absolute value at most 15 and a vanishing component implies $a^2+b^2=0\bmod q$, forcing both integers to vanish. The [earlier slice proof](../midrows/rank.md#randomizing-the-slice-outputs) supplies the placement and the following variations. A constraint in a subspace of dimension $d$ over a CRT field is determined by at most $d$ pivot coordinates. If the vector contains more than $d$ independent native groups, fix all groups except one outside the pivots. Its required value costs at most $q^{-256}$.

1. Call an assignment active if an assigned T0 segment lies in S1 rows 86–96. Otherwise $B_3$ has zero direct coefficients on slots 32–119. In the active case fix an assigned segment in this range. At most one of its eleven slots meets $I$. Except on mass $8^{2048}/q^{2048}$, at least one slot outside $I$ has a nonzero input. Its short multiplier is a unit. Vary that high A1 slot, with T0 fixed. This makes the corresponding T1 output uniform. Its four native groups in $O$ must avoid the span of $D$ restricted there. The latter coefficients depend only on early S1 and the point, fixed in this variation. One pivot suffices to test dependence.
2. On slots 33, 35, 37, 39 the slice $B_2$ uses four independent native groups of T1 row 59. Vary its slot 118. The restrictions of $D,B_3$ stay fixed. Test $B_2$ outside their span on these slots, costing at most two pivots.
3. On each reserve of odd slots in 40–63 and 64–119 the third slice vanishes. Require the first two slices independent modulo $B_3,D$. For each one fix the other and vary its independent early T1 groups. There are at least twelve groups and at most three pivots. The fourth slice on these reserves uses only T0-fed rows, even where the varying early slot may affect F0. The opening coefficients on these reserves are from early rows and also stay fixed.

All charges are marginal before conditioning on these products. Inactive or vanished observations are omitted from the span tests. Restrict a dual identity first to a reserve to eliminate the first two multipliers, then to the four slots, then to $O$. This proves full rank onto the three or four retained slices together with $D$ if it is active. On successful fibers any nonnegative integrand that uses $O$ only through these values has the independent uniform product comparison, with all other slots fixed. Remove the test indicator by domination after the substitution. The inactive fourth product and the unmasked opening product, when present, remain genuine functions of the tape.

## A small-component count

Vary only the T1 groups feeding S2 block 20 for the probability of image rank failure, after the odd-slot comparison wherever justified below. The slots used are contained in $72,74,\ldots,88$. They fix S1, later T1, the last two slice coefficient vectors, opening coefficients and any unmasked reduced product. For each complete chosen response triple the [reference digit law](../zrows/argument.md#where-the-probability-of-rank-failure-is-evaluated) gives a low digit uniform on a set of size $2^{464}$, independently across positions. Fix the 48 kernel bits per triple using the [section argument](../midrows/rank.md#source-variation-for-measuring-rank-failures). Its low digit then determines the entire triple. The comparison density is less than 1.001.

Use the coefficient dot product. The adjoint of multiplication by $f$ multiplies by $f(X^{-1})$. Guess one small CRT component of the four output multipliers, with at least one nonzero. This costs at most $q^{256}$. For a chosen nonzero multiplier, the corresponding input projection is transformed invertibly, possibly after swapping the two components. By the [packing identity](../placement/rank.md#counting-the-target-in-the-remaining-space), after another invertible coordinate change each of its 64 coordinates has at most 256 values $a+i b$ with $i^2=-1$. Each vector determines its raw low digit by shortness.

An affine space of dimension $d$ contains at most $256^d$ such vectors by choosing $d$ scalar pivot coordinates. For a sequence of blocks, the same bound holds if each translation can depend on previously recovered blocks. Indeed project the underlying space to the first block, of rank $d_1$. Every fixed first answer leaves a fiber of dimension $d-d_1$. Apply induction, now with the next translation fixed by that answer. The projection ranks sum to at most $d$. The space must be fixed before looking at the chosen digits, and only earlier recovered answers may enter the translations.

## Lower A3 pairs

For the actual tape allow slots 4 through 119 outside $P$ to vary, fixing the rest. Observe the first formal F0 product, then the four reduced slices and $D$, then the first formal F1 product. Each observation is affine after previous observations. The first fixes S1, hence T1 because all the early nonzero columns belong to $P$ and later columns are at least 120. These leaves fix the four S3 rows.

For a failing pair of A3 outputs, take a nonzero pullback into the span of the observations. A reserve outside this output pair eliminates the first two slice duals. Both compression observations vanish there. Choose output $a$ with nonzero tuple and restrict to its own big slots. The other output disappears. Project to one nonzero small component. Allow dimension 256 each for $B_3,D$, also $B_2$ when $a<2$, and both F0 and F1 when $a=0$. The F1 coefficients use only fixed reduced products. The necessary identity now involves $O$ only through the reduced products and its failure probability may be counted after the odd-slot comparison. All the observation coefficients left in this test stay fixed under the block-20 variation. Keep only the equations at low taps of complete triples in the selected source. All other source rows there are fixed because crossing triples were excluded.

| Output | Minimum usable triples | Dimension | Margin in bits |
|---|---:|---:|---:|
| 0 | 74 | 1,280 | 15,904 |
| 1 | 74 | 768 | 20,000 |
| 2 | 74 | 512 | 22,048 |
| 3 | 56 | 512 | 13,696 |

The margin is $464N-8192-8d$. On a good actual leaf integrate all eight images of the four rows for this output pair under their uniform law. Drop the rank test. Only now apply the odd-slot comparison for the partials.

## Upper A3 pairs

The taps lie outside $O$, so apply the odd-slot comparison first. Fix the prefix below 128, $I$, and all slots beyond 255. This fixes S1. Keep the later T1 products affecting the four rows, 21 possibilities. In the inactive case instead retain all later products affecting these rows or $B_3$, omitting known zero rows 86–96. This gives 17. Observe any unmasked $B_3$ and any unmasked $D$ as direct affine products. The [layout](layout.json) gives the lists. The compression seed is fixed.

Restrict a failing dual identity to the slots of one nonzero output outside $I$. Project the T1 span to one big CRT factor $X^{1024}=i$. It is a module of dimension at most 21 or 17 over this field, so that many whole big slots suffice as pivots. Choose them from S1 alone. Fix source data at these slots for the block-20 count. Guess just one small component of the four image multipliers as above. The other four components have 256 scalar dimensions. Along with the direct observation multipliers, they determine the pivot values affinely. Interpolation in the fixed module then determines every nonpivot value affinely in these same parameters.

At the nonpivots the big projection pairs taps $k,k+8$ by $y_k+i y_{k+8}$, for $0\le k<8$. Apply the guessed small projection **after** forming these pairs. It kills the unguessed components of local image terms, since the pairing uses a base-field scalar. Those components still affect pivot interpolation and have been charged there. The remaining dimension is at most 512 in the active case and 768 otherwise, allowing the unmasked opening dual even when unnecessary. Neither the interpolating map nor the direct coefficients use the chosen unknown digits.

At each nonpivot use the four triples in the [known-partner order](../midrows/rank.md#output-pairs-4–5-and-6–7). According to the first low tap modulo three, the orders are $(0,9,3,12)$, $(1,10,4,13)$ and $(8,2,11,5)$. At every step the partner is fixed or has already been recovered. Its coefficient is known and the aimed tap has invertible coefficient 1 or $i$ times the selected nonzero multiplier. Apply the sequential affine count above. At least 10 or 14 nonpivots remain. The worst margin is $10\cdot4\cdot464-8192-8\cdot512=6272$ bits.

There are at most sixteen output and field choices. With the opening, slice and image tests, $2^{-247}+16q^{-256}+8^{2048}/q^{2048}+16(1.001)2^{-6272}<2^{-246}$ suffices. The upper rank test can be charged before substitution since it depends on $O$ only through the reduced products. These tests are for a fixed assignment. There is no union over potential roots.
