# Reusing an entire high row after observing its compression product

[Summary](argument.md) · [Lean](Projection.lean) · [Projection code](project.hpp) · [Independent check](witness.py)

## Addresses and observation order

Use the direct 30-variable schedule and the [earlier signed sparse family](../moving/activation.md), with six distinct consecutive labels $b,\ldots,b+5$. A big slot contains 2,048 words, or sixteen small slots of 128 words. [Akita, page 32, equations (34)–(36)](../refs/akita.pdf#page=32) requires prefix views on a shared setup. Put $q=2^{32}-99$ and $R=\mathbb F_q[X]/(X^{128}+1)$. The calculation assumes independent uniform field words at distinct tape addresses and fresh ideal labels as in the [earlier model](../moving/rank.md). It averages within a class of observations, without asserting fresh randomness after disclosure of the complete setup.

For each label $c$ the B0 interval is $11(c\bmod128)+[0,10]$ in big slots. The high A2 intervals are $64a+[0,63]$ for $5\le a<10$. For a window of six labels to cover a high interval with B0 alone, its first and last slots must be covered. Any wrapped part of a window crossing a multiple of 128 is too low. Thus $64a-2\le 11(b\bmod128)\le64a$. The only solution is $a=5$, $b\bmod128=29$. Conversely all these windows cover exactly the B0 interval 319–384 and include the entire high row 320–383. The [Lean theorems](Projection.lean) cover this classification and the bound $b+5<1024$.

Fix one of those eight starts and the earlier random coins. Reveal the A0 positions and the D0 read support, the four-slot prefix, slot 319, slot 384 and all ordinary high observations from the [prior rank argument](../moving/rank.md) outside the released row. Slot 319 can be fixed because the low directions end at slot 256 exclusive. Slot 384 was already excluded from the other high directions. Inside row 5 initially reveal only A0 and D0 reads. These fix the root images and D0 product. Let $U$ consist of the remaining small slots in this row. In the original control the root uses big slots 340 and 358, leaving 992 small slots or 126,976 words.

The six labels are in one B0 slice. Its only new dependence on $U$ is the ordinary polynomial dot product with the already determined root image digits. Restrict to $U$ and subtract the contribution at fixed addresses. This yields an $\mathbb F_q$-linear map $L:U\to\mathbb F_q^{511}$, since the native ordinary products have width 256. For small slot $j$ in row 5 the native tap is $\lfloor(5120+j)/2\rfloor$ with a shift of 128 if odd. Keeping all 511 coefficients preserves both the reduced product and its high half.

Observe $\ell=L(u)$. The remaining early witness construction, including S1, now has no access to $U$ except through $\ell$. In particular A1 reads at most 256 big slots, B1 at most 224, D1 at most 220 and the compression chains fit below these. Construct $S_2$ after the usual low observations have been fixed. The lower five A2 setup rows stop at 320 exclusive. B2 stops at 300 and D2 uses only 30 big slots. All other high rows have disjoint free addresses. Consequently, given the earlier observations, the held-back row is uniform on the corresponding fiber of $L$. Low observations can depend on $\ell$ but at fixed $\ell$ cannot further distinguish its preimages. No test here conditions on a retained T2 value.

## Exact image law on a passing fiber

Write $H_\ell:U\to R^m$ for the active A2 images from the released row after subtracting the fixed terms. Its matrix is determined by $S_2$ and can depend on $\ell$. For a fixed observed value let $H=H_\ell$. The condition
$$
 H(\ker L)=R^m
 \quad\Longleftrightarrow\quad
 H\text{ onto and } L(\ker H)=\operatorname{im} L
$$
holds for additive maps. Given a lift $x$ of any requested image, choose $k\in\ker H$ with $L(k)=L(x)$. Then $x-k$ has the right image and zero earlier product. Conversely, subtract from any $x$ a lift of $H(x)$ lying in $\ker L$.

For fixed $\ell$ and $y$, translating along these directions gives an explicit bijection
$$
 \{u:L(u)=\ell\}\simeq R^m\times\{u:L(u)=\ell,\ H_\ell(u)=y\}.
$$
Thus the $m$ active images are mutually independent and uniform on each passing fiber. The [Lean proof](Projection.lean) of correctionIff and adaptiveCount constructs the correction and this counting identity. It allows a different matrix at each observed value. No uniformity is inferred for an untested matrix.

In the [finite certificate](project.hpp), augment the matrix by $-I_m$ and eliminate over both degree-64 CRT factors. The pivots must be in the original columns. Recombine the two component lifts for each appended column to get a right inverse over $R$. For each tested free column do the same with appended coordinates zero to obtain $k\in\ker H$. Test $L(X^j k)$ for $0\le j<128$, using negacyclic shifts within each 128-word slot followed by ordinary 256-word products. Full rank 511 of their image is sufficient even if only a few kernel vectors were examined. The code checks this stronger condition directly.

All sixteen runs required four vectors. The rank increments were 128, 128, 128 and 127. Four is minimal for this particular test because three vectors give at most 384 field directions. The original case has joint dimension $128\cdot25+511=3711$. The [independent checker](witness.py) verifies the right inverse, kernel relations and all ordinary products with integer polynomial multiplication. Its rank calculation uses ordinary base-field elimination in reverse pivot order. The [negative control](negative.log) illustrates why a right inverse on its own would be insufficient.

## Completing the low calculation

The old solver refused to consider groups 4 and 5 while either B2 output remained. In the original blocked case the T0 segment starting at $16768+11\cdot29=17087$ occupies row 66 from column 191 through 255 and the next row at column 0. Consequently groups 6 and 7 have no unused big slots under the earlier row exclusion. In the [new order](rank.cpp), any still-unhandled B2 output touched by a group is included in that group's test, including in groups 4 and 5.

The original [rank log](cases/case0.log) handles the first B2 output in group 2, the second and the 4,095 ordinary A1 response coordinates in group 5, and the last D1 coordinate in group 4. Groups 7 and 6 can then each impose 2,048 local reduced T1 coordinates for row 66. Group 6 also handles a 511-coordinate B1 slice. The preserved ordinary A1 response product and the unit challenge of row 109 fix its remaining reduced image. The local T1 maps are over the width-2,048 ring. Only the columns used to lift the A2 and A3 maps have width 128.

The shared scalar products matter globally. A later direction may change coordinates already handled. The earlier directions can pay those changes without touching the later target. This is the additive content of combineGroups in [Lean](Projection.lean). The [local dual proof](../moving/rank.md#moving-rows-and-the-actual-b2-pair) still tests every nonempty subset of moving rows, counts a reused plane once, and requires both B2 outputs and every A3 group discharged. The high correction is deterministic on a passing observation and consumes no extra probability allowance. The earlier bound $2^{-501}$ on rank loss continues to apply.

## Conditional numerical envelope

Use exactly the [joint energy argument](../moving/energy.md). Besides the observation and rank conditions, require each response position to have one to three independent fresh vectors, each moving row to have at least 40, and the fixed 768 coefficient tables and histogram tests to pass. Assume fresh L3 endpoint and colex proposals and the [L4 filtered sampler, covariance, nondepletion and retry hypotheses](../fullrank/retries.md). These assumptions have not been eliminated.

For an observation class with raw mean bound $h\le1,150,000,000$, variance bound $v\le190,000,000,000,000$ and certified one-proposal rejection ceiling $r\le0.52$, the first-hit comparison costs at most $1001/480$. The 430,000 plane margin and 24,900,000 analytical threshold leave a gap greater than 828,000. The centered-square bound costs at most 913 parts per million. The plane and image tail costs at most 46, L4 retry exhaustion 3, and the remaining rank, affine, histogram and L3 exhaustion charges together 1. The [rounded Lean calculation](Budget.lean) yields at least $1-963/10^6=0.999037$ for full rank and both nonce searches jointly. The individual figures in the [table](argument.md) use the unrounded per-history estimates. The envelope is a sufficient analytical condition chosen after observing the first cases. It is never transmitted to a verifier.
