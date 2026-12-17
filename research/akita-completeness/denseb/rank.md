# Solving earlier formal equations and retaining entropy

[Experiment](setup.md) · [Correction solver](correct.hpp) · [Minor checks](minors.hpp) · [Sampled case](rank2.log)

## Linear directions

In an A3 row group $r$ a local small position $j$ reads global small slot $512r+j$. Take the [available positions](history.hpp) with big index at least four, excluding active A0 reads and every column used by an S1 row, except that groups 4 and 5 may use columns of row 109 alone. Exclude $80\le j<272$ in groups 1, 2, 3, 4 and 7. These exclusions remove the suffix from those five groups. Let $H_r$ contain all reduced A2 and D2 constraints on those positions, in the [earlier notation](../law/rank.md#the-random-affine-portion). In particular, at a small slot $x$ the A2 column is $x\bmod1024$ and the D2 column is $x\bmod240$ when $x<480$.

The six fixed A3 output rows are the physical Z2 planes. Write $V_r$ for the kernel of $H_r$ and those six rows together. Project separately to $K_\pm=\mathbb F_q[X]/(X^{64}\mp983270775)$. The two fields give the CRT of $R$. Their irreducibility and the short-digit injection are [as before](../law/rank.md#rank-after-the-compression-observations). Each fixed group adds six dimensions over each field. Groups 0, 5 and 6 also have scalar constraints $L_r$.

| Group | Scalar map to pay once | Rank in sampled case | Reserved small columns |
|---:|---|---:|---:|
| 6 | Four formal B1 products | 2,044 of 2,044 | 43 |
| 5 | Formal A1 product with Z1 | 4,095 of 4,095 | 60 |
| 0 | First formal F0 and F1 products | 510 of 510 | 34 |

The maps are linear over the base field only. For the sampled masks, a zero change in the formal Z1 product also preserves T1 on row 109. On the selected columns of groups 4 and 5 the response is the negacyclic product of that row with its L1 challenge. Reducing the preserved product gives that challenge times the change of T1. The [challenge inverse test](check.cpp) succeeds in both components of $R$ before substitution $X\mapsto X^{16}$. This supplies an inverse in $R_{2048}$.

For the older rank-zero L1 support, the challenge has degree 480 and the variable columns of S1 row 109 have degree at most 1,535 by the [bit placement](setup.md#layout-checks). No wrap occurs. Preserving the unreduced product with S1 row 109 then suffices for both constraints. Its maximal degree is $1535+2047=3582$. The [repeated](rank0.log) and [distinct](rank1.log) cases attain all 3,583 scalar coordinates. The sampled case uses the full Z1 product and does not assume this degree saving.

## Why the reserved columns suffice

Include the union of the two sets of pivot columns of $H_r$ with the fixed rows in a reserve $C$. For each additional trial column set its coefficient to one and solve both component systems for the correcting pivot coefficients. Each CRT computation uses its own modulus. Recombine and multiply this kernel vector by $X^k$ in $R$ for $0\le k<128$. Evaluate the scalar map on every resulting vector. Keep a column in $C$ when it contributes a pivot to that scalar range. The logged full ranks certify
$$
 L_r(V_r\cap\{\text{support in }C\})=\mathbb F_q^{m_r}.
$$
This is an ordinary base-field Gaussian elimination. Two consecutive $R$ slots give one native 256-word argument. Sixteen give a 2,048-word argument. Their formal products are evaluated without reducing modulo a ring. In the evaluation recurrence, shifting an $R$ coefficient polynomial $u$ replaces it by $Xu-(X^{128}+1)u_{127}$. Multiplication by the known formal coefficient and summation give the [implemented recurrence](correct.hpp). The [Lean identity](Correction.lean) checks this shift algebra.

Thus arbitrary values on the remaining columns can be extended to $V_r$ and then corrected inside $C$ to kill $L_r$. In particular for any remaining $j$ and $x\in R$ there is a fixed linear direction with value $x$ at $j$, zero at the other remaining columns and a correction supported on $C$. These corrections can depend on earlier data. They do not use the high T2 digits or the B2 answers. This also proves that the fixed six rows retain their increment after imposing $L_r$.

## Counting the moving rows

Fix any proposed B2 pair $y$, so both F segments of S3 are known. For each of the six moving rows $b=6,\ldots,11$, count unreserved columns where the logical address $512b+j-3312$ is a high T2 digit plane. Omit blocks 1 and 4 from this count to exclude repeated values. Require the plane to occur exactly once in the local six-row matrix. At a fresh entry the packed 128-vector projects injectively into either CRT component. Compare the high T2 data with independent balanced base-16 digits at cost
$$
 \delta=(2^{32}/q)^s\le q/(q-99s)<1.001,\qquad s\le16000 .
$$
This permits using distinct planes of the same raw image. It does not assert that the actual eight planes are independent.

Order the six rows by increasing count $n_k$, starting at one. The test requires $n_k\ge8k+1$. For example group 5 with sampled masks has sorted counts $24,24,39,45,45,64$. Assume a nonzero base-field linear functional on the moving outputs vanishes on $V_r\cap\ker L_r$. Take the last row $k$ with nonzero functional. There are at most $q^{128k}$ choices of this tuple. For a fixed tuple, freeze all digits except the $n_k$ chosen entries of row $k$. Test the relation on the correction directions above for every $x\in R$ at each such entry.

Two possible values of one entry would have difference $d$ with $\lambda_k(dx)=0$ for all $x$. Their distinct short vectors have nonzero projection in both fields, hence $d$ is a unit. That contradicts $\lambda_k\ne0$. There is at most one possible value at every chosen entry, including when the other component of the functional vanishes. Thus the total cost per group is at most
$$
 \delta\sum_{k=1}^6 q^{128k}2^{-512n_k}<6\delta\,2^{-512}.
$$
The reserve need not have fixed **image values** before sampling T2. The correction directions are fixed, and one freezes all digits outside the uniquely occurring target entries when counting each dual tuple. This is why fresh digits in the reserve are harmless.

## Combining the groups

Test the other five groups by the [CRT minor argument](../law/rank.md#rank-after-the-compression-observations). The numeric triples in the new logs are moving row, small column and **logical plane address**. In groups 7 and 1 append row 12 for one uncompressed B2 product at address $512r+j-2400\mathbf1_{r=7}$. Distinct high images supply the diagonal entries, and the checker verifies no chosen plane appears elsewhere in its local moving matrix. The highest monomial coefficient is the fixed nonzero pivot determinant. Linear zero counting in each field costs at most $64\cdot1.001\cdot2^{-512}$, since $2(7+7+6+6+6)=64$.

Consider a dual relation on the joint 98 outputs and earlier equations. Restrict it in this order.

1. Group 7 has no B1, F or row-109 constraints. It kills the second B2 multiplier and its own image multipliers.
2. Group 6 then sees only its local earlier constraints and B1. Its moving and fixed ranks kill its image multipliers, and full scalar range on the reserve kills the four B1 multipliers globally.
3. Group 1 now kills the first B2 multiplier. Group 0 can then pay both F products. Group 5 pays the ordinary row-109 product and kills its multiplier globally.
4. Groups 4, 2 and 3 have only local earlier constraints left. Their checked minors rule out all remaining image multipliers.

The reason for paying a shared equation once is the [linear elimination lemma](Correction.lean). Global A2 or D2 multipliers need not vanish. Their restrictions already vanish on each tested kernel. The total exceptional probability for each fixed $y$ is below $(64+18)1.001\,2^{-512}<2^{-505}$.

## Using the actual B2 value

The preceding statement with a fixed proposed $y$ cannot be applied by substituting the realized value without an argument. Conditional on the high images, B2 is affine on the uniform low fiber. If B2 lacks full rank, the joint test fails for **every** $y$. Otherwise B2 is uniform. In this second case the mass of failed pairs under an independent uniform $y$ equals the mass under the actual B2 draw. On every passing pair, the 96 images are jointly uniform conditional on B2 by the rank increment. Hence for an upper bound on any further joint failure probability, charge the exceptional mass once and integrate over an independent pair and independent images, dropping the good indicator. This argument also gives the full-rank comparison on every energy event without assuming the event is independent of rank.
