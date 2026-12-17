# Preserving the new observations on the shared setup

[Source law](openings.md) · [Earlier linear proof](../denseb/rank.md) · [Rank log](rank.log) · [Corrections](correct.hpp)

## Observation order

Use the [same prefix of uniform field coefficients](../refs/akita.pdf#page=32) for every matrix. No redistribution of an observed public setup is asserted. The calculation averages over tapes agreeing with a sequence of observations. Random labels for the ordinary points and challenges are independent in the stated ideal model. Fix those through the L2 opening and the first mask tuple at each early fold. The tensor factor depends only on these fixed inputs. Pay any earlier failures separately. Write one big slot for 2,048 base-field coefficients and one small slot for 128.

1. Reveal big slots at or above 640, the active A0 slots $I=\{43r:4\le r<60\}$, the first four big slots and the D0 support. By the [address calculation](Opening.lean), the extra slots below 640 are exactly 449, 450, 493 and 494. B0 starts at or above 693 for the active blocks. This fixes T0, B0 and the ordinary D0 product including its high half. Both H0 maps fit in the fixed prefix. Observe the first ordinary F0 product. Its second map also fits in the prefix. All of S1 is now fixed.
2. Use the earlier [support rule](history.hpp) for low setup directions below big slot 256. Exclude all nonzero S1 reads except those of row 109 in groups 4 and 5. The rule can depend on S1 after step 1. Fix unused low slots below 320. Observe T1, the ordinary A1 product with Z1, four ordinary B1 products, the ordinary D1 product and the first ordinary F1 product, in that order. E1 is already determined by S1 and its point. Its carrier consistency quotient is fixed as well. The H1 maps fit in the prefix. Thus both F and H layers, the ordinary quotients and S2 are fixed.
3. E2 follows from the full S2 and the fixed tensor point. Observe the two reduced D2 values and the lower five A2 rows. This fixes the H2 bits. Each map is linear in the tape still being varied at its own step. The affine solution set for all low observations has the uniform conditional distribution. The early first-proposal outcomes are already fixed by the observations.
4. The remaining big slots $320\le h<640$ outside $I$ and the D0 reads form an independent high region. All B2 reads end before slot 300. For high A2 row $a=5,\ldots,9$ take local small columns $j=0,4,\ldots,1020$ where every $64a+\lfloor j/16\rfloor$ is free. The intersection has 216 columns. This exclusion works for **every** selector value on the fixed root support. The [test](check.cpp) requires the 29 active S2 rows on these columns to have rank 29 over both factors of $R_{128}$. The other row, 24, is zero in the histories considered here. The five independent setup rows therefore give 145 independent uniform ring elements. No B2 value has yet been conditioned on.

## Low setup rank

The [previous proof](../denseb/rank.md#why-the-reserved-columns-suffice) extends as follows. Group $r$ uses small columns $512r+j$ for $0\le j<512$. Its earlier ring constraints include the appropriate restrictions of A2 and D2, using the actual E2 digits. The next six fixed rows are the Z2 planes. In both CRT fields those six rows add rank six. The table lists the added ordinary scalar conditions. The fresh counts are sorted in increasing order.

| Group | Products | Scalar rank | Reserved columns | Fresh counts |
|---:|---|---:|---:|---|
| 0 | First F0 and F1 | 510 / 510 | 39 | 16, 64, 96, 105, 105, 128 |
| 6 | Four B1 and D1 | 2,555 / 2,555 | 52 | 32, 64, 68, 76, 108, 136 |
| 5 | Formal A1 with Z1 | 4,095 / 4,095 | 63 | 24, 25, 33, 33, 56, 80 |

D1 reads 1,760 native 256-word columns, ending at big slot 220 exclusive. Thus it vanishes in group 7. In group 6 its ordinary product contributes 511 scalar equations in addition to the four B1 products. Pay this joint constraint in group 6. The unchanged first-map F constraints suffice because all H inputs are held fixed by the D products and all H reads lie inside the four-slot prefix. The [carrier inverse check](check.cpp) ensures the ordinary response constraint also preserves the affected T1 row as in the earlier proof.

For clarity, in a group with scalar map $L$, reserve all pivot columns of both fixed CRT systems. Lift trial nonpivot columns inside the common kernel of the earlier ring rows and the six fixed rows. Evaluate $L$ on their 128 ring shifts. The [solver](correct.hpp) retains columns adding scalar rank until the whole scalar codomain is reached. A value at any one free column can now be extended to a kernel vector by correcting on the reserve. Corrections depend only on the earlier observations. The same scalar surjectivity shows that imposing $L$ preserves the fixed six-dimensional ring increment.

Fix a *proposed* B2 pair. All suffix bits of S3 then have fixed values. For each of the six moving rows count free columns at a high image digit plane which occurs only once in the moving matrix. The checker verifies $n_k\ge 8k+1$ for the sorted counts. For a dual tuple whose last nonzero row is $k$, fix all digits except those $n_k$ entries. If two values at an entry were compatible with the tuple, the nonzero difference of two packed short vectors would multiply the arbitrary value at that column. This difference is a unit by the [two-factor argument](../law/rank.md#rank-after-the-compression-observations). The row functional would vanish on the entire ring, a contradiction.

Replace the actual high scalars by the independent balanced digit grid at density cost
$$
 \delta=(2^{32}/q)^{18560}\le q/(q-99\cdot18560)<1.001.
$$
A packed digit vector has $2^{512}$ equiprobable values. There are at most $q^{128k}$ tuples, so the cost per $k$ is at most $\delta q^{128k}2^{-512n_k}<\delta 2^{-512}$. For groups 7, 1, 4, 2, 3 use the [isolated minors](minors.hpp) in the two fields. Their degree costs sum to $2(7+7+6+6+6)=64$. The extra rows in groups 7 and 1 represent B2. In a joint dual relation eliminate group 7, then 6 including B1 and D1, then 1, 0 including both F products, 5 including the A1 response constraint, and finally 4, 2 and 3. Shared multipliers disappear after they are paid once. Hence
$$
 \Pr[\text{loss of B2 or A3 rank}] \le (64+18)\delta 2^{-512}<2^{-505}.
$$

Use the [actual-pair argument](../denseb/rank.md#using-the-actual-b2-value). For each high realization, if B2 lacks rank then every proposed pair fails. Otherwise B2 is uniform on the low affine set and the mass of failing pairs equals that for an independent uniform pair. On a passing pair the 96 A3 images are jointly uniform given the high inputs and B2. Integrate their law before discarding the passing indicator when bounding a subsequent nonnegative quantity. The result does not require independence of the rank event and the response score.

## Constructive check

In the [development case](construction.log), the solver produces one change supported on groups 0, 5 and 6 with 18,427 nonzero field entries. The [second implementation](reconstruction.log) checks both earlier opening products, consistency, F and H data, S2, all 300 T2 images and D2. The B2 pair changes. This verifies a direction in the actual equations. The dimension and counting proof is what certifies the full rank statement.
