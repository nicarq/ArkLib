# Varying all 300 inner images while preserving the earlier folds

## What is fixed

Write $q=2^{32}-99$ and $R_n=\mathbb F_q[X]/(X^n+1)$. The ideal setup is a single uniform tape. Index it by 2,048-word slots $U_h$. The first 2,560 are used at the root. For the three [repeated inputs](../reference/profiles.cpp#L26), each root position contains a 2,048-word vector depending only on the block index modulo 1, 2 or 8. These examples include arbitrary field coefficients drawn once by the fixture generator. The identities for the first fold also tolerate period 88 in the position. The later tests depend on the actual observations.

Use the exposure order below. Fix the query, the independent earlier coin streams and the reached coefficient decisions. The argument uses the [ideal experiment](argument.md#statement). It presupposes that the decisions are determined by the listed observations and coins. Any additional early stops that can read the hidden data must be dropped for a joint upper bound or separately justified. The setup itself is public to the prover. This partial exposure is for integrating its law.

1. Retain slots below 16. Observe the T0 images. Retain the ordinary root response product, the eight ordinary B0 products and the ordinary D0 product. An ordinary product retains the coefficients before reducing by $X^n+1$, including the information used for its quotient.
2. With the B0 outputs available, retain the first ordinary compression product on their bits. The H0 chain and subsequent compression use the fixed prefix. This fixes the L1 input $S_1$.
3. Observe the reduced T1 images, the ordinary response product at L1, the four ordinary B1 products and the ordinary D1 product. F1 reads at most 16 slots and the remaining chain reads fewer. All of $S_2$ is now fixed. See [the reconstruction](../moving/history.hpp#L130) with the [base-8 correction](../reference/model.py). L2 response and opening **functions** of the later independent coins are fixed. Those coins themselves are still averaged.
4. Leave the T2 images unobserved. B2 and D2 outputs may also vary. Their 192 binary cells already receive the full cap in the [price calculation](argument.md#computing-the-reference-bound-from-the-l2-input).

Every setup observation in this order is affine once its multipliers are fixed. Adaptive selection is permitted only from previously exposed values. In particular the coefficient tests for a proposal at L0 use the root, and at L1 use $S_1$. Retaining those inputs and the earlier streams retains all the tested responses and first successes. Earlier coin streams use independent ideal draws at fresh labels. Repeated labels cannot be silently resampled.

The resulting conditional tape is uniform on the affine solution set. If translations within it realize every increment of an image tuple, that tuple is uniform. Each increment permutes the fiber and preserves its weights. Summing a function of the tuple over all increments proves the uniform-average identity. [liftToFiber and uniformGroup](Uniform.lean) check the additive-fiber and finite-sum implications. The proof can be applied to a separate translation space for each group. The concrete calculation below goes further by certifying all the indicated directions together.

## Canceling the root products

Allow changes at slots $16\le h<256$ with the opposite change at $h+880$. At $256\le h<640$ use $h+440$. Both compensating regions are outside the first 640 slots used by T2. They may overlap each other. Changes at coincident addresses **add**. Each proposed change acts on one tape.

* A0 uses five base-128 digits per root position. The offsets preserve the digit index and advance the position by 176 or 88. Every T0 multiplier and the multiplier in the ordinary response product is preserved. T0 is unchanged.
* A slot contains eight 256-word pieces. In B0 the offsets move the block by 80 or 40 within the same 128-block slice and preserve the index within its 88 pieces. Those blocks have identical T0 data on these roots. D0 moves by 640 or 320 blocks and preserves the index in the eleven partial-opening pieces. All addressed blocks remain in range. The cancellations hold before reduction.
* For high slots the remaining earlier products are unchanged by location. The low slots also have to preserve the first F0 product and the L1 products, as described below.

See [pairedPeriods and upperPeriods](Uniform.lean), the [earlier high-slot argument](../reference/argument.md#4-a-second-exposure-for-full-support) and [the finite slot checks](controls.py). A permutation of individual root coefficients would not in general respect this cancellation.

## Keeping the L1 products fixed

Use 34 rectangles of four low slots. For $16\le i<40$ take $j=i+120$. For $128\le i<138$ take $j=i+30$. In order $(i,j,i+88,j+88)$ add a common value with signs $(+,-,-,+)$. Split the common value into 16 independent polynomial inputs of length 128 per rectangle, for 544 inputs before imposing constraints. All four slots belong to the low range. Multiple rectangles may use the same slot.

For each of the 109 rows $r<109$ of $S_1$, [preserve.cpp](preserve.cpp) checks
$$
 S_1[r,i]+S_1[r,j+88]=S_1[r,j]+S_1[r,i+88]
$$
coefficient by coefficient. Hence all their T1 images are preserved even before reduction. The periods 30 and 88 suggested these rectangles. The actual identities, including the row at the boundary of the opening and T0 digits, are tested. Row 109 contains a nonlinear suffix. No identity of this kind is assumed there.

[The generator](directions.hpp) searches for short directions preserving seven ordinary products. They are the first F0 product, four B1 products, D1 and the L1 response product. Fix the multipliers from the original observation. In a product of width $n$, small slot $s$ has multiplier at position $\lfloor128s/n\rfloor$ shifted by $128s\bmod n$. Combine the four signed multipliers. Search for polynomial inputs of degree at most 16 giving zero ordinary products.

Start from unit directions. At each coefficient of the products, choose a direction of smallest recorded degree with a nonzero coefficient there. Clear that coefficient in the other directions by scalar subtraction. Multiplying the pivot by $X$ removes the coefficient and retains all preceding zeros. Discard a pivot exceeding the degree limit. Finally form 132 fixed linear combinations of the surviving directions. The generator need not find the entire kernel. Its output is tested directly.

[The separate product check](preserve.cpp) reads these directions as actual changes of the physical setup. It recomputes the seven ordinary products and also checks **the reduced T1 product for row 109**. Thus there is no need to infer preservation of T1 from a challenge invertibility premise. Every direction can additionally be multiplied by $X^d$ for $0\le d<112$. Since $16+111=127$, no changed coefficient crosses a 128-word boundary. The seven ordinary variations are multiplied by $X^d$ and stay zero. The reduced T1 variation stays zero in $R_{2048}$. The proof order matters. F0 is preserved first, so $S_1$ stays fixed. Then T1 stays fixed, which preserves the B1 multipliers used by the test. The partials are determined by $S_1$ and the coins.

## The rank computation

Let $u=10b+a$ index T2 image $b$ at output row $a$, with $0\le b<30$. Each output row uses 64 big slots or 1,024 small slots. For $4\le a<10$, the [two high-row minors](../reference/minors.py) verify rank 30 of $S_2$ on both factors of $R_{128}$. Each of these six rows uses its own free coordinates. This gives 180 jointly uniform images.

For $a<4$, form the $120$ response rows to the 544 rectangle inputs over $R_{128}$. Eleven rows are the negatives of other rows. The full list of pairs of indices is
$$
 (151,210),(161,220),(163,222),\quad
 (10b+a,10(b-1)+a-1),\quad b=25,\ldots,28,\quad a=1,3 .
$$
These identities hold for **increments**. The images can have arbitrary fixed offsets on a translation orbit. [rank.cpp](rank.cpp) checks every coefficient of the signed rows before discarding one member of each pair. It does not infer independence from the number of different indices.

There are now 109 retained image rows and 132 directions. Form their $109\times132$ matrix over $R_{128}$. The first 109 columns form a square minor invertible in each CRT field. Left-multiply by its inverse to obtain $[I\mid W]$. This changes output coordinates by an invertible ring map, so it commutes with the shifts. A check of ring rank alone would allow 128 shifts and overstate the result.

With only 112 shifts, the identity columns span coordinates 0 through 111 of each transformed output. On the remaining $109\cdot16=1744$ coordinates, project the shifted columns of $W$. At coordinate $k\ge112$ and shift $d<112$ the entry is exactly coefficient $k-d$ of the original entry. The scalar elimination finds rank **1,744** in all three cases. First solve for these coordinates, then fill the lower ones with the identity columns. This proves all $109\cdot128=13952$ scalar coordinates are attainable. [fillCoordinates](Uniform.lean) checks the lifting argument given the tail surjectivity and the ability to fill its kernel. [controls.py](controls.py) compares projected and direct ranks in 625 smaller systems.

The high and low directions can be added. Their changes inside the first 640 slots are disjoint. Hence 289 representative images can be varied independently. Every remaining image moves by the negative of its representative's increment. The endpoints of the eleven pairs lie in 22 distinct groups under $g=(414+u)\bmod64$. Consequently every group has independent uniform whole images on each orbit. This remains true if the fixed offsets change between orbits. No assertion of joint uniformity of all 300 images is needed or implied.

For the second-order comparison, groups connected by an edge receive a covariance allowance. On each orbit, all other group pairs have product laws. Since each group has the same uniform marginal on every orbit, the product law for those pairs also survives mixing over orbits with the same input. The [eighth-moment argument](argument.md) requires only the individual group laws.

## Limitation

This calculation certifies three particular observations. A general witness may fail the root identities, the rectangle identities, the product test or an output rank test. The proof of uniformity needs only surjectivity onto **one group** on each appropriate conditional fiber. Different groups may use unrelated valid directions. When this condition fails, the [marginal discrepancy bound](argument.md#allowing-imperfect-group-laws) or direct pricing of the affected cells remains available. No frequency bound for such failures follows from these computations.
