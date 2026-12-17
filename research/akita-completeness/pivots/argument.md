# A uniformity bound for the six-block family

[Statement and assumptions](README.md) · [Address and fraction checks](windows.py) · [Fold implementation](../moving/history.hpp) · [Schedule check](../reachability/forward.py#L53)

All indices start at zero. A big slot has 2,048 words and a small column has 128. Write $S_i$ for a witness, $T_i$ for its inner images, $Z_i$ for a response and $E_i$ for its partial openings. Let $B_0[6]$ denote the reduced outer image in slice 6. Use the indicators $L,R,P,E$ defined in the statement.

## 1. Which units are available?

For $d=128,256,2048$, the order of $q$ modulo $2d$ is $d/2$. The exponent $d/2$ gives one and $d/4$ does not. Since $X^d+1$ has the primitive $2d$-th roots as its roots, Frobenius orbits have size $d/2$. With $i=983270775$ and $i^2=-1\bmod q$ the two factors $X^{d/2}\pm i$ are therefore irreducible. If a polynomial of coefficient magnitude at most 64 vanishes modulo one of them, every paired coefficient satisfies $a\pm ib=0$. Then $a^2+b^2=0\bmod q$ and $a^2+b^2\le 8192<q$, so both are zero. Every nonzero such polynomial is a unit. This applies to each small multiplier separately.

Let $X_{b,k}\in R_{2048}$ denote the five balanced base-128 digit polynomials per root position. By the support assumption $0\le k<30$. For a fixed nonzero block $b$, choose a nonzero $X_{b,k}$. Varying only A0 slot $k$ makes $T_0[b]$ uniform over the ring. Different blocks need not be independent. The L0 mask has 31 coefficients of magnitude one and ten of magnitude two. Consequently each response coefficient has magnitude at most $6\cdot64\cdot51=19584$. The [opening schedule](../witness/input/fp32_dense.aks) and [response check](../witness/input/fold_grind.rs#L453) use six balanced **base-8** digits, with positive capacity $3\sum_{d=0}^5 8^d=112347$. Reserve all six digits. This excludes output rows 0 and 1 of A2 from the prior table of windows. Restrict the pivot range to avoid collisions with columns 76 and 77.

For $P=1$ choose one eligible $k$ and one contributing block before the draw. Conditional on the other masks, $Z_0[k]=0$ prescribes at most one challenge by the unit property. The [unfiltered colex map](../refs/stream.rs#L10) is injective on $2^{128}$ inputs. This costs at most $2^{-128}$. Only the probability of this cancellation and independence of the remaining A1 slots from the observed L0 data are needed. A sole contributor cannot cancel. When $P=0$ omit this test.

## 2. Fix the inputs to A1, then expose its images

Before the A1 multiplication, freeze the L0 coins and big slots
$$
[0,31]\ \cup\ [352,417]\ \cup\ [1100,1108].
$$
The first interval covers the active A0 positions and F0/H0. The second contains the B0 support $11(b\bmod128)+j$, the last the D0 support $\lfloor(11b+j)/8\rfloor$, for $0\le j<11$. This determines $S_1$ including the earlier ordinary products and the compression chain. We evaluate the probability that the following construction works *before* freezing these values. Afterwards, conditioning on an individual passing assignment leaves the other slots uniform.

| Row in $S_1$ | Possible columns | Pivot when requested |
|---|---|---|
| 0 | $6k+d$, $0\le k<30$, $0\le d\le5$ | If $P=1$, one nonzero response digit at the chosen $k$. Its column is in 36–71 or 90–125. |
| 64 | 76–84 | If $PE=1$, any nonzero opening digit. |
| 99 | 224–255 | If $L=1$, first big digit slot for the first nonzero block among 800–802. |
| 100 | 0–33 | If $R=1$, column 33. |
| 109 | 128–194 | A nonzero compressed bit of $B_0[6]$. |

These locations follow from $15360+\lfloor(11b+j)/8\rfloor$ for openings and $16768+11b+j$ for inner images, with 256 big slots per row. For row 99 the first column for the chosen block is 224, 235 or 246. Its big slot contains the first eight digit planes of a group of 256 words. Row 100 column 33 contains the last eight planes of the last group for block 805. In each case requiring a zero slot leaves at most $8^3$ choices per field word by injectivity of the eleven-digit encoding. Charge $(8^3/q)^{256}$ for each requested slot. If neither is requested, choose any nonzero block and require its $T_0$ to be nonzero at cost $q^{-2048}$, smaller than one such charge.

This supplies one nonzero 256-word digit polynomial for B0. Having fixed the A0 inputs but before exposing B0, vary that one B0 subcolumn. Its multiplier is a unit, so $B_0[6]=0$ costs at most $q^{-256}$. The first negative-bit array starts after 50,688 words of row-109 tail data, whose first big column is 128. Bit $t$ of this slice occupies words
$$
50688+2048t+6\cdot256+j,\qquad 0\le j<256.
$$
It lies in column $153+t$ at local offsets 1024–1279. Some such column is nonzero. The bound for all these early setup failures is
$$
2(8^3/q)^{256}+q^{-256}<2^{-5800}.
$$

The requested pivot columns avoid the frozen set. The pivot for row 0, if requested, affects only row 0. Pivots for the other requested rows can affect row 0, but each affects only its own row among the others. Choose their changes first and correct row 0 last. If row 0 is omitted restrict to the requested rows alone. No constraint is imposed on omitted $T_1$ images. [Columns.uniformImages](Pivots.lean) now gives a joint uniform law on the requested images, conditional on the passing early assignment. Do not condition on the omitted images, A1 ordinary product, B1, D1 or F1 yet.

## 3. Clean slots for the second image map

For a matrix output $a$, local big slot $h$ represents small columns $16h,\ldots,16h+15$ and uses physical big slot $64a+h$. The following table gives local slots. Each cell specifies a window on the indicated source row of $S_2$. Use the rows in the order **29, 27, 28, 15, 23** within each output, skipping absent tests. A dash means no test.

| Output $a$ | 29 | 27 if $L$ | 28 if $R$ | 15 if $P$ | 23 if $PE$ |
|---|---|---|---|---|---|
| 4, 7, 8, 9 | 5–7 | 53–55 | 0–1 | 29–31 | 29–31 |
| 5 | 5–7 | — | 0–1 | 29–31 | 29–31 |
| 3 | 4, 5, 10, 11 | — | 3 | — | — |
| 6 in the optional variant | — | 52, 53 | — | 34, 35 | 34, 35 |

Every chosen physical slot avoids the frozen intervals and the support of all earlier reads with nonzero multipliers. To check this, add to the frozen set the five possible A1 row supports above. This also covers the ordinary A1 response product since its multipliers have the same column support or smaller. For B1 add $8(r-\ell)+j$, $0\le j<8$, for $r=0,64,99,100,109$ with $\ell$ the left endpoint of its slice in $(0,27,55,82,110)$. For D1 add $2r$ and $2r+1$. F1 and H1 use at most the first 16 big slots. D2 uses the first 30. The [exhaustive intersection check](windows.py) uses this union, including supports of rows that could vanish. In particular, the windows in output 5 stop before B0, those in output 6 begin after B0, and output 3 has only 16 usable columns in its row-28 test.

## 4. What can contaminate a window?

The first 12 rows of $S_2$ are digits of $Z_1$. For any fixed L1 masks those rows depend only on $S_1$. The $E_1$ segment for source $r$ occupies 32 small columns at offset $12288+32r$. Only rows 12, 14 and 15 can receive these data. The $T_1$ segment for source $r$ occupies 128 columns at offset $15808+128r$. Divide by 1,024 to obtain these locations.

| $T_1$ source | $S_2$ row and local small columns |
|---|---|
| 0 | 15 at 448–575 |
| 64 | 23 at 448–575 |
| 99 | 27 at 832–959 |
| 100 | 27 at 960–1023 and 28 at 0–63 |
| 109 | 29 at 64–191 |

All remaining products, consistency digits and compression data begin in row 29 at column 192. They can depend on both the tested images and other setup values.

A test asks whether the current row restricted to its window is outside the span of all **other rows still present** on that window. Pass it in both field components and remove the row from subsequent span tests. A successful test forces this row's coefficient to vanish in any original relation, because previously removed rows already have zero coefficient.

* Test 29 first, entirely before column 192. The unknown suffix cannot enter this test. In the optional output 6, exclude row 29 from the observations altogether.
* The 27 and 28 windows isolate the indicated portions of distinct images. No test exposes both portions of $T_1[100]$. The row-28 window at output 3 uses only columns 48–63. No partial-opening digits occur there, so at most the 12 response rows can interfere.
* For 15 fix $T_1[64]$ if present. It is jointly uniform with $T_1[0]$ whenever this interference occurs. The opening data in row 15 end at column 447. Test 23 after deleting 15. If $P=0$ both tests are omitted.

Consequently every tested vector comes from one uniform $T_1$ image. The competing space after restriction has dimension at most 15, or 12 for the narrow window. A test of 15 can have 12 response rows, the two other partial rows and one row from $T_1[64]$. For a given test, fix any other requested image needed to determine the competing space, then average over the tested image. No omitted image appears in that space. Bound each failure separately before imposing any other pass condition, then take a union bound. Conditioning on prior passes could bias a remaining image.

## 5. Count admissible grid points

A uniform ring image has $q^{2048}$ possibilities. Its eight balanced radix-16 planes give an injection into $16^{8\cdot2048}$ arrays of logical digits. Each 128-digit [packing operation](../law/prefix.hpp#L32) is a permutation of 32 singleton coordinates and 48 pairs $(x,y)\mapsto(x+y,y-x)$ with determinant two. After this invertible linear map, each CRT projection has base-field rank 64. The selected windows use disjoint 128-digit chunks within the image. This refers to disjoint **coordinates of the embedding grid**, even when the encoded digits of one original word are dependent.

For $m$ selected small columns, extend the logical digits to arbitrary field entries. The map from the whole array to one field component in these columns is onto $K^m$, where $[K:\mathbb F_q]=64$. Composing with the quotient by a fixed competing space of dimension at most $k$ leaves base-field rank at least $64(m-k)$. Membership in the space prescribes a single quotient value. By [sliceCard](Grid.lean), at most $16^{8\cdot2048-64(m-k)}$ arrays in the grid can have that value. Indeed one can choose at most the kernel dimension many coordinates that determine any point in the affine fiber. Restricting to actual encodings can only decrease the count. The probability in one component is bounded by
$$
\delta\,2^{-256(m-k)},\qquad
\delta=(2^{32}/q)^{2048}<1.001.
$$

To handle possible choices after observing $T_1$, union over the at most $M=(2^{31}\binom{128}{31})^5<2^{650}$ masks on the five contributing L1 rows. The [opening equation](../moving/points.hpp#L87) uses four packing coordinates and eight position coordinates over the quartic extension. Hence all partials together have at most $q^{48}$ possible input assignments. This is a count of choices, with no randomness assumption on the L1 point. Masks producing invalid encodings need no test. In the narrow window there are no partials, so omit the entire $q^{48}$ factor. All other windows have at least 32 columns.

There are at most 29 tests including the optional variant and only one narrow test. Union over both factors without assuming that they are independent. A convenient upper bound on the exceptional mass at this step is
$$
 2\delta M\big(2^{-256(16-12)}+28q^{48}2^{-256(32-15)}\big).
$$
Adding the early setup failures still gives less than $2^{-370}$. [Exact arithmetic](windows.py) uses the actual window widths. The possible L0 cancellation adds at most $2^{-128}$ and only if $P=1$. For a random root point, one nonzero component at a Boolean selector gives a nonzero multilinear partial polynomial of total degree at most 14 from the five packing and nine position variables. Its zero probability is at most $14/q^4$. A fixed point with all zero partials simply has $E=0$.

## 6. Convert rank into retained randomness

Now reveal the setup outside the selected clean slots, together with the allowed coins. This fixes all multipliers, every earlier product listed above, the window tests, and the reached event to the extent that it uses these observations. A successful set of tests on an output gives simultaneous changes of the retained coordinates preserving all rows designated as fixed. [jointLift](Windows.lean) proves this over a field by constructing a functional for each passing window. Start with the last window and correct earlier ones in reverse order. Each correction vanishes on all rows that must stay fixed and on the later windows' rows.

The two degree-64 fields are isomorphic to a common finite field. Choose these identifications once. CRT gives the ring isomorphism to their product. [splitLift](Fresh.lean) assembles the two target changes, with no need to make the same pivot choice in both components. Each matrix output uses its own disjoint part of the remaining setup. Translate by those changes on all outputs at once. This gives bijections between any two fibers with the same observed other images. [freshLaw](Fresh.lean) supplies the finite uniform law on a fiber. The corresponding coordinate independence follows from [freshCoordinates](../reach/Retained.lean). For the optional variant delete the unobserved output row from the matrix before applying the lemma.

Thus the number of retained ring elements is the number of tests in the table. There are six tests of row 29, four of row 27 if $L$, six of row 28 if $R$, five of row 15 if $P$ and five of row 23 if $PE$. Output 6 adds $L+P(1+E)$ when its row 29 is unobserved. This calculation stops before B2 and later selection. It supplies no independence claim for observations made afterwards.

## 7. Reproduction and checks on scope

[The checker](verify.py) constructs the packing matrix independently and verifies both ranks. A duplicated output row reduces each projected rank to 63. An exact five-element example shows how fixing a previously free setup coordinate can reduce 25 equally attainable target pairs to five. [The physical exercise](exercise.cpp) tests both CRT components on each listed window. It agrees with the corrected signed reconstruction on $T_0,E_0$, the compressed suffix, $T_1,S_2,E_2$. The dense case includes nonzero root consistency quotients. Perturbing all 61 selected big slots preserves the earlier observations on the signed example while changing the next images. Perturbing a pivot outside the clean set changes $T_1$ and $S_2$ as expected. [Outputs](fixtures.log) record deterministic examples only.

The [rejection bound](../reference/README.md) accounts for the remaining observed energy before nonce selection. Its frequency across early histories is open. A single additional observation depending on a retained direction can invalidate the uniform law on which such a calculation would rely. The result here also leaves roots occupying other positions or block labels untreated.
