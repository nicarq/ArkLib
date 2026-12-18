# Which cells can supply the grid

## One cell at a time

Work in the [fixed-request experiment](../historymass/README.md#experiment). The root matrix $M$ of five radix-128 digits has 1,024 rows and 2,560 columns over $R=\mathbb F_q[X]/(X^{2048}+1)$, $q=2^{32}-99$. The [ideal tape](../fullrank/review.md#why-the-setup-comparison-is-exact-here) is one uniform vector $U$ of 2,560 big entries. $T_0=MU$ and $T_1=S_1 U_{[0,256)}$. In particular these two products reuse the same first 256 entries.

For a physical cell $r$ in candidate block $b$, compute
$$
 t=1024b+r-15808=128x+u,\qquad 0\le u<128.
$$
Cell $r$ reads row $x$ of $T_1$. Its 128 logical digits come from plane $\lfloor u/2\rfloor\bmod8$ of the 128 words starting at index $256\lfloor u/16\rfloor+128(u\bmod2)$ within that row. The [assembly](../moving/history.hpp#L158) packs each such cell separately. Different cells can share raw words. They never share the same logical digit within the block. For $24\le b\le28$ the nine possible rows in each block are $8b-124,\ldots,8b-116$, inside 68 through 108. Those rows of $S_1$ depend only on digits of $T_0$.

For one [term](moments.md#which-one-cell-is-needed) and one block, use only the cells occurring in its phase, or its parity rows when there is no phase. At most four T1 rows are involved. The following is the local test $D_b$.

1. Fix just the $T_0$ images needed to form those rows. This gives an affine fiber of the uniform tape. For any allowed target cell, let $P$ be its 128 raw word coordinates and $O$ the other participating words, removing duplicates and **all** of $P$.
2. Require the linear variation into $P$ on the kernel of these observations and of the variation into $O$ to be onto $\mathbb F_q^{128}$. Equivalently the scalar rank must increase by 128 on adding $P$. Choose the first successful eligible target in a fixed order. The ranks and the choice are measurable on the first observation, before fixing $O$.
3. On that fiber, fix $O$. Counting equal linear fibers shows $P$ is conditionally uniform. The balanced eight-digit expansion is injective on the $q$ words, with the [specified adjustment of the positive tail](../law/prefix.hpp#L11). Thus the expectation of a nonnegative function is at most $D=(2^{32}/q)^{128}<1.000003$ times that on independent full-grid digits. **Only now** fix all planes except the selected one. This includes other planes of a shared raw word.

The test allows arbitrary dependencies among all other cells. It does not require the other products, compressed images, eligibility decisions or nonce choices to preserve this uniformity. They have already been removed from the nonnegative integral where required by [the block inequality](moments.md#each-term-can-choose-its-own-blocks). Passing every projection in the same three blocks is stronger than necessary. Write $H_{jl}$ for at least three successes among the five blocks **for each term** of $W_jW_l$ and the two means. For a different $g$ change the required count accordingly.

For a simpler sufficient check one may demand independent uniform T1 rows for all the rows of this term. An intermediate check uses [the two field factors](../retained/argument.md#scope) $K_\pm$ with $X^{1024}=\pm983270775$. If variations preserving the other involved T1 rows can give the target row an arbitrary value in one factor with the other factor fixed, its 1,024 raw words in either half are free. This suffices if no different participating word in the same row is a mate at distance 1,024 of a target word. Indeed the raw coordinates at $i,i+1024$ are the inverse two-by-two transform of the two field coefficients at $i$. Both inverse coefficients are nonzero and different lanes are independent.

## A local test on the root

These are sufficient tests bounding the probability of missing the projections. They apply before observing the tape. For each of **any three fixed** late blocks, take every nonempty subset $J$ of at most four rows of its nine-row window. Checking all five gives the sharper five-block bound. The sufficient conditions below can differ between subsets.

For $r\in J$ and $0\le j<256$ write
$$
 256r+j-16768=11 i(r,j)+u(r,j),\quad 0\le u(r,j)<11.
$$
The entry of $S_1$ at $(r,j)$ is slot $u$ of the eleven balanced radix-eight slots of $T_0[i]$, with [eight layers per slot](../localspan/signed.md#unsigned-classes). Let $I$ consist of the indices $i$ used in these **whole** rows. Choose $j_r$ with $u(r,j_r)=0$. No other row of $J$ has slot zero there since $256$ is invertible modulo 11 and the rows span at most eight steps. In particular the columns are distinct. The first eleven positions always contain one candidate per row. Other positions are allowed.

Require the following linear repair in both fields. Each $j_r$ must vary freely while preserving $T_0[I]$, using compensation in columns 256 onward and, optionally, head columns $j$ with $u(s,j)\ne0$ for **all** $s\in J$. This is a column-span test on $M[I,:]$. Fix one repair for each pivot in each field. On the affine tape fiber the map to $T_1[J]$ has a square minor whose column for $r$ equals column $j_r$ of $S_1[J,:]$ plus the fixed combination of the head compensation columns. Its diagonal uses slot zero exactly once per row. All other entries and all corrections use nonzero slots. If it is invertible in both factors, CRT and equal fiber sizes give the desired uniform rows. This step needs no knowledge of $T_0$ outside $I$.

**Only for counting the bad minors**, return to the original unconditioned uniform tape. The following alternatives establish small exception bounds. The minor can use a different repair in each field. The counts below allow up to $2\cdot4\cdot5\sum_{d=1}^4\binom9d=10200$ in total degree, including both factors, and already include the factor 1.009 for earlier selection.

## Small changes in one tape direction

Let $L$ be the distinct root row types used by a slot zero on the diagonal. Merge exactly equal rows of $M$, leaving opposite rows separate. Let $B$ collect any remaining types used in the minor including its head repair. Choose a tape direction $v\in R^{2560}$ such that $Mv$ on these types has the following values.

* For $i\in L$ the slope $s_i$ is a nonzero scalar $\sum_{a=0}^7 d_{ia}8^a$ with integer increments satisfying $\sum_{i,a}|d_{ia}|\le7$.
* For $i\in B$ the slopes are integers $s_i$ satisfying $\sum_{i\in B}|s_i|\le65536$. They can all be zero. Rows never used in the minor impose no restriction on $Mv$.

This is a small linear image test. For example the direction can be one ordinary tape entry. More generally it can be any combination solving these equations. It has no connection to the repair directions above. In particular it can change the images whose values will later be observed.

Generate the uniform tape as $U'+vY$, with independent uniform tape $U'$ and uniform $Y\in R$. Keep $U'$ and all but the first 256 coefficients of $Y$ fixed. In the first group of 256 words of $T_0[i]$ each word is $c_{ih}+s_i y_h$ with $y_h$ uniform modulo $q$. The other groups are fixed. Slot zero contains exactly the first eight digits of this group.

For each lane $h$ order $y_h$ from zero through $q-1$ and retain adjacent steps with the following properties.

* For a diagonal type the centered word changes by $s_i$ without wrapping and each of its first eight balanced digits can increase by $d_{ia}$ without leaving $[-4,3]$. Then higher digits stay fixed by uniqueness of the balanced expansion. There are at most $|s_i|$ failed wrap tests. Each digit costs at most $|d_{ia}|2^{29}$ failures since the centered alphabet lies in an interval of length $2^{32}$ and the digit is uniform there. Here the nonzero slope permutes the field.
* For the remaining types require just the digits above the first eight to be unchanged. A unit step can fail only at a boundary of an $8^8$ interval of balanced residues or a centered wrap. There are at most $256+1$ such boundaries around the alphabet. A nonzero slope costs at most $257|s_i|$ edges by summing over the unit steps. A zero slope costs nothing.

Hence each lane splits into at most
$$
 b=1+7(2^{29}+8^7)+257\cdot65536=3789619201
$$
runs. On a product of runs all off-diagonal terms and repair corrections are fixed. The diagonal changes along one common field variable $z=\sum_{h<256} y_hX^h$ with row multiplier $\sum_a d_{ia}X^{256a}$. This is nonzero in either field. Indeed after reduction each coefficient has the form $a\pm983270775b'$ with $|a|,|b'|\le7$. Vanishing implies $a^2+(b')^2=0\bmod q$, hence $a=b'=0$. The degree-1,024 basis makes the map into $z$ injective on the 256 varying coordinates.

After scaling each row, the determinant zeros are therefore roots of the characteristic polynomial of a fixed matrix on this product of runs. The number of bad inputs there is at most $|J|$ by [arrowMinor](FourRows.lean). Summing over runs gives $|J|(b/q)^{256}$ per minor per field. This counts the small runs as well. Conditioning on any particular run and assuming it is large would be invalid. The reached exception for **all** the tests is below $2^{-32}$.

If only the units digit varies on the diagonal with $\sum_L |s_i|\le4$ and $\sum_B |s_i|\le8$, replace $b$ by $1+4(2^{29}+1)+257\cdot8$. The resulting exception is below $2^{-242}$.

## Two other sufficient conditions

**Independent types up to sign.** Suppose the diagonal rows of $M$ are nonzero, and the nonzero row types appearing in the minor, after identifying signs, are linearly independent in each big field. Set the slot-zero symbols of all active types to one and all other symbols to zero. This makes the minor the identity even if the repair has head terms. Equal rows share symbols. Opposite rows have distinct formal symbols. The [signed slice count](../localspan/signed.md#two-directions-for-a-signed-class) therefore applies to a nonzero polynomial of degree at most four. The reached exception is below $2^{-64}$, or $2^{-498}$ if no opposite types are present. When using the first eleven columns and entirely external repair the minor involves at most eight images, even though many more images are later held fixed.

**Periodic rows.** Suppose $M$ has period $p\in\{1,2,4,8\}$ in its rows, at least one nonzero row, and columns 256 onward span its column image in both fields. Then the 256 head entries remain free after fixing all of $T_0$. The late slots have period $11p$. The step of 256 has order 11, and all $11p$ positions occur within the 256 entries. By [the integer norm argument](../shiftprice/modes.md#ten-late-rows-even-after-the-early-products), the absence of any nontrivial character in either field would make every eleven-slot orbit constant in its integer coefficients. The slot stream would have period $p$. The eleven slots of a single nonzero row image would then have at most $8^{2048p}$ possibilities. That image is uniform on $q^{2048}$ possibilities, since a nonzero short root slot is nonzero in both fields by the same sum-of-squares test. Thus the entire exceptional event costs less than $2^{-16383}$ including selection. Otherwise all ten nontrivial characters occur. A dependence of nine consecutive shifts would give a nonzero polynomial of degree at most eight with ten distinct roots. This proves the simultaneous nine-row projection for each block.

## Scope and controls

For **every** $1\le k\le1024$, take the scalar matrix $M[i,j]=1+{\bf1}_{j=1408+(i\bmod k)}$. The constant column at 2559 and the tagged columns span the $k$ row classes, so the rank is exactly $k$ and pivot changes are repairable. The radix-128 digits are admitted since $2\sum_{a=0}^4 128^a<q/2$. Varying one untagged setup entry gives slope one everywhere. The small-integer bound applies. Another class allows arbitrary admitted coefficients outside a free strip of eleven zero columns among the first 256 and one common unit column at the diagonal types. For the latter class also require the stated bound on the other slopes, for example by using a constant unit column throughout. This can include arbitrarily many zero rows away from the pivot types when the remaining slopes are zero or small.

The [three integer examples](../response/fixture.py) have external repairs and the small-integer bound, including the repeated multiplier pattern $-1,1,2$ after merging equal types. The [three periodic examples](../reference/profiles.cpp) use repeated five-column blocks and have the periodic bound. [projection.py](projection.py) verifies the counts and the local strip geometry. [The executable control](layout.cpp) additionally checks all 5,248 cells of rows 68 through 108 in each reconstruction, then tests the first eleven columns of the nine rows of each block by elimination in both degree-1,024 fields. [All 60 ranks](layout.log) equal nine. The counts above establish distribution statements under structural assumptions. The six fixed runs test implementation and indexing.

These sufficient conditions do not exhaust the local test. An arbitrary root can even have zero late bands. For an all-zero root all late T1 products are fixed and the rank test necessarily fails. The actual covariance can still vanish. A bound on the frequency of success of the projection alone for every root would be false.

## Seven more blocks before the setup is exposed

The same estimate can use **three blocks out of twelve**. Blocks 16 through 22 read rows 4 through 60 in the same formula for $x$. The [corrected responses and ordinary openings](../localspan/proof.md#inputs) in these rows are fixed given the setup-independent coins of a prospective L0 draw and the fixed request. Restrict to a passing L0 response so that its six-digit decomposition exists. This response test is on those coins and the root. Remove setup-dependent restrictions on the nonnegative integral. Apply the same $P,O$ rank test to each of the seven early blocks with **no** $T_0$ observations. Which of them work for a given term is now known before exposing any tape. Every late-block estimate also holds with these coins fixed.

Let $e$ be the number of successful early tests for the term capped at three. Take those $e$ in a fixed order. If at least three total tests succeed, choose any $3-e$ successful late blocks. Drop all other factors. For the three retained factors $x_i=f_i^p$ use AM–GM on $a x_i^3$ for early factors and $b x_i^3$ for late ones, with $a^eb^{3-e}=1$. Add all unselected successful late terms on the right with the same coefficient, omitting them for $e=3$. Each of the five potential late charges now only needs its own projection. Each early factor is fixed in the choice of indices, although its value is random under the tape.

| $e$ | $a$ | $b$ | $(ea+5b)/3$ |
|---:|---:|---:|---:|
| 0 | 1 | 1 | $5/3$ |
| 1 | $16/9$ | $3/4$ | $199/108$ |
| 2 | 2 | $1/4$ | $7/4$ |
| 3 | 1 | 0 | 1 |

In the last row there are no late factors in the product. The [three product inequalities](FourRows.lean) and [arithmetic checks](moments.py) give a common overhead of $199/108$ in place of $5/3$. Average the prospective L0 coins only after bounding by this maximum. There is no sum over four disjoint cases and no multiplication of probabilities from different blocks.

Consequently [the residual calculation](residual.md#integrated-inequality) can take $d=(199/108)D$ and threshold 34 for sign terms. It then pays only on terms with fewer than three successful tests across **all twelve** and insufficient direct attenuation. The estimate on such terms still has to be integrated for unrestricted inputs. The [recorded early ranks](layout.log) use only the first eleven columns of each nine-row matrix. A rank below nine there is inconclusive for the individual term tests on up to four rows and all 256 columns.

For the reconstructed `field` and `separate` requests the early matrices alone certify at least three entire blocks. All seven minima are nine for `field`, and the last three are nine for `separate`. This gives the projection for every required term conditional on those particular prospective L0 values, even without using the five late projections. This conclusion concerns the earlier coins on the one-proposal space. It does not give the probability of obtaining such L0 values under the actual search.
