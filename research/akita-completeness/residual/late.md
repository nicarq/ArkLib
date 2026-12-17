# Retaining fewer root images by randomizing the ordinary compression products

## An obstruction and a result

Use the [fixed experiment and notation](aligned.md#what-the-test-proves). Consider the scalar root whose column $j$ is the all-ones vector $u$ plus $e_j$ for $0\le j<1024$, and $u$ afterwards. All its digits are one or two, so the centered words are admitted. For $s=\sum_j U_j$ the root images are $T_0[i]=s+U_i$. Conditioning on all of $T_0$ fixes **every difference** $U_i-U_j$ for $i,j<1024$. See [sameDifference](Late.lean).

Once the block 15 source has also been fixed, the ten T2 outputs can only vary together. Each row multiplies the same source against 64 consecutive big addresses below 640 in the same order. The variation in those addresses is the same big polynomial at every index. The joint linear image thus has dimension at most 128 instead of 1,280. Full surjectivity on those observation fibers is impossible for this honest input, irrespective of the masks. This refutes a proof strategy, with no lower bound on the actual probability of rejection.

**Result.** For this input, and every root satisfying the tests below, the [same joint tails](aligned.md#what-the-test-proves) hold at the original proof size. The key is to use late setup coordinates to integrate out the eight ordinary B0 products. The actual prover continues to compute them from its original tape. The replacement is only for the marginal probability involving the ten block 15 outputs on one proposed history, before applying the first-passing comparison. In particular we cannot use the replacement to analyze any additional statistic that reads the changed setup positions directly.

## Sufficient tests

Use $F=\mathbb F_q$ and $R=F[X]/(X^{2048}+1)$ as before. Fix all tests before setup or masks.

1. The 272 rows of $M$ indexed by $128b+s$ for $0\le b<8$, $94\le s<128$ are independent over each of the two big CRT fields.
2. With $L=\{1408,\ldots,2559\}$, take the span of $M[:,L]$ over **the base field**, viewing each column as a vector of 1,024 polynomials with all coefficients retained. Adjoin columns 1,034 through 1,407. Let $t$ be the dimension increase. Require $t\le77$ in the scalar case or $t\le46$ in the general case. Using only rank over a CRT field here can lose the ordinary, unreduced response relation.
3. Use an active anchor $k$ with $256\le6k\le6k+5<512$. Put $H_a=64a+\{36,\ldots,43\}$. For $N=M[709,\ldots,1023\,;\,*]$, sum the rank increases of $N[:,H_a\cup L]$ over $N[:,L]$ in the two big CRT fields and add ten when $a<4$. Call this $m_a$. Require $m_a\le14$ for scalar roots and $m_a\le10$ for general roots.

The example above has independent first 1,024 columns and rows on that square submatrix, since $1025\ne0$ in $F$. Test 1 follows. All the columns of test 2 equal $u$, so $t=0$. Use $k=50$. On the rows of $N$, every column in $H_a$ equals $u$ restricted to those rows, giving $m_a\le10$. This example fails the previous full-root approach even though it passes the 84-column test.

## Obtaining directions that preserve all the other required observations

Keep one proposed draw at each earlier stage. The [ordinary B0 compression layout](../moving/history.hpp#L113) uses width-256 pieces numbered
$$
 P=\{88s+11c+d:94\le s<128,\ 0\le c<8,\ 0\le d<10\}.
$$
There are 2,720 such pieces. They occupy big setup addresses 1,034 to 1,407. For each piece $p$, let $x_{p,b}$ be its width-256 B0 multiplier for product $b$, and $e_p$ its ordinary D0 multiplier. The B0 multiplier is plane $d$ of chunk $c$ of $T_0[128b+s]$. The opening multipliers are fixed before setup.

Take coefficients $v\in F^P$. Impose two linear requirements which do not use the tape.

* For each of the eight offsets $l$ modulo eight, the column combination
$$
  \sum_{p\equiv l\bmod8} v_p M[:,\lfloor p/8\rfloor]
$$
must belong to the base-field span on $L$. This costs at most $8t$ independent constraints. Choose scalar correction coefficients on $L$ separately at each offset, making the full column combination zero.
* Require $\sum_p v_p e_p=0$ as an ordinary polynomial. This costs at most 256 constraints. With scalar root entries the [ordinary point calculation](../moving/points.hpp#L77) places the four coordinates at indices 0, 64, 128 and 192. All other positions have zero digits. Four constraints then suffice.

Write $C$ for the span of the constraint columns in $F^P$ and let $d_*=\dim C$. Thus $d_*\le620$ for scalar roots or $d_*\le624$ in general. Choose corrections linearly once on the allowed coefficient space.

For any $0\le h<256$ vary piece $p$ of the tape by $v_p X^h$, together with its corrections in the same offsets on $L$. The root image change is zero because each offset uses an exact column identity. The ordinary L0 response quotient is also unchanged. Indeed $Z_j=\sum_i m_i M_{ij}$ in $R$, hence the same scalar column identity makes the combination of $Z_j$ zero in $R$. Its canonical coefficient vector is therefore zero. Since every term of that identity is multiplied by the same monomial $X^{256l+h}$, the ordinary sum vanishes before reduction. The D0 product stays fixed by the second requirement, and D0 and B0 never read $L$. None of the first five T1 multipliers or the first 640 setup entries change. After this variation the change in ordinary B0 product $b$ is exactly
$$
  X^h\sum_{p\in P}v_p x_{p,b}.
$$
Its multipliers are unchanged because $T_0$ was held fixed.

## Why the eight products admit independent shifts

Put the 256 coefficients of each of the eight $x_{p,b}$ side by side to form a $2720\times2048$ matrix $D$. If its columns are independent modulo $C$, the map $v\mapsto D^T v$ on $C^\perp$ is onto. The [completeDirection](Late.lean) rank lemma proves this implication in terms of the joint constraint and readout map. Use $h=0$ for degrees 0 through 254 and $h=255$ for degrees 255 through 510. [shiftCover](Late.lean) checks that these two ranges cover every ordinary coefficient. Superposing two variations realizes an arbitrary change of all $8\cdot511$ output coefficients.

In the real proposal, the 272 selected images are jointly uniform by test 1 and equal fiber sizes. Their raw words are independent. The lowest ten digits in base eight determine the residue modulo $8^{10}=2^{30}$. Each string has at most four centered lifts, so comparing to independent uniform digits from $-4$ through 3 costs at most
$$
 \rho=(2^{32}/q)^{272\cdot2048}<1.014.
$$
This comparison is made before conditioning on any root image. On the independent grid, expose the 2,048 columns in order. Given the preceding $j$ columns, their span together with $C$ has dimension at most $d_*+j$. By [gridStep](Late.lean) and [gridCount](../retained/RowSpace.lean) it contains at most $8^{d_*+j}$ grid vectors. Union bounding over first failures gives
$$
 p_{\rm rank}\le\rho\cdot2048\cdot8^{-(2720-d_*-2047)}<2^{-135}.
$$
The [exact check](late.py) uses $(1-x)^n\ge1-nx$ on the reciprocal of $\rho$ and the final codimensions 53 and 49. This calculation uses the rank of the fixed constraints only. It does not count their possible values as extra random guesses.

## A replacement for one local statistic

Let $B(U)$ denote the eight actual ordinary B0 products. On a tape passing the rank test, choose a correction $\Delta(U,y)$ realizing any requested increment $y$ by the construction above. Make the choice a deterministic function of the unchanged root images, fixed coins and $y$. On a failed rank test set $\Delta=0$. For every $y$, the map $U\mapsto U+\Delta(U,y)$ is a permutation. The correction is constant along its own shift, so equality of two shifted tapes forces equality of the shifts and of the original tapes.

Form the local statistic using a candidate ordinary compression vector $z$ in place of $B(U)$. It only needs the following additional data.

* The direct source for $E_1[96],\ldots,E_1[109]$ begins at big position $96\cdot256$. The $T_0$ digits start at 16,768. The difference is $11\cdot709+9$. Thus only rows 709 through 1,023 occur directly, up to the nonlinear suffix at 28,032. See [sourceStart](Late.lean).
* The suffix uses the root response quotient, the ordinary B0 and D0 results and the adaptive binary chains. Compute those chains with $z$, D0 and the unchanged first 32 tape entries. All of these inputs, except the supplied $z$, are invariant under the shift.
* The five early T1 images use the unchanged first 256 addresses. The ten outputs use the unchanged first 640 addresses, the same fixed query and the block 15 source just assembled.

Consequently, for the local event indicator $f(U,z)$ multiplied by the good-rank indicator, one has
$$
 f(U+\Delta(U,y), B(U+\Delta(U,y)))=f(U,B(U)+y).
$$
[replaceOnGood](Late.lean) sums this identity over all tapes and increments. The average of $f(U,B(U))$ equals the average with an independent uniform $z$. Charge $p_{\rm rank}$ for the other tapes, then drop the good indicator on the independent side. No independence conditional on good rank is claimed. [Two small finite checks](late.log) also exhibit why a statistic reading a changed coordinate would violate this argument.

## The remaining observation space

In the comparison experiment fix the independent compression results. Retain only $NU$, the five early whole products, D0, the ordinary response quotient if needed, and the two binary chains in their original order. These are affine observations with multipliers fixed at each step by earlier observations. They determine the block source. Conditional on their values the possible tapes are uniform on that affine space.

For a nonzero output functional on row $a$, restrict its pullback to $H_a\cup L$ and then to the subspace supported on $H_a$. Only row $a$ acts there. Binary products do not reach these addresses. Apply the [dimension and paired-space calculation](aligned.md#counting-on-the-shared-tape) with $N$ replacing $M$. The whole contribution costs $1024m_a$, or $512m_a$ on the one-factor intersection. The remaining ordinary charge is $c=511$ for scalar roots and $c=2558$ otherwise. There is no B0 term in this observation space.

The resulting list is fixed by the root and coins. The raw image $T_1[1]$ is uniform before the observations on a passing L0 draw except for the [anchor event](../fifteen/argument.md#root-conditions-that-suffice) of joint cost at most $2^{-128}$. Thus the per-row failure estimate is
$$
 q^{-2048}(q^{128}16^{1024m_a+c}+2q^{64}256^{512m_a+c})<2^{-2051}.
$$
Add $p_{\rm rank}$ and the anchor cost, then union over the ten row tests. Applying the usual block moment and transfer gives
$$
 \Pr[J\land E_{136}>5958000]\le
 2^{-90}+1.009(2^{-95}+2^{-135}+2^{-128}+10\cdot2^{-2051})<2^{-89}.
$$
The [archived scalar reconstruction](history.log) checks all 1,023 root differences relative to row zero and computes rank 4 for the ordinary opening columns and 2,052 after adjoining $D$. In this example $t=0$. The numerical replay confirms the actual matrix dimensions. The probability claim uses the grid calculation.

## Dependent rows and identical bands

One can reduce the number of independent images required. Partition the eight bands by **exact equality of all 128 root rows in order**, discarding identically zero bands. Let $r\ge1$ count the classes. Each class yields identical B0 multipliers, including their carries, on every tape. Work with one product per class. Expand back by copying the same product to each member and filling the zero bands with zero before computing the binary chains. Randomizing duplicate products separately would give the wrong distribution.

Choose a common subset of $k$ positions in 94 through 127 before any draws. Require independence only for the $rk$ selected rows of the representatives, in both factors. Use only their $80k$ pieces. Keep the same base-field column test, or compute $t$ on just the big addresses used. If $e$ is 4 for scalar roots or 256 in general, require
$$
 80k-(256r-1)-8t-e\ge49.
$$
The matrix now has $256r$ columns. The density comparison costs at most the previous amount, since $rk\le272$. The last column has conditional codimension at least 49, giving the same $2^{-135}$ bound. Test 3 and the observation argument are unchanged. No union over choices of subset is needed because it is fixed from the root.

The [exact counts](subsets.log) allow 27 positions with $t\le7$ in the eight-class scalar case, or 30 with $t\le6$ for general roots. At $t=0$ one class needs only four scalar positions or seven general positions. The inequality is sufficient. It does not give a necessary minimum for successful compression.

For a concrete scalar input take five equal bands with row $s$ equal to the all-ones row plus a one in column $s$ for $0\le s<128$. Make the last three bands zero. The rank is 128, every column is occupied and the rank after position 639 is one. The global rank test fails. On $J_0$ the aligned test fails too, since all 16 selected columns add independent directions relative to the constant suffix. In the new test $N=0$, $t=0$, and column 50 is active. Positions 94 through 97 in one representative are independent by their $4\times4$ all-ones-plus-identity minor. The last codimension is $320-255-4=61$. The [Python control](subsets.py) checks the class partition, support and dimensions. This example has no separate C++ replay.

## Remaining limitation

The replacement preserves the statistic of block 15 only. Conditioning on previously accepted draws, on the full transcript, or on other outputs that use a changed tape coordinate can invalidate it. The first-passing transfer is applied to the original event after bounding its single-proposal probability. The other 126 images enter by a union bound on the original experiment. General linear dependences between bands need not survive taking digits. The tests also require enough late columns to permit the compensations.
