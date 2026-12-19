# A covariance bound before any eligibility test

Fix one block $b$ among 24 through 28 before the tape. Its nine possible rows are $8b-124$ through $8b-116$. For each nonempty subset $J$ of at most four of these rows, let $I$ collect all $T_0$ images used in their full width. For $r\in J$ and $0\le j<256$ the [assembly](../moving/history.hpp#L120) gives the image and slot by
$$
 256r+j-16768=11i(r,j)+u(r,j),\qquad 0\le u<11.
$$
Call an image inactive when its root row in $M$ vanishes. Work in each of the [two field factors](../retained/argument.md#scope) $K_\pm$ with $X^{1024}=\pm983270775$. A nonzero root row gives a uniform marginal $T_0[i]$ in the big ring. Indeed a nonzero entry has coefficients in $[-64,63]$. A projected coefficient pair satisfying $a\pm983270775b=0$ modulo $q$ would give $a^2+b^2=0\bmod q$ and hence $a=b=0$. So a nonzero entry is invertible in both fields. This argument will also distinguish projected slots with coefficients in $[-4,3]$ by applying it to differences.

## A private slot in each relevant row

For each $J,r\in J$ take a nonempty set $C_r$ of columns in row $r$ belonging to one active image $i$. Require every other row of $J$ in these columns to read inactive images. Require a fixed vector in the kernel of $M[I,:]$ in each field with nonzero restriction to $C_r$ and all other changes confined to the following columns.

* Columns at least 256.
* Head columns where all rows in $J$ read inactive images.

The vectors can differ across fields. Rank strictly below $|C_r|$ on $M[I,C_r]$ already suffices. This is a test on the fixed root, without observing any image values.

Along this variation the change in $T_1[J]$ has only one possible nonzero component. Its multiplier is a fixed nontrivial linear combination of slots of the single uniform image $T_0[i]$. Count the zero event **before** fixing $T_0[I]$. Choose one of the eight native layers of a slot with nonzero coefficient. Hold all raw groups except that group of 256 words fixed. Partition by the other ten planes of its words, in at most $(8^{10})^{256}$ ways. On each part, changes in the remaining plane are distinct in the field because they are a degree below 256 polynomial times a nonzero power of $X$. The [slot count](../localspan/signed.md#unsigned-classes) therefore gives at most one zero per part and probability at most $(8^{10}/q)^{256}$ per field. Dependence with other images is unrestricted.

For all five possible blocks, all subsets and the two fields a union bound including the earlier factor of 1.009 gives
$$
 1.009\cdot 2\cdot5\cdot837(8^{10}/q)^{256}<2^{-498},
 \qquad 837=\sum_{j=1}^4 j\binom9j.
$$
Only the required tests need to be included. Outside that common exception, after fixing the necessary images, the variations give every row direction in both factors. CRT and equal fiber sizes imply full uniformity of these $T_1[J]$ rows and thus full local word rank for each term. If the test uses one block and all nine rows at once, the factor $5\cdot837$ is replaced by 9, giving $2^{-507}$.

## Arbitrary contents of nine separated rows

In the chosen nine-row window allow exactly one full active eleven-slot image in each row. The nine sets of eleven head columns must be disjoint. All other images read in the window are inactive. Every admitted nonzero choice of the nine root rows is allowed. Images outside the window impose no conditions. [Five placements](sparse.log) exist. The test allows full reuse of a single root row, even if it is supported entirely within the first 256 tape entries. In all cases the local root rank is at most nine, giving a nontrivial kernel on each set of eleven columns.

There is a sharper count here. Failure of every kernel direction on one set requires its eleven projected slots to belong to a fixed row span of dimension at most nine. At most nine pivot coordinates determine the tuple in the span, with at most $8^{2048}$ values per pivot. The whole tuple determines the original uniform image by short-coordinate injectivity and recomposition. The combined reached exception is at most
$$
 1.009\cdot2\cdot9\,8^{2048\cdot9}/q^{2048}<2^{-10235}.
$$
This uses no independence between the nine images.

## Bound and controls

With $D=(2^{32}/q)^{128}$, put $f(p)=\sqrt{Dp}$. Using the [one-block estimate](projection.md#selection-and-averaging) before imposing $G$ gives the two budgets
$$
 \begin{aligned}
 J_0 &= T^2 f(2^{-123})+2TH f(2^{-103})+C^2 f(2^{-66}),\\
 M_0 &= T f(2^{-123})+H f(2^{-103})+C f(2^{-66}).
 \end{aligned}
$$
For every term involving $F$ choose a low target of that factor. Pure parity uses its own count. The integrated joint expectation in modulus is at most $1.009 J_0$ outside the common exception, by Cauchy and the pair expansion. The second norm of each mean there is at most $\sqrt{1.009}M_0$ by the triangle inequality. The absolute covariance on the exceptional set is bounded by $2T^2$ in unscaled units. The [calculation](price.log) yields, for every distinct pair in either class,
$$
 \boxed{\displaystyle \int_{R_2}|\operatorname{Cov}_h(U_j,U_l)|\,d\Pr
 \le\frac{1.009(J_0+M_0^2)+2T^2\cdot2^{-498}}{10^{12}}
 <5.52\cdot10^{-13}.}
$$
No eligibility or price test is used. This also makes the [new residual](residual.md#average-with-the-actual-price-weights) negligible for these classes. With full local projections outside the common exception, $\Xi_*\le c_{\max}^2 T^2 2^{-498}/(r_{\min}10^{12})<2^{-474}$.

[The two controls](witness.log) use the first placement and repeat the same nonzero scalar row on root column 9 or 2559. [The staged script](witness.sh) verifies the corrected assembly and changes the input-length guard from 56 entries to nine in its scratch copy. [The layout check](witness.cpp) reconstructs the earlier draws and checks the images and cell placement. Each cell has at most two live candidate blocks on these draws. The earlier requirement of three cannot apply. On both draws **all 1,024 cells** have fewer than the 19 active blocks required by eligibility. This is why the covariance estimate was derived before imposing that filter. The examples check indexing and sparsity. They give no frequency estimate for eligibility or L3 success.
