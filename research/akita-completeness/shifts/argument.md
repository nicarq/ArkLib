# Uniform windows under a reused setup

## Experiment

Use the [previous experiment](../retained/argument.md#scope) and the [corrected radix choices](../reference/model.py). The root and query are independent of setup and honest coins. Work on the direct fp32 dense 30-variable schedule with one group and one chunk, no offloading, and independent ideal outputs at fresh labels. Start with a uniform scalar tape reused at repeated addresses and one proposal at each of the first three levels. Fix the early setup-independent coins including the L0 draw and restrict to L0 draws passing their coefficient check. We later restore the setup word law and the first passing proposals. This addresses [averaged completeness](../refs/akita.txt#L4526), with no conditioning on a given successful transcript.

Set $q=2^{32}-99$, $F=\mathbb F_q$, $N=2048$ and $R=F[X]/(X^N+1)$. The first 2,560 setup polynomials $U$ give $T_0=MU$ for the fixed root digit matrix $M$. Each nonzero row has a short unit by [the two-factor argument](../carry/argument.md#local-linear-observations). Thus any one active $T_0$ image is uniform on $R$. Two such images can be equal.

In the physical witness $S_1$, the first 16,768 slots of length $N$ are fixed by the early coins and inputs. They contain the base-8 L0 response and partial-opening digits. Then $T_0[i]$ supplies eleven slots starting at $16768+11i$. The first 256 setup polynomials are reused in each $T_1[r]$, the inner product with the 256 entries of $S_1$ row $r$. We only use $r<109$ to avoid the nonlinear suffix.

## Which rows are active?

Call $r$ live if it contains a nonzero fixed slot or meets the eleven slots of a nonzero **matrix row** $M_i$. This is known before reading the uniform setup. If the test fails then $T_1[r]=0$. Otherwise a whole $S_1$ slot is nonzero outside a small exception. Indeed select any one slot contributed by a live root row. It consists of eight planes of 256 scalars apiece, touching at most two native groups of a single $T_0$ image. Compare their injective base-8 decompositions to independent eleven-digit strings. A specified zero slot has probability at most
$$
 (2^{33}/q)^{512}8^{-2048}<2^{-5631}.
$$
Fixed nonzero slots need no such charge.

For the [ordinary rows](../carry/argument.md#from-t0-to-t1-for-every-fixed-root), the local surjectivity bound costs at most $2^{-5000}$ per row. On good observations the nonzero source gives a uniform $T_1$ image on its local fiber. This covers fixed nonzero rows, a complete active $T_0$ image, any active piece of length at least two, and the multiple-active-piece case in that argument. The exceptional geometry is a sole active piece of length one. By the [enumeration](window_rows.py) it occurs only at rows 67, 74, 78, 85, 89, 96, 100 and 107, with no other fixed inputs there.

## The boundary row

For a single active slot $j$, its multiplier $s$ consists of eight successive digit planes of one group $x$ of 256 uniform field words. These are the first eight or last eight planes within a group. The [order of the digits](../law/prefix.hpp#L10) is important. Expose only $x$. It is a linear observation of the shared tape. Conditional on $x$, $T_1[r]=U_j s$ is a linear expression in the remaining setup, with $s$ fixed.

Fix a window of $w=1024$ consecutive output coefficients. If the output map is not onto on the kernel of the observation, a nonzero functional on the window pulls back into the observation row space. This follows by factoring the functional through the observation, as in [rankLoss](Fiber.lean), and extending it linearly from the range. Identify the ring dual with $R$ using the constant term of the product. This pairing is nondegenerate since pairing with $X^{-i}$ reads coefficient $i$. A functional on the window has multiplier $g$ supported on $w$ consecutive reversed exponents. Up to an invertible monomial it is a polynomial of degree less than $w$.

Restrict the pullback to the $U_j$ coordinate. It follows that
$$
 s g\in L \quad\text{for some nonzero window multiplier }g,
$$
where $L$ is a **fixed** subspace of $R$ of dimension at most $h=256$. Enlarge it to exactly $h$ if needed. It is fixed by the linear observation map, independently of the observed value. This argument permits $x$ to be a projection of $U_j$ itself. A loss of rank on the true fiber implies the displayed condition, which can be weaker.

### Dimension

Pass to an algebraic closure of $F$ to count the exceptional multipliers $s$. The quotient splits into $N$ scalar coordinates by evaluation at the distinct roots of $X^N+1$. If $g$ vanishes at exactly $j$ roots then $j\le w-1$. Fix those roots. Their evaluations are independent conditions on $g$ by Vandermonde interpolation, including the common invertible monomial. The projective parameter space of these $g$ has dimension at most $w-1-j$.

Multiplication by such a $g$ has kernel dimension $j$. Its inverse image of $L$ has dimension at most $h+j$ by rank-nullity. The [preimageBound and incidenceDimension lemmas](Fiber.lean) check the linear algebra and dimension sum. For each stratum of $g$ the incidence set of pairs $([g],s)$ thus has dimension at most $w-1+h$. One can see this by subdividing according to the nonzero elimination minors and using at most $h+j$ free scalar coordinates in each fiber. Taking the finite union and projecting cannot increase that bound. The exceptional set is closed since it is the rank-drop locus of the map $g\mapsto sg\bmod L$. Its dimension is at most **1,279**. Counting only $F$-rational unit multipliers in this dimension argument would miss components over the algebraic closure.

### Degree

Write $m=N-h=1792$. In fixed bases the last map is an $m$ by $w$ matrix $A(s)$ linear in $s$. The variety of $m$ by $w$ matrices of rank below $w$ has degree at most $\binom{m}{w-1}$. Here are details of the bound.

The rank-$r$ stratum has dimension $r(m+w-r)$ by choosing an invertible $r$ by $r$ minor and filling its rows and columns. The other entries are determined. The rank-deficient variety is irreducible by parametrizing products through a space of dimension $w-1$. Its projectivization has codimension $c=m-w+1$. A general projective $c$-plane meets it in finitely many points of rank $w-1$, avoiding the strictly lower strata. At each such point there is just one projective kernel vector. Parametrize the plane by $t$ in projective $c$-space. The equations $A(t)g=0$ for the generic plane of matrices are $m$ bilinear equations in $t$ and $[g]$. Their common solutions are a finite linear section of the Segre embedding of $\mathbb P^c\times\mathbb P^{w-1}$. Its degree is $\binom{m}{w-1}$, obtained from the leading coefficient of $\binom{n+c}c\binom{n+w-1}{w-1}$, the dimension of its degree-$n$ homogeneous coordinate space. See the [Segre calculation in the Harvard algebraic geometry notes](https://people.math.harvard.edu/~landesman/assets/harris-undergrad-algebraic-geometry-notes.pdf#page=143).

For the actual map $s\mapsto A(s)$, take the product of the rank-deficient variety with the affine space of $s$ and intersect with the linear graph of $A$. Adding free affine coordinates preserves degree by taking a cone on projective closure. Cutting with a hyperplane does not increase the sum of degrees of the components. Carry components contained in it unchanged and apply [Bézout’s inequality, Theorem 2.2](https://www.ias.edu/sites/default/files/math/csdm/08-09/zdvir_extractors_for_varieties.pdf#page=7) to the others. Iterating and identifying the graph linearly with the $s$ coordinates gives the same degree upper bound for the exceptional set, even if the matrix entries have dependencies.

### Counting digit strings

An algebraic set of dimension at most $d$ and sum of component degrees at most $D$ has at most $D B^d$ points on a product of alphabets of size at most $B$. Sum over irreducible components. At dimension zero use the degree bound. Otherwise choose a coordinate nonconstant on the component. Slice at each of its at most $B$ possible values. Dimension falls by one, and the sum of degrees on each slice is at most the previous degree. [gridSections](Fiber.lean) proves the finite induction given these slicing bounds.

The eight planes of $s$ use an alphabet of size eight with 2,048 scalar positions. Comparing the 256 input words to full 11-digit strings costs $(2^{33}/q)^{256}$. Integrating over $x$ before imposing any later restrictions, we get
$$
 \Pr[\text{rank loss on this half}]
 \le (2^{33}/q)^{256}\binom{1792}{1023}8^{-769}
 <2^{-290}.
$$
On a good $x$, translating in the observation kernel gives uniformity of the chosen 1,024 raw words. We use the two halves separately. Simultaneous independence of the halves does not follow. The [rational tests](verify.py) also show that substituting width 1,152 into this estimate yields a number greater than one.

## From a live half to a partial-opening charge

A half of $T_1[r]$ becomes 64 small source polynomials in $S_2$. The [digit-order check](window_rows.py) verifies that their 8,192 logical digits are a permutation of the eight complete planes of the 1,024 raw words. For a good local observation, a nonnegative test of these digits is dominated by the independent full digit law at cost $(2^{32}/q)^{1024}$. Each 128-coordinate packing is invertible over $F$, by the singleton and paired sums and differences in [the implementation](../law/prefix.hpp#L32).

Put $K=\mathbb F_{q^4}$ in the earlier [tensor representation](../excess/argument.md#experiment-and-notation). The small ring is a $K$-space of dimension 32. In the independent digit comparison, the 64 packed polynomials are independent points of this space, with arbitrary dependence among coordinates inside the packed representation. Any fixed proper affine $K$-subspace has $F$-dimension at most 124. Pull it through the invertible packing. It contains at most $16^{124}$ of the $16^{128}$ possible logical inputs by the grid pivot bound. Thus the hit probability is at most $16^{-4}$.

If the 64 points fail to affinely span the space, some 32 of them span all the points affinely. Choose a maximal affinely independent subset and pad to 32 indices. For any fixed 32 indices, expose their points and require that their affine span be proper. The other 32 must all belong to that span. Taking the union over the choice of indices bounds failure for the original half on its local good event by
$$
 p_{\rm span}=(2^{32}/q)^{1024}\binom{64}{32}16^{-128}<2^{-451}.
$$
[affineGrid, fixedBasis and affineUnion](Coverage.lean) check the grid count, product and finite union steps. The product uses independence only in the full digit comparison. In the actual experiment we sum these bounds over the 218 possible halves of the first 109 rows. We never freeze other $T_1$ observations while estimating one half.

For each block of $S_2$, take all differences from its first point and their products by a basis of $K$ over $F$. If even one of its live halves spans affinely, these products span all 128 coordinates. The [earlier partial-opening rule](../excess/argument.md#charges-before-the-point) can then take all 128 coordinates as pivots. Its deterministic charge per digit cell is $224\cdot43/2=4816$. This number is the center used in the previous deviation inequality. The actual partial opening still uses the shared point and can have greater energy.

Block $b$ has slots $1024b$ through $1024b+1023$. Half $a\in\{0,1\}$ of row $r$ begins at $15808+128r+64a$. The [exact placement](layout.txt) gives these consequences.

* Blocks 16–28 consist entirely of halves from rows below 109. On the good event the charge for all eight cells of a block is 4,816 if any contributing row is live and zero otherwise. These 104 charges are now functions of the root, query and early fixed coins alone.
* Block 15 includes nine such halves and block 29 includes one from row 108. A live one gives the same charge in its block regardless of the other entries. Otherwise retain the earlier input-dependent rule there.
* For the remaining blocks retain the original calculation. The probability comparison of the actual partials at their common point is unchanged.

## Activating the low-digit test

For the [previous low-plane moment bound](../mixed/argument.md#comparison-for-a-whole-group-of-low-digits), the selected $T_1$ images need only be uniform in separate local calculations. We can now use rows beyond the 60 fixed response rows. Credit a row if either it has a nonzero fixed slot before position 16,768 or one live $T_0$ image supplies at least two of its slots. For rows $r\equiv4\bmod8$ even one slot from a live image suffices. Those are precisely the rows straddling a 1,024-cell boundary, so the two groups of 64 are already treated separately. In the other seven classes we retain the 128-cell groups and require the full-image marginal. The conservative rule can omit some usable rows.

If two credited rows have the same residue modulo eight, choose two from the class before reading the setup. They supply different L2 masks at the same group of positions. Keep a common event $G$ where the local activation and surjectivity tests hold. This event depends only on the setup and earlier choices, independently of the fresh L2 masks. Let $a,b$ be the magnitudes of the two conditional mask characters at a discarded frequency in the [original argument](../mixed/argument.md#comparison-for-a-whole-group-of-low-digits). For each selected row let $G_i$ denote just its own good local observations. Then
$$
 |\mathbb E[1_G\chi]|
 \le \mathbb E[1_G ab]
 \le \tfrac12\left(\mathbb E[1_{G_1}a^2]+\mathbb E[1_{G_2}b^2]\right).
$$
See [restrictedMasks](Coverage.lean). Each square uses only its own uniform image or half on its own fibers, so the existing bound $1.0001\cdot2^{-91}$ still holds. There is no claim that the two images are independent. In particular, conditioning on the full good event and then assuming either marginal is uniform would be invalid.

For the Fourier comparison include $1_G$ on both sides. The smoothed comparison is nonnegative for the even moments used in the score. Its original upper estimate is still valid by the same pointwise conditional bound before integrating the setup. This gives the original cell cutoff and group tenth norms with one separate charge for $G^c$. As before, extend failed proposals locally, remove unnecessary stopping restrictions from the nonnegative tests before expanding and restore first-passing selection only at the end.

The old eligible classes are a subset of the new ones. To retain either choice, write $F_g$ for the sum of the low penalties on a credited group and $P_g$ for its polynomial majorant from the [earlier calculation](../columns/argument.md#joint-probability-and-stopping). Any subset of whole groups costs at most $\sum_g(P_g)_+$. Its tenth norm on $G$ is at most the sum of the previous group norms by Minkowski and $(P_g)_+^{10}\le P_g^{10}$. The common cell cutoff already charges all credited cells. Thus one may retain the actual energies on a whole group if replacing it would worsen the score. The [replay](results.tsv) simply uses all eligible groups and optimizes whole image blocks as before.

### How many nonzero root blocks suffice?

[Enumerate](window_rows.py) the root indices whose eleven-slot intervals qualify each later row by themselves. A deficient class can have at most one credited row. For each possible surviving row, all root indices qualifying the other rows in that class must be absent. Minimizing the size of this union over the surviving row gives the following counts, using only root support.

| Class | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Required missing root blocks | 96 | 108 | 120 | 120 | 120 | 96 | 96 | 96 |

With at least **929 nonzero blocks**, only 95 can be missing. This guarantees the low-digit comparison at every one of the 1,024 positions with no restriction on rank or placement. The count is sufficient, and 928 can leave a class short under this support-only rule. Additional fixed slots can still qualify it.

Conversely, put a single unit at column zero in each of the eight zero-based root blocks $11,58,104,151,197,244,337,663$. Each crosses a useful boundary in the eleven-slot layout. Together they credit rows 65 through 76, 79, 80, 93 and 94, exactly two in each class. The root has rank one in each CRT component and all eight $T_0$ images coincide. Their repetition does not affect the proof. The [replay](results.tsv) confirms that the old rule finds no eligible low group on this example.

## Counting eligible T2 rows by local rank

There is a second use of the root matrix. For one of the [suffix-free blocks](../retained/argument.md#one-block-at-a-time), restrict $M$ to the row set $I_b$ used there. Let $T$ be a subset of the ten $T_2$ output rows. Define $R(T)$ by summing, over the two **large** CRT fields, the rank of this restricted matrix minus its rank after deleting the setup columns belonging to $T$. Each output row uses 64 big columns. Columns beyond 639 are always retained in the second rank.

The part of the scalar observation row space supported only on $T$ has dimension $1024R(T)$. Indeed restriction to the complementary columns has kernel of this dimension by rank-nullity in each large CRT field. An extension-field row space gives the scalar dual row space by taking the trace pairing. The dimension seen in a given row $a$ is $1024(R(T)-R(T\setminus\{a\}))$, since the kernel is the space supported on the other rows. Further restriction to the first nonzero row and to one small CRT sign can only decrease that dimension.

Repeatedly drop a row with rank decrement greater than $k$. At termination each retained row has projected dimension at most $1024k$. Each deletion spent at least $k+1$ units of the starting rank. [pruneRows](Coverage.lean) checks this finite induction. Use $k=0$ for the response and partial blocks and $k=2$ for the six later $T_1$ blocks. This meets the [earlier row criterion](../retained/argument.md#row-test), offering at least $10-\min(10,\lfloor R(T_{\rm all})/(k+1)\rfloor)$ outputs in this block. All choices precede the setup.

If the root matrix has rank at most one in each large factor, $R(T_{\rm all})\le2$. Hence all ten rows in each of blocks 23–28 qualify. For response and partial blocks there is an additional improvement. If the local matrix is nonzero, choose a column containing a nonzero short entry. The entry is a unit in both factors, and that one column spans the image in each. Keeping it in the complement by omitting at most one output row makes $R(T)=0$. If the column is in the tail, all outputs qualify. A zero local matrix also permits all outputs. Thus the full plan offers at least
$$
 90+6\cdot10+9\cdot9=231
$$
images and the mixed plan at least $90+6\cdot10+3\cdot9=177$. These are within-block guarantees. They do not make 231 outputs jointly independent. The worst-case lower bound carried over for unrestricted ranks is 90.

More generally suppose both large component ranks are at most $r\ge1$. For each nonzero local matrix, start with the same nonzero column in both factors and extend it to a basis of the column image in each. Their union uses at most $2r-1$ columns. Leave these in the complement by omitting only those output rows that contain a required column. This retains at least $(11-2r)_+$ outputs in each response and partial block. The deletion argument gives at least $(10-\lfloor2r/3\rfloor)_+$ in each of the six later image blocks. This yields the following guaranteed minima without any placement test.

| Upper bound on each component rank | Mixed plan | Full plan |
|---:|---:|---:|
| 1 | 177 | 231 |
| 2 | 165 | 207 |
| 3 | 153 | 183 |
| 4 | 147 | 165 |
| 5 | 135 | 141 |
| 6 or 7 | 126 | 126 |
| 8 | 120 | 120 |
| 9 or 10 | 114 | 114 |
| 11 | 108 | 108 |
| 12 or 13 | 102 | 102 |
| 14 | 96 | 96 |
| Unrestricted | 90 | 90 |

These minima only use an upper bound on the two ranks. They follow from the existence of choices made from the root alone. On a particular root one can also check the [previous sufficient conditions](../retained/argument.md#row-test), choosing a single certified set for each block before sampling. The [examples](results.tsv) use explicit available sets, with no claim of maximizing their sizes.

## Probability accounting

The [exact comparison](risks.py) charges a common exceptional mass in the uniform one-proposal experiment of at most
$$
 u_{\rm new}=
 109\left((2^{33}/q)^{512}8^{-2048}+2^{-5000}\right)
 +16(2^{33}/q)^{256}\binom{1792}{1023}8^{-769}
 +218p_{\rm span}+872q^{-256}<2^{-286}.
$$
We allow both halves of all eight possible boundary rows. The last term also excludes an all-zero native 256-word group of a live row, by its uniform half marginal. There are at most $109\cdot8=872$ such groups. All local exceptions are charged on the original experiment before selection. The event removed for one row need never be conditioned on when analyzing another.

For the two [previous plans](../retained/argument.md#two-tests-for-the-same-history), take the extended eligible low groups, any valid fixed image-row offers, and the revised partial-opening charges. For each plan let $V$ be its earlier weighted squared excess, minimized over whole offered image blocks. The optional low-group choice can only improve this. For $J$ reaching L3 and $H$ exhausting the 4,096 coefficient proposals there,
$$
 \Pr[J\land H]\le
 \Pr[J\land V_{\rm mixed}>1080000000\land V_{\rm full}>150000000]
 +8.96324\cdot10^{-7}.
$$

The [transfer calculation](../retained/argument.md#changing-the-setup-law) for at most $2^{23}$ independent distinct setup words, each within total variation $q/2^{64}$ of uniform, has the form $1.009(4u+e)$ before the separate opening exception and L3 attempts. Insert $u_{\rm new}$ inside the same $u$, so the increase is at most $4\cdot1.009\,u_{\rm new}<2^{-284}$. There is no second charge for $e$. [risks.py](risks.py) recomputes the unrounded sum from the prior ingredients before checking the displayed bound. We use the same ideal fresh-label, shared-address and first-passing assumptions. This calculation does not describe a fixed deterministic seed.

What remains is the frequency of large scores. In particular, the earlier weighted response budget still includes middle digits **after the carry**, high digits, low cells in deficient classes and the remaining charges for partial openings. The image budget keeps the actual entries excluded by the local tests. The two groups can depend on the same setup. The L4 distribution after successful L3 selection is another open obligation.

## Sources and reproduction

The [Graphify record](graph.json) contains six searches with matched claim IDs, the frozen graph snapshot, PDF digests and exact local pages. We read the following evidence pages and verified their PDF hashes.

* [Leftover Hash Lemma(s) Over Cyclotomic Rings, p. 5](http://192.168.1.112:8765/v1/papers/2025/1080/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=5) distinguishes exact linear leakage from other forms of auxiliary information. Here the same random tape is used twice. We condition on a fixed linear map and prove a rank bound for its kernel. We do not assume the independence of a fresh hashing matrix.
* [Improved GGM Witness-Encryption Bypassing Rank Gap, p. 17](http://192.168.1.112:8765/v1/papers/2026/2995/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=17) relates short-grid concentration to rank. A grid pivot argument suffices for the packed points. The multiplication matrix of the single-entry case varies with the very digits being counted, so we instead bound the dimension and degree of its bad locus.
* [Succinct Proofs and Linear Algebra, §3.1.4](http://192.168.1.112:8765/v1/papers/2023/1478/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=19) studies membership of a collection of columns in a subspace through random combinations. Our proof needs no extra challenge. The 64 points already present supply the affine spanning test.
* [Affine Combiners for Reed-Solomon Proximity Gaps, p. 41](http://192.168.1.112:8765/v1/papers/2026/2863/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=41) bounds a grid intersection using one polynomial. One high-degree minor would give no useful estimate on an eight-element alphabet. We use the codimension of the simultaneous rank conditions.
* [Orthus, Appendix H](http://192.168.1.112:8765/v1/papers/2026/398/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=47) uses a trigonometric comparison for a specified scalar law, and [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections, p. 4](http://192.168.1.112:8765/v1/papers/2026/2146/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=4) discusses linear combinations of Rademacher variables. Neither cited statement supplies a law for the shared digit windows here. The moment calculation retains the original mask distribution.

The [replay](replay.sh) compiles [Fiber.lean](Fiber.lean) and [Coverage.lean](Coverage.lean) with warnings as errors and compares all [nine axiom lists](axioms.log). [verify.py](verify.py) checks small examples over fields of orders 5 and 13, including a failure of the consecutive-root count for separated exponents. It checks both signs of the numerical threshold by integer comparison and reproduces the earlier witness hashes. The [physical probe](windows.hpp) records fixed and active slots separately. [histories_check.py](histories_check.py) derives the predicted rows from support, verifies realized activity and the opening charges against the source and minors, and runs the existing score calculation.

After the eleven original inputs are recreated, the script adjusts the temporary fixture reader's exact entry-count check to allow one or eight entries for two dedicated inputs. The first places a unit in column zero of each of the eight listed blocks. The second places one unit at block 802, column zero. Its last $T_0$ slot is slot zero of row 100, so the same $U_0$ supplies the observed digits and the multiplier input. The temporary harness keeps the same radix, witness length and proof parameters. These are replays through the L3 input, without an empirical estimate of the exceptional probabilities or a terminal verification.

The Lean proofs are conditional on the stated linear maps, covering sets, degrees or counts. The geometric dimension and degree argument, layout instantiation, conditional probability comparison and their full composition are written arguments with supporting executable checks. None is presented as a kernel-checked theorem of end-to-end completeness.
