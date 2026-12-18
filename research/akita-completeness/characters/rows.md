# The setup values needed by a mixed moment

## Experiment and sufficient conditions

Fix a [direct fp32 root and ordinary query](../response/response.md#experiment) before the ideal setup and proposal draws. All positions start at zero. The same uniform tape $U$ of 2,560 elements of $R_{2048}$ serves every address. Here $R_n=\mathbb F_q[X]/(X^n+1)$, $q=2^{32}-99$. For this calculation use one proposed draw per level through L1, keeping the response passes required for the digits. Fix the setup-independent coins. Start with the [observations used for parity](../slices/collisions.md#local-comparison-before-exposing-t1). They fix $T_0=MU$ and $S_1$ and leave a uniform affine fiber. They exclude T1. Rank exceptions are evaluated before restricting to good observations.

The following **alternative** conditions suffice for the [mixed moment estimate](law.md). All allow a fixed ordinary query, including nonzero openings for the two-type example.

1. The [periodic class](../unseen/argument.md#claim-and-scope), period $p=1,2,4,8$ with rank at least $\lceil p/2\rceil$ in each of the two degree-1,024 factors. The four response anchors are unnecessary for the moment estimate.
2. The [two-type or repeated-band root](../response/fixture.py).
3. The late columns at 1,408 through 2,559 have full row rank in each big CRT factor.
4. The [local rank condition](#a-local-condition-for-rank-deficient-inputs) below, which permits many dependencies among rows.

## Which rows are needed

At column $j$ put $r=171j\bmod512$ and $l=(r-171)\bmod512$. In each block the low plane uses physical cells $r,r+512$, the carried middle plane $l,l+512$. The term being bounded can use any nonempty subset of these four positions. Choose whole blocks only among 24 through 28. A cell at position $a$ in block $b$ reads one digit plane of 128 distinct raw words from the T1 row
$$
        \left\lfloor(1024b+a-15808)/128\right\rfloor .
$$
This follows from the [width-256 base-16 decomposition](../moving/history.hpp#L158) and [packing](../law/prefix.hpp#L32).

| Positions used per block | Blocks retained | T1 rows needed |
|---:|---:|---:|
| 1 | 4 | 4 |
| 2 | 3 | 6 |
| 3 | 2 | 6 |
| 4 | 1 | 4 |

[row_selection.py](row_selection.py) enumerates all 512 pair positions and all 15 nonempty subsets. Under the first two conditions choose the first block combination giving distinct rows modulo 11. Under the last two choose the first combination giving distinct rows outside $\{71,82,93,104\}$. All [15,360 choices](row_selection.log) succeed. They depend only on the term indices. All rows are in 68 through 108. The two selection rules can differ.

Below we justify joint uniformity on each chosen tuple of rows outside a common preselection mass less than $2^{-220}$. This does not imply simultaneous independence of the 41 available rows.

## Periodic inputs

The [previous rank calculation](../unseen/argument.md#step-1-entropy-in-t1) gives a rotation span of dimension at least six in each big factor outside mass $2^{-4083}$. The length-$11p$ string rotates by 256 per row. Columns 88–175 cover a whole period. The previous repairs there preserve the L0 observations. We now need **arbitrary** sets of six rotations with distinct residues.

Over a splitting field, the rotation is diagonalizable since its order is 11 and the characteristic is different. Decompose the string into eigenspaces, indexing eigenvalues by powers of a primitive eleventh root $\zeta$. Its orbit span has dimension the number of nonzero components, by Vandermonde interpolation. These components occur in unions of Frobenius orbits on exponents. Multiplication by $q^{1024}$ modulo 11 has orbits $\{0\}$ and two of size five. With at least six components, either the support contains zero and one whole five-orbit, or it contains all ten nonzero exponents.

In the latter case six consecutive exponents give a Vandermonde minor on any distinct six row residues. In the former, for each six-set $S$ of row residues and the indicated six exponents $E$, expand
$$
     \det(X^{se})_{s\in S,e\in E}\pmod{X^{11}-1}.
$$
The [finite check](row_selection.py) computes all $2\binom{11}6=924$ polynomials and checks that each is coprime to $1+X+\cdots+X^{10}$ modulo $q$. Thus every minor is nonzero at $\zeta$. A repeated-row control fails. Smaller sets extend to six. Independence after extension of scalars implies independence in each original factor, giving the required surjections.

## Two types and repeated bands

Use the [paired repairs and common low-digit perturbation](../slices/collisions.md#two-types-and-repeated-bands) with offsets 176 and 1,056 respectively. They fix the ordinary opening products for every fixed query. For a chosen set of $h\le6$ rows the slot-zero pivot columns in 88–98 are distinct since the row residues modulo 11 are distinct. On each product of pieces for the first 256 words, the determinant in the common perturbation polynomial has degree $h$ with nonzero leading coefficient. The bound on the number of pieces per word remains $N=2(\lceil q/8\rceil+2)+\lceil2q/8\rceil+4$. Sum $2\cdot6(N/q)^{256}$ over at most $\sum_{h=1}^6\binom{41}h=5358577$ subsets. [The arithmetic](row_selection.log) leaves the claimed rank budget.

## Full late rank

Use the [late right inverse](../slices/collisions.md#late-columns-of-full-row-rank) for variations at $J=\{32,\ldots,255\}$. The remaining ordinary measurements cost at most 6,646 scalar dimensions. Every selected row $x$ has at least ten complete raw T0 polynomials in columns $J$ outside the B0 observation indices
$$
 B=\{128d+\lfloor j/11\rfloor:0\le d<8,\ j\in J\}.
$$
Each complete polynomial uses eleven consecutive slots within $x$. A nonzero tuple of output functionals with pullback in the ordinary observation space would recover those ten whole polynomials in any one active row. The [recovery step](../slices/Slices.lean) uses the unit difference of distinct short slots. With at most six functionals, the count per tuple of rows is at most $q^{6\cdot2048+6646-10\cdot2048}$. This still fits the rank budget after summing over all subsets above.

## A local condition for rank-deficient inputs

Suppose each column on $J$ is in the span over $\mathbb F_q$ of the late columns, retaining all polynomial coefficients. Use a fixed scalar repair on those columns. This preserves the unreduced response relation by [coefficientwise cancellation](../residual/late.md#obtaining-directions-that-preserve-all-the-other-required-observations). It leaves only B0 and D0, of total dimension at most $9\cdot511=4599$. Binary products see only addresses below 32. Late repairs do not reach the targets.

For each selected tuple $S$ from the second choice rule, let $V_y$ be the raw T0 indices touched by row $y$ in columns $J$, including incomplete endpoints. For each $x\in S$ select nine indices $F_x$ whose entire eleven-slot encodings lie in $x$ on $J$. Require that adjoining the nine corresponding rows of $M$ to the rows at
$$
      B\ \cup\ \bigcup_{y\in S\setminus\{x\}} V_y
$$
increases rank by nine in **each** big field factor. The test uses the fixed root only.

To bound failure fix a nonzero tuple of at most six scalar output functionals and a combination of the 4,599 ordinary coordinates. Choose an active row $x$. Reveal just the T0 values at the displayed union. The nine target raw polynomials remain jointly uniform. The ordinary pullback on $J$ is fixed by these revealed values and the fixed opening. All other selected T1 coefficients on $J$ are fixed too. On each target column the proposed identity now gives $a\mapsto f(wa)$ for the nonzero functional $f$ of row $x$ and a single short slot $w$. The remaining coefficients of row $x$ cannot affect that column. As above this determines the slot, so all nine polynomials are determined. Count before revealing the rest of T0. The exceptional mass per set is at most
$$
 q^{6\cdot2048+4599-9\cdot2048}=q^{-1545}.
$$
Eight complete images would give too few scalar dimensions for this count. A union over all subsets of size at most six fits $2^{-220}$. When the test succeeds, the absence of a nonzero pullback relation gives surjectivity on the remaining affine fiber after the full L0 observations. The same reasoning applies with ten complete images and the larger 6,646 cost when only ring-valued repairs are available and the corresponding rank gains are ten.

## A dense rank-56 family member

[late_rank.py](late_rank.py) constructs a root with all 2,621,440 entries nonzero and constant as polynomials. Start with ones. For each of the 37 available T1 rows $x$, take the first nine complete raw indices avoiding $B$ and the four [response anchors](../response/response.md#tests-on-the-root). On the $k$th such root row, $0\le k<9$, add twice the six coordinates of
$$
      v_x=(1,t,t^2,t^3,t^4,t^5)\pmod {43},\qquad t=x-68,
$$
represented in $[-21,21]$, at columns $1420+5(6k+i)$ for $0\le i<6$. Also add one in column 1,690 at the four anchors. All modified digits are in the lowest radix-128 position and the [recomposition test](late_rank.log) checks the centered range. Only the lowest digits vary.

Any six distinct $v_x$ have determinant nonzero modulo 43. The absolute integer determinant is at most $6!\cdot21^5<q$ since the first column is one. Thus the same rows are independent modulo $q$, and multiplying by two preserves rank. Smaller sets extend to six. The all-ones tape sum and the 55 special tape entries are independent since at least one other column is available. For each of the nine groups, conditioning on the linear forms for at most five other selected rows leaves the target form uniform. The groups use disjoint special coordinates, and the observed B0 rows see only the all-ones sum. The program checks every touched index for the 86 different requests. Direct elimination on the distinct columns gives rank 56. This proves the local condition.

The late columns contain all column types. Every row and column is active. Column 1,690 separates the four anchors from the earlier observation indices for each response test. Hence the [296-image hypotheses](../response/prices.md#the-spanning-class) also hold. No 300-image assumption is made for this root.
