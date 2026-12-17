# Conditional rank of 70 T2 images

This proves the first rank estimate in the [main note](argument.md). All statements here use uniform setup, fixed independent coins and the family and observation order in that note. The count measures the probability of bad leaves **before** the earlier answers are fixed. Use the [dimension calculation](layout.py), [full table](bounds.json) and [independent checks](test_placement.py).

## Dual test and two different sets of variables

Each A2 output row $a=0,\ldots,9$ has width 1,024. Failure of the claimed increment means some scalar linear combination of the 300 output functionals, nonzero on at least one designated output $(a,b)$ with $16\le b\le22$, pulls back into the row space of the earlier measurements. This is precisely the dual of the rank test, including conditioning on the 230 other images.

For algebraic directions in this equation vary only the setup slots $1024a+j$ at small indices $j\in J$. Write $h=64a+\lfloor j/16\rfloor$ and $l(b,j)=1024b+j-15808$. Define $J$ by

$$
 h\ge32,\quad h\notin I\cup P,\quad (a\ne1\ \text{or}\ h<120),\quad l(b,j)<60\cdot128.
$$

Each set is a union of entire big tape slots. The free setup directions here need not individually respect the earlier observations, whose duals remain on the right-hand side. Directions supported on other A2 output rows disappear. The remaining 29 source blocks at the same output row cost at most $29\cdot128$ scalar dimensions, or $29\cdot64$ if restricting first to a single embedded CRT component.

For counting the chance such an equation exists use **different variables**. Freeze all setup outside $P$. The 56 T1 polynomials in rows 4 through 59 are independent uniform images of those 56 big slots under invertible multipliers. Freeze every raw scalar in these images except the complete native groups feeding $l(b,J)$. One group of 256 raw scalars gives eight planes in $R_{256}$, or 16 consecutive small slots via the [index map](../independent/sources/akita-params/src/witness.rs#L337). The start 15,808 is aligned to 16. No other direct T1 segment reads those scalars. The count of unfrozen field scalars is $16|J|$. For a logical digit column $x_j$ with 128 entries in $[-8,7]$, the physical entry is $\psi(x_j)$.

The digit strings determine the raw scalars by recomposition. Their probability per realizable full assignment is $q^{-16|J|}<2\cdot2^{-512|J|}$. This is an injection bound. There is no assumption that the digits of a uniform field scalar are independent. We can count only realizable strings on successful paths.

## What can change with these variables

Freeze the following values by a union bound over their possibilities, costing at most $q^g$ for a total of $g$ field scalars. A value can be an arbitrary function of the unknown digits. The count never assumes a uniform law after fixing that value.

* T0 and B0 stay fixed as their active reads avoid $P$. The first F0 formal product costs 256 scalars. This suffices for S1, including both compression quotients, because the next F0 setup reads avoid $P$ and the H0 input is zero.
* S1 fixed this way determines Z1, E1 and all earlier measurement coefficients except B1. T1 outside the varying groups is fixed. The later rows read only setup columns at least 120. The L1 consistency quotient uses E1 and Z1, with the ordinary point fixed. The A1 quotient costs 2,048 scalars when it enters the restricted S2 columns of block 29.
* The [relation order](../independent/sources/akita-params/src/layout/relation_rows.rs#L133) and [tail order](../independent/sources/akita-params/src/witness/tail.rs#L417) put the end of T1 at column 192 in S2 block 29. The consistency, A1, B1 and D1 quotients end at 224, 352, 416 and 432 respectively, using eight digits of widths $4\cdot128,2048,4\cdot256,256$. The two compression layers end at 768 and 840. All remaining positions are padding.
* Charge all four B1 formal products ($4\cdot512$) and the D1 formal product (512). Direct setup reuse can change **even the products of slices not containing the varying T1 digits**. If $a=0$, all $j\ge512$ so all ordinary quotients are absent. The four reduced B1 values and one reduced D1 value then suffice, costing 1,024 and 256. Guess the first F1 formal product (256) if $P$ varies inside its first 16 big slots. H1 and both second maps use at most four big slots. This fixes all needed columns of the other S2 blocks.
* Include the nonzero target dual. Its support is either one of two components, costing 64 scalars, or both components, costing 128. Also guess the 512 scalar coefficients of the formal dual of a B1 slice if it has the shifted dependence below. All these are upper bounds, and overcounting is harmless.

The earlier formal B0 products can impose $8\cdot512$ scalar constraints when $h\ge264$. Their coefficients are fixed. The known prefix, raw T0 and $P$ have no restriction on $J$. Up to 28 later T1 rows and the high A1 product impose at most $28\cdot2048$ and 2,048 scalar constraints when $120\le h<256$. A1 has no support in the other enabled columns since Z1 comes from the support of S1. B1 and D1 read only $h<224$ and $h<220$, respectively. Each unguessed formal product costs at most 512 dimensions. A guessed B1 dual contributes a translation instead. These bounds do not require independence of any earlier equations.

## B1 is a shift of groups, with no cyclic dependency

The four slice boundaries are $0,27,55,82,110$ by [equation (43)](../refs/akita.pdf#page=35). In a slice starting at $s$, the B1 row reads only the first 3,584 small setup slots. At slot $1024a+j$ the coefficient of its formal product comes from the consecutive digit pair at stream indices

$$
 128s+1024a+2\lfloor j/2\rfloor+\{0,1\},
$$

or zero beyond the slice. The use of pairs allows arbitrary mixing within the product in $R_{256}$. This is the same [subcolumn and digit order](../refs/akita.pdf#page=36) as the witness segment. An input among the varied digits is from the pair of columns displaced by

$$
 \Delta=128s+1024a-1024b+15808\equiv64\pmod {128}.
$$

The finite [intersection check](layout.py) finds at most one such slice per test. The displacement is a nonzero multiple of 16 with no wrap. Order whole big groups decreasing for positive displacement and increasing for negative displacement. After guessing this dual its contribution in a group is determined by earlier groups in that order. Fixed coefficients from any other positions in that slice are included in the same translation. This argument would be invalid for a cyclic shift.

## Counting the target in the remaining space

Use the ordinary coefficient dot product for setup duals. By the [factor calculation](../extension/notes.md), $R_{128}$ has two field factors of degree 64 by $X^{64}=\pm i$, $i^2=-1$. A nonzero scalar dual of a component gives a perfect multiplication pairing on that component. Consequently the target pullback on each small column is a known invertible scalar-linear transformation of the corresponding source projection if one component is used, or of the entire source if both are used.

For two components invert the target transformation and the [trace packing](../independent/sources/akita-types/src/field_reduction.rs#L401). An affine space of dimension $d$ contains at most $16^d$ possible digit vectors by scalar coordinate elimination. The same statement applies within a group after conditioning on the earlier groups of the count.

For one component absorb its sign into $i$. In each lane $t<16$, let $(a_0,\ldots,a_3)$ and $(b_0,\ldots,b_3)$ denote the four logical coordinates at indices $t$ and $t+16$. Put $v_l=a_l+i b_l$. The four projected packed coefficients are
$$
 y_0=v_0,\qquad y_l=v_l-i v_{4-l}\quad(1\le l\le3).
$$
Indeed the physical pair is $(a_l+b_{4-l},b_l-a_{4-l})$. Recover $2v_l=y_l+i y_{4-l}$. Each $v_l$ has exactly 256 possibilities. A collision implies $\delta a^2+\delta b^2=0$ in the field, while the integer sum lies in $[0,450]$. This also proves injectivity on all logical digits. See [the Lean identities](Placement.lean). Thus after a fixed change of basis the count is at most $256^d$.

When no T1 constraints are present, first project the whole equation to the one component by restricting setup directions. For a test with T1 constraints keep both components of the equation, including both components of each other A2 source. Write $T$ for the restricted row space of just the later T1 maps and $V=T+W$ for the space with all remaining, unguessed constraints included. Both spaces are fixed for this guess. For a single target component its pullback lies in the subspace $S$ of pairs $(c,ic)$ in every small slot, with $c$ of length 64. This follows directly by transposing the projection $p+i q'$ in the coefficient pairing.

### Why only half the T1 dimension is needed

The later T1 maps are $R_{2048}$-linear on whole big slots. Their dual space is invariant under the signed coefficient shift $X^{64}$ on every big slot simultaneously, since its transpose is the inverse shift. On one big slot, $S\cap X^{64} S=0$. Indeed for the shifted vector also to lie in $S$, each lane of its 16 pairs must satisfy $c_{j+1}=-c_j$ and $c_0=c_{15}$ due to the negacyclic wrap. Thus all are zero. [Lean recurrence](Placement.lean).

For group $u$ in the earlier order let $V_u$ be the projection to $u$ of elements of $V$ zero on all preceding groups. Define $T_u$ identically. Then $T_u\subseteq V_u$ is still invariant under the shift, because entire groups were zeroed. Moreover $\sum_u\dim V_u=\dim V$ and likewise for $T$ by successive rank-nullity. As $T_u\cap S$ and its shifted copy are disjoint inside $T_u$,

$$
 \dim(V_u\cap S)\le\dim(T_u\cap S)+\dim V_u-\dim T_u
 \le\dim V_u-\tfrac12\dim T_u.
$$

Given the previous digits, every translation up to and including group $u$ is fixed. Differences of feasible target vectors in this group belong to $V_u\cap S$. The translation need not be in $S$. Working group by group matters because projecting the entire stream onto a complement could destroy the ordering. Summing gives at most $\dim T/2+\dim W$ scalar pivots. With two components the analogous sum is just $\dim V$. The sets of digit choices form a tree of depth the number of groups. At a group choose coordinate pivots in the transformed space of differences and encode those logical coordinates. Equal codes determine equal inputs inductively. [Finite counting lemma](Placement.lean).

## Margins

Write $d$ for the resulting upper bound on the pivot count, $p=8$ for one component and $p=4$ for both. For each choice of $(a,b)$ and component support the probability is at most

$$
 2\cdot2^{-m},\qquad m=512|J|-32g-pd.
$$

The multiplier and shifted dual are included in $g$. The [recomputed table](bounds.json) gives these minima over the seven blocks.

| A2 output row | One component | Both components |
|---|---:|---:|
| 0 | 15,872 | 22,016 |
| 1 | 15,872 | 22,016 |
| 2 | 29,696 | 60,928 |
| 3 | 17,408 | 46,592 |
| 4 | 269,824 | 284,160 |
| 5 | 278,016 | 292,352 |
| 6 | 269,824 | 284,160 |
| 7 | 278,016 | 292,352 |
| 8 | 269,824 | 284,160 |
| 9 | 278,016 | 292,352 |

For example at $(3,22)$, the shifted slice has $\Delta=-192$ and there are 944 small columns. In the single-component count $g=5440$ and $d=36480$. Without the invariant-space saving this count would be inconclusive. There are at most $70\cdot3$ tests, so even the common minimum gives total mass below $2^{-15862}$. The bound is for every fixed input in the family, with no averaging or union over the choices of those inputs.
