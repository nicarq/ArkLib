# Five masks with two common measurements

## Conditions on a fixed table

Use the [same ideal setup, activity, tail and deficit hypotheses](../partialrank/rows.md#inputs-and-events). All indices start at zero. The root is fixed before any coin toss. For each sign and each start $s=18,132$ we want all 60 leading minors of $E[x,s+2y]$ to be nonsingular. These imply the [early tests](../partialrank/rows.md#what-is-needed-of-the-early-rows) with zero deletion loss. Every required column set contains one of the two squares.

At step $r$ let $c=(256r+s+2r)/6=43r+s/6$. The diagonal slot is the **low** digit of the response at $c$. Every other entry $0\le x,y\le r$ in this square precedes $6c$. Write its address $256x+s+2y=6b+u$. In particular $b<c$ and $u$ is 0, 2 or 4. See [diagonal and lowerSlot](../partialrank/PartialRank.lean).

For this step choose five distinct root rows $i_j$ with labels $t_j=j-2$, $0\le j<5$. The choice can change at each step and is made from the table alone. Work with the short integer polynomials of $M$ before reduction modulo $q$.

1. For every other address above require
   $$
   M_{i_j,b}\equiv U_b+t_j V_b\pmod{8^{u+1}}
   $$
   coefficientwise for some polynomials $U_b,V_b$ independent of $j$. If several digits of a column are used, check the largest $u$. Exact affine equality suffices.
2. For $v_j$ with 64 entries let $\iota(v_j)=\sum_{k<64}v_j[k]X^{32k}$. Require that the following integer linear map has trivial kernel **after reduction modulo two**.
   $$
   (v_j)_{j<5}\longmapsto\left(
   \sum_j v_j,\ \sum_j t_j v_j,\
   \sum_j M_{i_j,c}\,\iota(v_j)\bmod (X^{2048}+1)\right).
   $$
   One sufficient condition is that, after removing a common affine part, the first four multipliers are monomials on distinct residues modulo 32 and the fifth vanishes. The four disjoint lanes recover the first four vectors and their sum with the fifth recovers the last.

No other rows, columns outside the square, or earlier minors at the other start enter these two local conditions.

### A small binary test

The 320 input bits reduce to a rank test on five columns. Set $Y=X^{32}$ and work over $\mathbb F_2[Y]/((Y+1)^{64})$. The map has 34 rows over this ring, two summaries and 32 residue classes of the diagonal. Evaluate each entry at $Y=1$, which takes the parity of the sum of coefficients in the corresponding lane. The resulting $34\times5$ binary matrix must have rank five.

For sufficiency take a nonzero input vector in the kernel and write its lowest nonzero term in powers of $Y+1$. The coefficient at that degree in the output would be the binary matrix applied to a nonzero vector. For necessity multiply any nonzero binary kernel vector by $(Y+1)^{63}$. This gives a nonzero kernel vector of the full map. The [checker](affine.py) enumerates all 32 binary inputs for each group of the example, both with and without the distinguishing monomials.

## Probability on the honest draws

Fix all masks outside the five. The [unfiltered challenge rule](../refs/stream.rs#L10) gives each selected mask $2^{128}$ equiprobable values from 87 position bits and 41 sign bits. The five are independent on a prospective attempt. Write $C_j$ for the 64 coefficients of the selected masks, and record the two integer vectors
$$
 S=\sum_j C_j,\qquad T=\sum_j t_j C_j .
$$
The integer response at any column is the negacyclic sum of all mask products. Its absolute coefficients are at most $1024\cdot51\cdot64<q/2$. Balanced digit $u$ depends only on the value modulo $8^{u+1}$ by the [carry recurrence](../independent/sources/akita-algebra/src/ring/cyclotomic/decomposition.rs#L102). Thus the first condition fixes every other slot of this square given $S,T$ on passing draws.

Consider a **first** failed leading minor at one start in one factor. Its preceding cofactor is nonzero, with empty determinant one. The projected diagonal value is unique by [oneBadDiagonal](../freeimage/FreeImage.lean). Projection preserves a whole short slot. Indeed $a+\eta b=0$ in the base field with $\eta^2=-1$ implies $q\mid a^2+b^2$, and two digit pairs differ by at most seven per coordinate. Apply this to all 1,024 coefficient pairs. The unique digit specifies the diagonal response modulo eight. Subtracting all other mask contributions now gives the third measurement modulo eight.

Two compatible mask tuples with the same $S,T$ therefore have a difference with all three measurements divisible by eight. Trivial kernel modulo two makes the inputs even. Divide the difference and the measurements by two and repeat twice. The inputs are multiples of eight, and lie in $[-4,4]$, hence vanish. See [liftParity and masksDetermined](MaskRank.lean). This proves at most one bad tuple per summary. We never assume the masks are uniform after conditioning on that summary or on acceptance.

For a single coefficient $x=S[k],y=T[k]$, the five entries in $[-2,2]$ give
$$
 |x|\le10,\qquad |y|\le\min(12,14-|x|,20-2|x|).
$$
The three bounds follow by bounding $y$, $y\pm x$ and $y\pm2x$ term by term. Summing the widths gives exactly 341 possibilities, versus 525 from the bounding rectangle. [summaryWidth and summaryCount](MaskRank.lean) prove the upper count. [Enumeration](affine.py) achieves all 341 on unrestricted single coefficients. The 64 positions need no independence for this support bound. Union over two signs, two starts and 60 possible first failures to obtain
$$
 \Pr[\text{L0 response passes and an early test fails}]
 \le 240\,341^{64}/2^{640}<2^{-93}.
$$
See [countSummaries and summaryCost](MaskRank.lean). Even the rectangle gives $2^{-53}$. The [previous two-row test](../partialrank/rows.md#a-sufficient-test-using-the-root-alone) can also be used at any subset of the steps. Each method has a per-step estimate below $2^{-45}/240$.

## A fixed table where every column separates all rows

The [generator](affine.py) constructs a single root. List the 120 target columns $d_g$ in increasing order, alternating $43r+3$ and $43r+22$. Use rows $5g+j$ for target $d_g$. For $i<600$ put $g=\lfloor i/5\rfloor$ and $t=i\bmod5-2$, where the subtraction follows the remainder. Otherwise put $g=i-480$ and $t=0$. In every column start row $i$ with
$$
 W_i=X^{32}+\sum_{b=0}^{9}\operatorname{bit}_b(g)\, X^{8(5+b)}+t X^{120}.
$$
In column $d_g$, add $X^{8j}$ to rows $5g+j$ for $0\le j<4$. Row $5g+4$ has no such change.

Keep column 1,408 unchanged. Assign distinct extra columns in the tail, avoiding the targets. Process rows 600–1,023 and then 0–594 in order. Take the next available column strictly after both the previous assignment and the row's target if it has one. The last assignment is 2,545. In the assigned column add $X^{8((i\bmod5)\bmod4)}$ to that row alone. The final five target rows have no extra column.

* Every entry is nonzero. The untouched coefficients at exponents 32 through 120 distinguish all rows in every column. The equal-pair test fails already on the second minor at each start.
* Every coefficient has magnitude at most two. Combining the five base-128 digits gives a centered word of absolute value at most $2\sum_{d=0}^4 128^d<q/2$. This is an actual coefficient table. Its L0 response always fits, since each entry has coefficient absolute sum at most 14 and $1024\cdot2\cdot14=28672$.
* Subtracting column 1,408 from the 1,019 extra columns gives 1,019 different coordinate vectors scaled by units in both factors. The combined deficit is at most ten. Every early column is either the common column or that column plus a sum of four of these differences, with the same monomials. This supplies scalar repair.
* For each group its five rows up to its target have the required affine form, since their private extra columns occur later. The four added monomials at the target occupy distinct residues modulo 32. Both mask conditions hold.

Consequently [the scalar comparison](../partialrank/README.md#statement) bounds the joint L3 event by **0.6058%** on this example. The [reconstruction](affine.hpp) works in the stride-eight subring with $S=X^8$. In each projection $S^{128}=\pm\sqrt{-1}$. Write an element as $a(S^2)+S b(S^2)$ and reuse the [degree-64 arithmetic](../law/field.hpp#L65) on both parts. Inverting by the norm checks a product against one at every pivot. The [recorded tape](history.log) passes all 240 minors. The probability argument above covers the full mask law independently of this replay.
