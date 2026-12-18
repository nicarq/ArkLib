# When does an early row vanish?

## One active column suffices

Use the [root and response digit order](../maskrank/counting.md#experiment-and-sets-of-coordinates). In the $1024\times2560$ matrix $M$ let $C_i$ denote the independent L0 masks. Root column $c$ gives $Z_c=\sum_i C_i M_{ic}$ in the big ring over $\mathbb F_q$ with $q=2^{32}-99$. On a passing proposal the six balanced radix-eight digits of $Z_c$ occupy slots $6c$ through $6c+5$ of the early matrix $E$. Its rows have length 256. An entire digit group is in row $x$ exactly when
$$
 256x\le6c,\qquad 6c+5<256(x+1).
$$
There are [42 such columns](PairedLaw.lean) for every $x$.

Choose one such $c$ with a nonzero $M_{ic}$. Fix every mask other than $C_i$. In either field factor $M_{ic}$ projects to a nonzero element by [short-slot injectivity](../maskrank/counting.md#the-static-hypotheses). Multiplication is injective there. The projection also distinguishes the $2^{128}$ possible masks. The [unfiltered rank stream](../refs/stream.rs#L10) assigns these masks equal probability. Thus at most one choice gives $Z_c=0$. A passing proposal with row $x$ zero has all six digits zero, hence $Z_c=0$. This works for a dense column with arbitrary contributions from the other masks. See [fixedMask](PairedLaw.lean).

The five [layouts](../rotloss/rows.md#layout-and-scope) use the union $\{0\}\cup[4,60)$, of size 57. Choose any fixed subset of the marked rows. A union over them on a single prospective draw costs at most $57/2^{128}$. The rows may use *the same* mask in this argument. Apply [the selection factor](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once with the other exceptions. Replacing the earlier $2^{-46}$ allowance for a missed test by $2^{-46}+57/2^{128}$ still fits the $2^{-30}$ reserve, since [the earlier total](../lateonly/ranks.log) is below $2^{-31}$.

The [tail hypotheses](../partialrank/rows.md#inputs-and-events) alone imply at least 24 marked rows. In one factor the full rank is at least $1024-21=1003$. The 1,152 columns in $[1408,2560)$ span the image, so at most 149 can be zero. They occupy rows 33 through 59 exactly. Four unmarked rows would need $4\cdot42=168$ distinct zero columns. If more than 24 rows are marked there, choose any 24 before sampling. The [enumeration](profiles.py) considers each of the $\binom{27}{3}=2925$ choices of omitted tail rows and credits no other early rows. This argument does not bound the separate compression exception.

## An input family with equal rows

Take $0\le k\le21$. Let $B$ be $k+1$ indices outside $[11,1013)$. [The generator](witness.py) chooses them from both ends. Write $D_0=[16,64)$, $D_1=[80,128)$ and $D=D_0\cup D_1$. The target columns are $P=\bigcup_{a=0}^3(64a+[27,47))$.

* In root column 1,536 put a one on the rows in $B$ and zero elsewhere. Among the next 1,023 columns leave $k$ empty, using the first whose six slots avoid $D$ modulo 256. Put a single one in each remaining column, bijectively assigned to rows outside $B$. These columns occupy all early rows 36 through 59.
* In columns 0 through 1,535 allow arbitrary entries in the 600 columns whose six slots avoid $D\cup P$ modulo 256. Keep the rows in $B$ identical, all other columns in this range zero, and the root digits admissible. Require some active column from 43 through 169. For the strongest bound place one active entire group in every relevant row below 36. Up to two of those requirements may be omitted for the 0.9691% bound.

All rows of $M$ are active. The tail columns just specified span the space of vectors equal on $B$, even with the **same scalar identities on all polynomial coefficients**. The rank is $1024-k$ in each factor. All image indices used by the [43 pure late rows](../zerorows/ranks.md#a-family-of-fixed-tables) belong to $[11,1013)$. Every such row of $M$ has its own singleton column. Therefore each local deficit $\Delta_a$ in the [correction calculation](../lateonly/argument.md#the-opening-rows-and-the-repair) is zero.

On $D$ only rows 36 through 59 can contribute to $E$. The common column 1,536 occupies positions 0 through 5. Each singleton column contributes a single mask at its low digit because the mask coefficients have magnitude at most two. For either $D_i$ the 24 rows split by residue modulo three into three squares of size eight, with disjoint column sets. The 64 entries of each square are distinct independent masks. In either factor, exposing the rows in order, membership in a previous proper span determines at least one entry from the others. The cost is at most $2^{-128}$ per row. A union over two signs and two windows is at most $96/2^{128}$.

On success these 24 rows are independent on each correction region $J_a$. For $a=0$ use $D_1$, otherwise $D_0$. Any relation vanishing on $J_a$ must have zero coefficients on rows 36 through 59, and all remaining rows vanish on $P$. So adding the target columns to $J_a$ costs zero rank on $E$. The five complete opening rows cost at most ten directions across signs for **any** fixed ordinary query. Including the two boundary rows gives $t\le14$. The second early band includes 19 of the independent rows, hence has combined rank at least 38. The [three-product half comparison](../lateonly/argument.md#tests-before-observing-the-setup) needs only 17 and $t\le16$ with scalar repair. Thus $p\le96/2^{128}$ as defined in the [claim](README.md#what-an-input-has-to-satisfy).

## Why the earlier test fails

The following specialization forces identical pairs for every passing mask tuple. Choose the first input row outside $B$. For each
$$
 x\in\{0,5,6,7,12,13,14,15,20,21,22,23,28,29,30,31\}
$$
choose a permitted entire group $c$ in row $x$ with $c\bmod5\ne4$, such that $c+171$ is a permitted entire group in row $x+4$. On the chosen input row use root digits $-64$ at $c$ and $-1$ at $c+171$. Place one singleton with coefficient one in each of the other four early rows below 36. All other early root columns are zero. Optionally delete the first member of the pair starting at 12, or the first members at both 12 and 20.

The fifth digit never has magnitude over one, so even the crude bound $64\sum_{j=0}^3 128^j+128^4<q/2$ verifies centering. The two responses are $-64C_i$ and $-C_i$. Their only potentially nonzero digits are the second power of eight and the zeroth, both equal to $-C_i$. The address difference $6\cdot171-2=1024$ puts them in the same column four rows apart. The [Lean identities](PairedLaw.lean) and [position checks](witness.log) verify the arithmetic. No coefficient anywhere in an L0 response exceeds 128 in magnitude, including the sum of at most 22 masks in the common column. This fits the [actual passing interval](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2).

For each layout starting at $s=0,4,5,6,7$ the pair starts are $s+8j$ for $0\le j<7$. At least one forced pair survives in every layout after both deletions. The two rows, their T1 products and the corresponding cells are identical. Consequently every such pair has rank one in both factors. The [physical checker](physical.cpp) reconstructs centered digits, full 2,048-coefficient responses, both restricted ranks and all 512 layouts on the pinned mask tape. The [nine examples](history.log) check three ranks and three deletion choices. They verify placement. They do not estimate any probability.
