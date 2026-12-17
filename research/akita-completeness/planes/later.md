# Independent later reads can eliminate all eight compression terms

## Sufficient root condition

Use the [same setup, early anchor and strips](projection.md#experiment-and-notation). For each output row $a$ require one address $j\in H_a$ at least 32 outside $A$ and every $P_i$ for $0\le i<5$. The addresses need no matching rows.

Choose three distinct integers $s$ from 59 through 127. Require the following two conditions before setup.

1. Every address from $11s$ through $11s+10$ for each chosen $s$ lies outside $A$.
2. The 24 root rows $128b+s$ for $0\le b<8$ and the three $s$ are together independent over **each** large CRT field.

A second version uses just two choices of $s$ and 16 independent rows. It also requires the ordinary opening values $E_0[8s+c]$ to be zero for each chosen $s$ and $0\le c<8$. Zero root rows at those indices suffice regardless of the query. Both versions permit all six digit slots to have full local rank on every strip.

## Recombining eleven projected equations

Let $P_d$ be the polynomials of degree at most $d$ over $F=\mathbb F_q$, and let $P=P_{255}$. Ordinary multiplication maps $P\times P$ into $P_{510}$ without reduction. In a bad pullback as in [the projection proof](projection.md#projecting-before-conditioning), write $y_b\in P_{510}^*$ for the functional on B0 product $b$, and $d\in P_{510}^*$ for the one on D0. Project onto the eleven whole big addresses beginning at $11s$. All are at least 649, so all ten target output rows vanish there. The root and root response terms vanish by the support condition. The five early T1 products and adaptive chains read earlier addresses.

Each big address consists of eight setup variables of width 256. At piece
$$
                   88s+11c+\ell=11(8s+c)+\ell
$$
with $c<8$, $\ell<11$, the multiplier in compression product $b$ is plane $\ell$ of chunk $c$ of $T_0[128b+s]$. The D0 multiplier is plane $\ell$ of $E_0[8s+c]$. This is [the archived product ordering](../moving/history.hpp#L114), with [digits contiguous within a chunk](../law/prefix.hpp#L11). Each piece gives a zero functional on a free test polynomial $z\in P$ in the projected equality of covectors. These are coordinate tests of that equality. They require no claim about the conditional randomness of the setup after all observations.

Weight the eleven equalities by $8^\ell$ and add. Balanced digits recombine exactly in $F$, giving, for $i=(s,c)$,
$$
  \sum_{b=0}^7 y_b(T_{ib}z) + d(E_i z)=0\quad\text{for all }z\in P.       \tag{1}
$$
Here $T_{ib}$ is the raw chunk and $E_i$ the raw ordinary opening. [recombine](Planes.lean) checks the linear summation. Before revealing any images the $T_{ib}$ are mutually independent uniform elements of $P$. Indeed the row rank condition gives independent uniform whole big images by CRT, each with eight independent 256-word chunks. The $E_i$ are fixed. Equation (1) is necessary even though it forgets some constraints on the digits.

## A polynomial span calculation

For any nonzero subspace $W\le P$, let $g$ be the monic gcd of its elements and $e$ the maximum degree in $W/g$. The span of products $WP$ equals $gP_{255+e}$. In fact two elements of $W$ suffice to generate that product space.

Choose $f\in W/g$ of degree $e$. For $e>0$, each distinct irreducible factor of $f$ divides every element of a proper subspace of $W/g$ consisting of its multiples. The subspace is proper because $W/g$ has gcd one. There are at most $e\le255<q$ such subspaces, whose union cannot cover the whole space by counting. Choose $f'$ outside them. Then $f,f'$ are coprime. Their two product spaces $fP,f'P$ each have dimension 256. Their intersection consists of $ff'$ times a polynomial of degree at most $255-e$ by coprimality and the degree bounds. The sum has dimension $256+e$, filling $P_{255+e}$ as in [tailSpan](Planes.lean). For $e=0$ a single nonzero constant already suffices. Multiply by $g$ to conclude.

## Counting the compression functionals

Fix a nonzero tuple $y=(y_0,\ldots,y_7)$ and set
$$
 L_y:P^8\to P^*,\qquad L_y(t)(z)=\sum_b y_b(t_b z),\qquad h=\operatorname{rank}L_y.
$$
We have $h\ge1$ since $PP$ spans $P_{510}$. A given list of right sides of (1) has probability at most $q^{-mh}$ for $m$ independent chunks, here $m=24$ or $16$. This is a probability before the later observations. We count the possible $y$ and the distinct required lists.

**Ranks below 256.** Let $K$ be the annihilator in $P$ of $\operatorname{im}L_y$. It has dimension $256-h$. Every $y_b$ vanishes on $KP$. By the span calculation $KP=gP_{255+e}$. Hence $K=gP_e$, because every element of $gP_e$ also multiplies $P$ into $KP$ and so belongs to $K$. Consequently $e=255-h$ and $\deg g\le h$. There are fewer than $2q^h$ monic choices of $g$. Each functional $y_b$ vanishes on a subspace of dimension $511-h$, leaving at most $q^h$ choices. This gives at most $2q^{9h}$ tuples. The common annihilator avoids charging a separate polynomial for each product.

For the ordinary opening let $W$ be the span of all $E_i$. By (1), all functionals $z\mapsto d(E_i z)$ must belong to the same $h$-dimensional image of $L_y$. If $W=0$ there is only the zero list. Otherwise take two elements $u,v$ of $W$ generating $WP$ as above. The two functionals $d(u\,\cdot)$ and $d(v\,\cdot)$ belong to that image by linearity, and determine the entire list because $uP+vP=WP$. Thus there are at most $q^{2h}$ relevant lists for any fixed $y$. We count lists before testing the random right sides, so choosing a functional after seeing the tape is already covered.

**Rank 256.** Here $K=0$ and the gcd argument does not apply. Use $q^{8\cdot511}$ tuples and at most $q^{511}$ opening lists, or just one list for zero opening. At this rank 16 chunks only give 4,096 equations against 4,088 compression and potentially 511 opening dimensions. This explains the additional hypothesis for the two-group result.

## Arithmetic and transfer

By the union bound the chance that (1) admits any nonzero compression tuple is at most
$$
 \begin{array}{ll}
 \displaystyle\frac{2}{q^{13}-1}+q^{8\cdot511+511-24\cdot256}<2^{-414}
   & \text{for three groups},\\[6pt]
 \displaystyle\frac{2}{q^7-1}+q^{8\cdot511-16\cdot256}<2^{-222}
   & \text{for two with zero opening}.
 \end{array}
$$
The first term sums the geometric series for all ranks below 256 and extends it to infinity. See [charge](Planes.lean) and [exact arithmetic](later.log).

Outside this event every representation of a bad pullback has $y=0$. On the one selected address per output row only the D0 functional can remain. Its projected space is fixed before setup and has dimension at most 511. Use the same [one-group list and mask exception](paired.md#why-a-difference-removes-all-eight-b0-products). We bound this event unconditionally with respect to the later raw chunks, then add their exception probability. This step requires no independence of the early readout from those chunks. After first-passing comparison the joint probability of reaching L3 and exceeding 5,958,000 on the 136 images is below $2^{-89}$.

## Checks and remaining cases

[The independent enumeration](later.py) counts all 64 pairs of ordinary functionals over the two-element field at width two and all 59,049 pairs over the three-element field at width three. It computes joint ranks and tests the list bound for four choices of ordinary opening sets. The full-scale check is the written argument together with exact exponent arithmetic and a root construction. It does not enumerate the actual large field.

The construction uses anchor 38 and six occupied slots 228 through 233. On residues modulo 128 below 56, the eight rows at each residue have rank seven on the seven columns. At later residues each nonzero row instead has its own distinct unit column at or above 1,408. Take $s=74,75,76$. For the two-group variant use 74 and 75 and clear rows 592 through 607. [The checker](later.log) verifies full local rank even at single addresses and absence of matching later rows. These are root-level examples, separate from the three replayed histories.

A root with no repeated matching addresses and no usable independent later rows still needs another argument. The proof also leaves the other L3 losses and later folds open.
