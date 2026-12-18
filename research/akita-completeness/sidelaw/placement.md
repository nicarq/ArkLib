# A test on the root columns alone

## Two column values and unrestricted positions

Use the [common experiment](products.md#common-experiment). Choose **two distinct full polynomial columns** $A,B$, each repeating every $p$ rows. Place $A$ on zero symbols and $B$ on one symbols. At each star allow an arbitrary column of the same row period. Check admission, activity and the applicable tail span on the result. The following two choices suffice.

| Word of length 2,560 | Period allowed | Tail repair | Comparison |
|---|---|---|---|
| [Complete](complete.txt) | 1, 2, 4 or 8 | Either fieldwise or scalar | First quotient |
| [Partial](partial.txt) | 1, 2, 4, 8 or 16 | Scalar | Four reductions |

The [generator](placement.py) takes the 320 bytes of SHAKE256 on the five ASCII letters `akita`, most significant bit first. This just specifies a fixed word. The proof uses its computed ranks alone. For the partial word keep exactly the columns read at
$$
 \left\lfloor(128r+k)/3\right\rfloor,\qquad 0\le r<60,\quad
 k\in S=[13,40)\cup[45,72)\cup[77,103)\cup[108,128).
$$
There are 1,070 zeros, 1,090 ones and 400 stars. The tail contains both symbols and 180 stars. The interval $[43,170)$ and each row's complete packets contain both symbols. At least one symbol is nonzero. For every $1\le d\le1280$ a pair of fixed symbols at distance $d$ disagree. Thus **no completion** with $A\ne B$ has any of those column periods. The [logs](placement.log) include hashes of the two words without the final newline.

## Reduce every mask draw to three field elements

On one prospective draw take $Z_A=\sum_i C_i A_i$ and similarly $Z_B$, with the actual independent masks $C_i$. At a row $i$ with a difference the multiplier $B_i-A_i$ is a unit by [shortness](../maskrank/counting.md#the-static-hypotheses). The bound on the squared pair is $2\cdot127^2<q$. After fixing the other masks, $Z_A=Z_B$ determines at most one value of $C_i$. This costs at most $2^{-128}$ by the [mask law](../partialrank/rows.md#a-sufficient-test-using-the-root-alone). The [cancellation lemma](SideLaw.lean) applies in each field.

On an L0 response pass write $D_u^A,D_u^B$ for the six slots at each symbol, $0\le u<6$. If the raw responses differ, some difference slot is nonzero in each field by recomposition and the same shortness argument. Choose a parity $\epsilon\in\{0,1\}$ so that
$$
 x_t=D_{2t+\epsilon}^B-D_{2t+\epsilon}^A,\qquad 0\le t<3,
$$
is a nonzero triple in the field of interest. The test handles **every** such triple. Let $b_c$ denote the symbol at a fixed column. In a tested slot $j=2k+\epsilon$, write $(c,t)=\operatorname{divmod}(128r+k,3)$. Then
$$
 E[r,j]=D^A_{2t+\epsilon}+b_c x_t.
$$
Both parities read the same symbol. The first term has period three in $k$ for each row. It can be removed without revealing anything about the digits. See [packet and killBackground](SideLaw.lean).

## Check all nonzero triples at once

Fix a row set $I$ and a list of indices $k$ as below. The nuisance space is the sum of all restrictions of functions of $k\bmod3$ and of $k\bmod l$. On one parity the opening rows have period dividing 11. The pure rows have period dividing 88 for $p\mid16$ and 44 for $p\mid8$, by [the physical periods](../eleven/correction.md#periods-at-most-eight).

Suppose a combination with coefficients $\alpha_r$ lies in the indicated nuisance space. Eliminate the two sets of periodic functions from the vector with entries $\sum_r\alpha_r b_c x_t$. This leaves equations
$$
 \sum_{r\in I}\sum_{t=0}^2 a_{irt}\alpha_r x_t=0 .
$$
All constants $a_{irt}$ are defined over $F$. Multiply every equation by every monomial of degree $d-1$ in the three $x$ variables. The resulting linear system has columns $(r,m)$ for $m$ a degree-$d$ monomial. Its unknown values are $\alpha_r m(x)$.

A full column rank over $F$ gives a left inverse over either extension field. Thus all the products vanish. A nonzero $x_t$ gives $x_t^d\ne0$, so every $\alpha_r=0$. [liftEquations, multiplyEquation and purePower](SideLaw.lean) prove the implications assuming the stated span and monomial coverage. This avoids substituting test values for $x$ or assuming independent digits.

| Needed rows | Test positions $k$ | $l$ | Equations before multiplication | $d$ | Rank and width |
|---|---|---:|---:|---:|---:|
| All 60 modulo $O$, one test per $a$ | $S$ with $2k,2k+1\in J_a$ | 11 | 73, 72, 72, 72 | 10 | 3,960 |
| Fourteen modulo $L$, one test per start | $S$ | 88 | 20 each | 5 | 294 |
| All 60 modulo $O,L$, complete word | $[2,128)$ | 44 | 80 | 7 | 2,160 |

The first two rows cover the partial word. The third covers the complete word. In the first row both parities must lie in the correction region. In the second, the starts are $0,4,5,6,7$ with stride four. The [rank program](rank.cpp) performs exact elimination modulo $q$. Its unsigned intermediate values fit in 64 bits by the checked bound $(q-1)^2+(q-1)<2^{64}$.

The [second construction](controls.py) reads $256r+j$ directly for each parity. It views each position as an edge between a residue modulo $l$ and a residue modulo three. Subtracting vertex potentials along a spanning forest gives the remaining cycle equations. It checks equality of the two resulting row spaces with the first elimination, then reruns the homogeneous solver with reversed rows and reversed variables.

The [second solver](transpose.cpp) constructs each column separately. For a degree-$d$ monomial it divides by each variable present and places that variable's coefficients at the rows indexed by the resulting degree-$(d-1)$ monomial. It eliminates on the transpose using Euclidean inversion and unnormalized pivots. [All ten tests agree](controls.log). Both solvers also see 20 deficient systems and ten full ones with known dimensions. A constant symbol string gives zero rank. These are reproducible finite checks outside Lean.

## The unused addresses

For the partial word, the last required rank is on $V=[224,256)$. Form the $60\times18$ matrix
$$
 z_{r,k}={\bf1}_{3\mid128r+k}\, b_{\lfloor(128r+k)/3\rfloor},\quad 110\le k<128 .
$$
Every position is fixed. Both [direct elimination](placement.py) and the [transpose check](controls.py) give rank 18. For $112\le k<128$ the symbol part on the chosen parity equals
$$
 x_0 z_{r,k}+x_1 z_{r,k-1}+x_2 z_{r,k-2}.
$$
Combinations of rows can realize any length-18 input to this filter. It maps onto all length-16 outputs. With the first nonzero tap $x_t$, choose the entries indexed $k-t$ in increasing order, solving one new equation each time. Passing to the quotient by the background of period three loses at most three dimensions. Thus the actual rank on $V$ is at least thirteen in either field. See [upperLane and moduloSmallSpace](SideLaw.lean).

This proves the selected [rank conditions](products.md#which-rank-statements-suffice) with $\delta\le2^{-128}$ for **each** admitted input in the table, for any fixed query. The only exceptional mask event used here is equality of the two raw responses.

## Realizations and limits

For the partial word take $p=16$, $A$ the all-ones column, $B=-A$ and all stars initially equal to $A$. To realize rank $r=1,\ldots,16$, use $r-1$ distinct tail stars to negate individual coordinates $0,\ldots,r-2$ of $A$, one coordinate per star. The differences give $r-1$ coordinate directions and $A$ adds one. The tail has the same scalar rank. All these constant-polynomial digits are admitted since $1+128+128^2+128^3+128^4<q/2$. For the complete word take $p=1,B=-A$ or $p=8,B$ equal to $A$ except for one negated entry.

The [native check](physical.cpp) uses the staged [reference mask fixture](../reference/stage.log) and its [digit routine](../law/prefix.hpp#L11). It recomposes the integer responses, computes root and tail ranks for the labels and checks all fixed slots in the [18 examples](physical.log). This checks the layout on one tuple of masks. The universal claim comes from the polynomial rank argument. Arbitrary column patterns can fail its hypotheses.
