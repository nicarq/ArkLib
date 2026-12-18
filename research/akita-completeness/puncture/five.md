# Five local classes using opposite signs and doubling

The [previous example](../quotient/local.md#a-rank-three-root-with-eight-different-bands) with two changed rows has $m_0=14$ and five local classes. We can now include it at full opening cost. More generally, keep the [address and anchor tests](argument.md#tests-on-the-root) and suppose three helper images are $X,-X,2X$ for a uniform big image $X$. Other helper images can be arbitrary. We use the three indicated coordinates to prove lower bounds on the dimension of the **joint** shifts, including their D0 components. We need
$$
                         g\ge1457,\qquad h\ge1263 .
$$
Here $g$ uses 256 multiplier coefficients and $h$ uses 192.

## Three projections

For every chunk and digit, project the three B0 coordinates to the first coordinate, the sum of the first two, and the third minus twice the first. These projections are invertible together. Denote the second and third projected polynomials by $A_i$ and $B_i$. Their coefficients at a word $x$ are $D_\ell(x)+D_\ell(-x)$ and $D_\ell(2x)-2D_\ell(x)$. The following three dimensions add by successive projection.

1. Recombination over eleven planes gives the raw first coordinate and zero in the other two.
2. The $A_i$ contribute in the second projection. Their third components can be anything.
3. After cancelling the second projection, the remaining changes in the third projection give further dimensions.

For the raw coordinate the [pair calculation](argument.md#shift-counts-for-a-proportional-pair) gives 506 full dimensions except on its stated raw failure. To obtain 440 short dimensions use just three independent raw chunks. For multipliers in $P_{191}^3$ the [expected kernel count](argument.md#two-independent-images) with one output gives
$$
   \Pr[\text{dimension}<440]\le
     q^{-137}\left(1+\sum_{d=0}^{191}q^{192-d+3(d+1)-(256+d)}\right)<2^{-190}.
$$
Here the domain has dimension 576 and the uniform chunks still have length 256. The arithmetic uses ordinary multiplication.

## Counting carries without splitting their law

For the next steps, use the 80 low planes in chunk order, low digit first in a chunk. Let $x$ be a centered lift of one uniform word and write $2x-qw$ for the centered double, $w\in\{-1,0,1\}$. The lengths of the three wrap intervals are $1073741799,2147483599,1073741799$. Each low ten-digit string has at most $1,2,1$ lifts respectively. Thus for an upper bound on events determined by wraps and low digits, use independent wrap labels with probabilities $1/4,1/2,1/4$ and independent low radix-eight digits. Pay $(2^{32}/q)^{2048}$ once for the whole array. Fix the labels on this grid.

Given past planes, a fresh digit $x_\ell\in[-4,3]$ is uniform. The sign projection takes the value $c-8$ for $x_\ell<c-3$ and $c$ otherwise, where $c=0$ or $1$. Its maximum mass is $7/8$. For doubling the new digit satisfies
$$
 D_\ell(2x)=\operatorname{bal}_8(2x_\ell+v)
$$
with $v$ fixed from the earlier digits and the wrap, by reducing $2x-qw$ modulo $8^{\ell+1}$. Prescribing $B_i$ at this word forces $2x_\ell+B_i$ into $[-4,3]$ and leaves at most four possibilities. Even if we prescribe a **different** $B_i$ for each value of the sign projection, at most six digits survive. The rare sign branch has at most two choices and the other branch has at most four. See [adaptiveDigit](Puncture.lean) and the [16-state enumeration](verify.log).

This bound applies at a position chosen before revealing the sign vector. A position chosen afterward can bias it. For $c=1,v=0$, the first two digits $-4,-3$ have the same rare sign and doubled residual 8. On the other six digits a best guess is 0. Predicting at one fixed position succeeds in 48 out of 64 two-word inputs. Choosing the first position when its sign is rare and the second otherwise succeeds on 52. [The counterexample](verify.py) is why the stop below is charged explicitly.

## Cancelling the sign projection

Insert $A_i,ZA_i,\ldots,Z^9A_i$ into the preceding column span, stopping at the first dependence for the current index. All polynomials have degree at most 264. At most 26 indices can accept all ten shifts, leaving at least 54 stopped indices. For each stop there is a relation
$$
    \sum_{j\le i} C_{ij}A_j=0,\qquad
    H_i=\sum_{j\le i} C_{ij}B_j ,
$$
where every coefficient polynomial has degree at most nine, and $C_{ii}$ is monic of degree $b_i$ equal to the stopping shift. Choose the relation by a fixed elimination rule using the sign columns only. The outputs $H_i$ are available with multipliers of lengths 247 and 183 in the full and short spaces.

Fix a subspace $V\subset P_{264}$ of dimension at most $d\le256$ **before** seeing this plane. For each fixed possible stopping degree $b\in\{0,\ldots,9\}$, choose a basis of $V$ in echelon form by highest degree. Every nonpivot output coefficient is determined by higher coefficients. For a stop at $b$, the coefficient of $H_i$ at degree $b+j$ equals the coefficient of $B_i$ at $j$ plus a function of its higher coefficients and the sign vector. This holds because $C_{ii}$ is monic of degree $b$, and the other terms of the relation are known after fixing that sign vector.

At least $256-d$ positions $j$ have $b+j$ nonpivot. Choose exactly this many in advance for that $b$. Reveal the digits outside this set. For a fixed sign pattern on the set, visit its positions from high to low. Each step prescribes one doubled residual, giving at most four choices on a common sign and two on a rare sign. Only the doubled residual of an earlier position enters the triangular equations, so the same caps apply even when several digits give that value. Summing over all sign patterns gives at most $6^{256-d}$ choices. This is [fixedPivots](Puncture.lean). A union over the ten possible degrees, [stopCost](Puncture.lean), yields
$$
  \Pr[\text{stop at this index and }H_i\in V\mid\text{past}]
          \le 10(3/4)^{256-d}.
$$
There is no claim about the probability conditional on a stop. We can multiply these bounds at specified indices because they hold for every past on the comparison grid.

## Dimension and degree checks

The [polynomial growth lemma](Puncture.lean) gives, for $U$ a nonzero span of dimension at least $r$ and normalized maximum degree at least $d$, at least
$$
           \min(r+2(n-1), n+d)
$$
dimensions after $n$ shifts. Indeed if a growth step adds just one dimension, the span at that step consists of multiples of a single polynomial through a degree bound. Including the original span and its last shift forces that bound to be at least $d+n-1$. This is the [earlier growth argument](../strips/Strips.lean#L90).

For the sign projection use all 88 planes. The [common divisor bound](argument.md#shift-counts-for-a-proportional-pair) with $b=32$ gives normalized maximum degree at least 224 except at the indicated cost. Rank below 34 implies at least 47 dependent insertions among the 80 low planes, each with preceding span of dimension at most 33. This costs at most $2^{80}(7/8)^{47\cdot223}$ on the grid. Thus we get at least 480 full dimensions and 416 short dimensions.

For the third projection use the first 54 stops. To avoid any conditioning on which indices stop, count their possible locations before estimating probabilities. A rank below 48 needs at least seven dependent insertions when the preceding span has dimension at most 47. If the first three are zero, count that event separately. Otherwise a common divisor must divide the first nonzero member of those three and has at most $2^{264}$ possibilities. A normalized maximum degree less than 224 forces each of the last 51 stopped columns into the same space $fP_{223}\cap P_{264}$ of dimension at most 224. The divisor $f$ is fixed from the first nonzero member before testing the last 51. The failure bound on the grid is at most
$$
 2^{80}\left[
  (10(3/4)^{209})^7+
  (10(3/4)^{256})^3+
  3\cdot2^{264}(10(3/4)^{32})^{51}
 \right].
$$
In the first term choose the seven dependent times directly among 80. In the last two terms choose the schedule of the first 54 stops. For each fixed schedule keep the necessary conditions at the specified times. Dropping other conditions only enlarges the event. The first three zero tests have $d=0$. For the divisor term we can condition on the first three designated times and union over their candidate factors before exposing the rest.

The growth bound at lengths 247 and 183 gives at least 471 full dimensions and 407 short dimensions. Thus $g\ge506+480+471=1457$ and $h\ge440+416+407=1263$. The [exact calculation](dimensions.py) combines the grid exceptions with the density cost, then adds the original-law exceptions for the raw and sign degree tests. The helper loss is below $2^{-159}$. With $D=17402$ the list dimensions are at most 15,945 and 8,069. Counting lines of multipliers gives a per-row bound below $2^{-130}$. The opening still costs all 511 coefficients. A sixth class with the same available directions exceeds the current estimate.
