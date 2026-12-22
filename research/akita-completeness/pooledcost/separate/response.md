# Pricing the response with no tail preservation test

Here $\Delta\le47$ is the sum of deficits in [the local projection argument](../windows/local.md). We use the original selected prefixes and prospective masks, including both members of every pair. All averages on a prefix event of mass p use its actual weight, with zero padding before arrival or after an exception. An event can have fractional boundary weights.

## Counting the late blocks once

For rows 66–108 use the gains $h_r$ of the complete labels over those touching preceding rows as in the local projection. The losses satisfy $h_r+d_r\ge44$ and $\sum_r d_r\le\Delta$. At most one row has $h_r<20$. At most two have $h_r<25$ because three such rows would cost at least 60. When $\Delta\le19$ all gains are at least 25.

For column j use the two middle sides $w=171(j-1)\bmod512$ and its translate by 512. For side w retain the five rows
$$
 \left\lfloor (1024b+w-15808)/128\right\rfloor,\qquad b=24,\ldots,28
$$
unless one has gain below 25. In that case keep four with gain at least 20. The projection margins are $32\cdot25>6\cdot129$ and $32\cdot20>6\cdot103$. These tests apply to the corresponding local observations. The four-channel comparison with **one** common late block is still available, since at most one of the twenty row indices has gain below 20. Use it separately, even when its block is absent from the first list. Each term of the high-plane carry correction can always use the four-row estimate with its own shifted column.

Classify a side as ordinary if $i=0,1$ in [the table](prices.md#two-measured-quantities), and as other otherwise. The weights are $c_i$ on each side. [profiles.py](profiles.py) enumerates all 1,024 sides, checking five different rows on each. The full weights in the two classes are 156,896 and 158,688. A row occurs at most 128 times. Twice the largest row weight within each class gives respective upper bounds 52,130 and 49,382 on the weights using four rows. This bound uses no distribution on the identity of a weak row.

## A sixth norm on each side

Use the [carried inequality and notation](../sixth/README.md#price-before-integration). Write $X_0$ for the low centered pair (called X there), $Y_1,Y_2$ for the two centered middle channels, $X_H,Y_H$ for the corresponding centered pairs at the high address, and Z and J for the off-diagonal and centered diagonal terms. Write $h=6405/32+(2267/2150400)U$ for the height with total input energy U. Use $O=O_j-4816$ on the ordinary classes and zero elsewhere. For the upper comparison replace a structurally zero opening by zero deviation. With
$$
 B_i=X_0+2Y_i+O+Z+J+(5/4096)(16Y_H+X_H),\qquad i=1,2,
$$
the pass inequality gives
$$
 R_j\le ((B_1+B_2)/2+h-600)_+.
$$
Use the raw extensions of $B_i$ on failures. The inequality there follows from $R_j=0$. At a single prefix put $N_i=\|B_i\|_6$ on the common proposal law. By the triangle inequality and convexity,
$$
 \mathbb E R_j^6\le \tfrac12\sum_{i=1}^2\left(N_i+(h-600)_+\right)^6. \tag{5}
$$

To estimate the mean of $N_i$ on arbitrary prefix events use [the local comparison](../priced/events.md#joint-and-separate-low-comparisons) with the joint four-low-cell projection and l late rows as above. We give the degree-six extension explicitly.

1. For $2Y_i$ use [the paired shift calculation](../sixth/paired.md) through degree six, with no early blocks. For a term with m nonconstant sites and integer s satisfying $ms\le64$, apply the low comparison to the product of four factors raised to s. This fixed test of the four low cells lies in $[0,1]$. Its mean error before selection is at most $2^{-153}$ by [the four-cell lemma](../basis/cells.md#four-simultaneous-low-cells), since one rank is at least 1,001. Drop all late factors in this error. Only on the constant comparison mean apply the l-row local projection. With upper factors $a_j,b_j$ for the late and low grids this gives the powered bound
$$
 \tau\left(\prod_{j=1}^m(a_j b_j)^s+2^{-134}\right)
 \le\tau\prod_{j=1}^m\left((a_j b_j)^{ms}+2^{-134}\right)^{1/m},
 \qquad \tau=201/200.
$$
   The density covers first-passing selection and the enlargement of the l late grids. This placement of the error is `Local(l,True)` in [shifts.py](../sixth/shifts.py). No late comparison given the entire earlier output is required. The projection is for bounded tests irrespective of degree. The shift grouping and the two signed deletions in the paired calculation are valid through degree six on the original sign law.
2. For a nonconstant low factor in $X_0+2Y_i$ use [the common-phase estimate](../../middlepartial/moments.md#low-projection-with-an-arbitrary-middle-phase) with the one mixed block and no mask polynomial. It freezes the other three channels within the comparison. Use the second norm with coefficient $P_k=$ `pair(k,1)` in [low_projection.py](../../middlepartial/low_projection.py) for each $1\le k\le6$. Here `repeated` calls the single-block loss and `pair` expands the two low channels at the specified degree. Every remaining middle factor costs at most 56,000 in absolute transform mass. Use no signed deletion in this error. If $x_k$ are the low pair grid moments and $y_d$ the event bounds of step 1, the upper means of nonnegative envelopes for the signed moments through degree six are
$$
 r_d=\sum_{k=0}^d{d\choose k}x_k y_{d-k}
        +(\tau/p)^{1/2}\sum_{k=1}^d{d\choose k}P_k56000^{d-k}.
$$
   This is `response` with one block. It also supplies the conservative low-only bounds $\ell_d$ by adding the same error to $x_d$.
3. For ordinary openings apply [the individual opening projections](../priced/events.md#opening-and-high-resources) with this deficit. After the binary cap the point is independent of the proposal masks. Use [the sixth-power expansion](../sixth/README.md#mean-bounds-on-arbitrary-events), including the **nonnegative** cubic moment and the absolute quintic bound. With $N=157353$ take
$$
 v^6\ge r_6+.006r_6^{5/6}+15Nr_4+20\cdot4300000r_3+
 45N^2 r_2+18\cdot9520N^2\sqrt{r_2}+3\cdot9520^2N^2 .
$$
   For the other classes take $v^6\ge r_6$. The positive sixth root bounds the event mean of the prefix norm by Jensen.
4. Compute the event bounds on the height and quadratic scale a by [the dense resource calculation](../priced/events.md#opening-and-high-resources), maximizing over all layouts, with the one dense opening defect at the cap. Apply the [edge estimate](../edge/README.md) and triangle inequality to add
$$
  2.48456a+2.90403+(5/4096)(16y_6^{1/6}+\ell_6^{1/6})
$$
   to v, this time with the high address using four rows. For $Y_H$ take the mean of the two doubled-channel terms. Both have the same bound. This establishes the required upper mean on $N_i$. Its [deterministic cap](../sixth/README.md#mean-bounds-on-arbitrary-events) is 51,000 and $h\le1108$.

Pay $(204+427)10^{-12}+2^{-32}<10^{-9}$ for the [fixed-word, ordinary and local losses](../priced/README.md#reached-means-and-losses). There is no loss for a bound on image energies. The response calculation uses only $e_{ja}\le14336$ from the definition of a cell.

## Integrating the two types of side

[profiles.py](profiles.py) constructs decreasing upper lists for $N_i$ and h at 481 masses. It checks domination of the event means down to the next grid mass and the cap on the initial segment. This implies upper-integral domination between grid masses by nesting fractional events and monotonicity of upper averages. Pad by zero after the retained mass. By [the sorting inequality](../../signed/README.md#combining-dependent-prices), align these lists and use $(N+(h-600)_+)^6$, an increasing separately convex function with increasing differences. The same bound holds on each initial integral by restricting to an event first.

Within either type of side write x and z for the aligned lists from five and four blocks, F for its full weight and B for its upper weight on four blocks. If the actual weaker weight is b, then pointwise
$$
 (F-b)x+bz\le Fx+B(z-x)_+=(F-B)x+B\max(x,z).
$$
The final expression is decreasing and $F\ge B$. This uses a common list of bounds before comparing the two weights, so it never subtracts an upper bound on a physical integral. For $\Delta\le19$ use only Fx. Add the two types and divide by $1024\cdot10^{26}$ using (5). This gives a decreasing upper list for the retained $\mu$.

[separation.py](separation.py) integrates that list and its increasing convex transform $\Phi$. Add the loss once to bound X on **all** prefixes because the actual fee is clipped at one. Separately use the retained mean with (4) to bound the joint probabilities in [the table](README.md), charging loss directly in (1). This proves the response columns without any new comparison on images.
