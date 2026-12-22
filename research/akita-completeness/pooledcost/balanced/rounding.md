# Rounding at fixed column energy

Fix the actual input of one fresh L3 attempt and a physical column. Use the [original lifted signs and excluded integers](../../columns/argument.md#experiment), all 128 negacyclic rotations of the same masks and the same [colex sampler](../../slices/support.md). Each magnitude a is at most 16. Write $x_i=a_i^2/256$ for each of the 12 times 128 entries, including zeros. The column energy is $E=256\sum_i x_i$. Everything below is a mathematical upper bound conditional on this input.

## One rotation

A support s contains 31 indices per row. Let $P(s)$ denote the conditional probability that the signed sum is at least 496 or at most −529. Define
$$
 d(x)=1+p x(1-x),\qquad B_s=B\left(\sum_{i\in s}x_i\right)\prod_{i\in s} d(x_i).
$$
Take any one of the six values of $1000p$ in [knots.txt](knots.txt). Here $0<p\le 1/50$. [The signed recursion](signs.md) proves $2^{60}P(s)\le B_s$. It uses the signs only at this step. We will average $B_s$ with the same x for all supports.

Write $h=1/256$. We only use B at multiples of h. Its scaled ordinates are nonnegative and increasing. [reprice.py](reprice.py) checks all 95,233 ordinates against the signed bounds. It also checks the following inequality at the 95,231 interior points w. Put $a=B(w-h), b=B(w), c=B(w+h)$. Then
$$
 a+c-2b \ \ge\ p h(c-a)+p h^2(c+a)+\tfrac45 p h^2 B(w+1).
 \tag{1}
$$
The list extends through $373-h$ to make the last term available. In particular the left side is nonnegative. The check uses the actual grid on which we will round.

## Exchanging two fractional entries

Restrict each mask temporarily to the first 15 complete cylinders in [the colex partition](../../slices/hits.py). Give all retained supports their original mass. The retained set is a product of equal-weight finite choices.

Vary two interior entries x and y by $+h,-h$ and $-h,+h$. Use the sum of the two new values minus twice the old as the second difference. On a support containing x only, let w be the selected sum and D the product of the remaining factors. Its second difference is
$$
 D\big[d(x-h)a+d(x+h)c-2d(x)b\big]
 \ \ge\ D\,\tfrac45 p h^2 B(w+1).
 \tag{2}
$$
Indeed the expression in brackets is $d(x)(a+c-2b)+ph(1-2x)(c-a)-ph^2(c+a)$. Apply (1). We have $h\le w\le372-h$ because x is interior. The same holds for y only. This also proves ordinary one-coordinate convexity on the grid.

When both positions are selected the sum w stays fixed. With D now denoting the product over the other entries, the second difference is bounded below by
$$
 -D(4p+3p^2)h^2 B(w).
 \tag{3}
$$
Expand the two products. Use $d(x),d(y)\le 1+p/4$ and $|(1-2x)(1-2y)|\le 1$. [GridRounding.single and paired](../pool/modules/GridRounding.lean) check (2) and the factor inequality in (3). A support containing neither position is unchanged.

## Charging a double hit to two single hits

Fix the position of y on this rotation. For a support containing both positions, the row of y lies in a cylinder with k of its positions optional and selected from $[0,n)$. Its remaining positions are forced. Move y to any of the $n-k$ unselected optional positions, giving each move weight $1/(n-k)$. If y was optional this stays in the same cylinder. If it was forced, the move decreases the colex rank and stays in the retained initial interval. In either case x is still selected. This argument also applies if x and y are in different rows.

For a fixed receiving support, add back y temporarily without deleting the replacement. The resulting set of 32 positions in that row agrees with the original cylinder on all positions from n upward. **At most one original cylinder is possible.** The fixed suffixes of distinct cylinders disagree in a position specified by both. The replacement can be any of at most $k+1$ positions below n. Thus the sum of incoming weights is at most
$$
 \max_{\text{retained }(n,k)}\frac{k+1}{n-k}=\frac{23}{59}.
$$
[The suffix and load checks](reprice.log) include the boundary cylinders. At a receiving support the product in (2) contains the extra factor from the replacement, at least one. Its selected sum plus one is at least the original selected sum, since $y\le1$.

Let z be the sum of $D B(w)$ over the double hits, and let L and R sum the actual second differences over the supports hitting just x and just y respectively. The preceding movement and its version exchanging x and y give
$$
 (23/59)L\ge (4/5)p h^2 z,\qquad (23/59)R\ge (4/5)p h^2 z .
$$
Their sum covers (3) since $(23/59)(4+3p)\le8/5$. [GridRounding.move and aggregate](../pool/modules/GridRounding.lean) prove this summation for the stated row weights and cost comparisons. This proves convexity along the exchange on each rotation after averaging, hence also on their sum.

## Fixed total and the original distribution

The grid is finite. Among all feasible allocations at this total choose a maximizer of the sum over rotations with as few interior entries as possible. If two remain, vary them in opposite directions until one reaches an endpoint. Nonnegative second differences place a maximum at one of the ends. This contradicts the minimality. Thus at most one entry remains interior. Apply the ordinary chord from (2) to it. The two binary endpoints have exactly $\lfloor E/256\rfloor$ and $\lceil E/256\rceil$ ones. This is where the fixed total matters.

All d factors are one at binary entries. Restore the full support law on the two nonnegative binary bounds. In addition pay for a discarded support in the original probability by the union bound over 12 masks. The discarded fraction per row is $500166786574691/2^{98}$. With $128\cdot512\cdot10^9$ price units the extra cost rounds up to two.

Use [the rotation and balancing calculation](../../slices/support.md#exact-comparison-for-the-signed-tail) at each binary total. For every list B the old one-row inequalities are rechecked on all 338,580 shifts, with upward error at most $2^{20}$ in units of $2^{-60}$. Check the increasing convex balances for all totals through 560 and the same 8,001 pairs of row populations. The fractional last entry is interpolated only after averaging the binary endpoints. Finally take the smaller of the newly verified prices and the earlier price at each 50-unit energy knot. Each candidate is increasing and applies simultaneously at the fixed input. No physical entry is altered and no fresh rotation or setup is introduced.
