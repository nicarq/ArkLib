# Fewer setup observations give an image theorem for row 9

Work on the [explicit honest input family](../placement/argument.md), including choices with ranks 1 through 56. Use its zero ordinary point, signed entries, direct layout and one-draw ideal model. The earlier note identifies precisely 64 consecutive T2 images (indices 162–225) that fill S3 row 9. We prove a new result for the images **of that row** under A3. The other 88 outputs are allowed to be correlated or constant.

## Smaller observation tree

Each big slot has 2,048 scalars and contains 16 small slots. Retain the earlier raw observations $P_0=\{2j:4\le j\le59\}$ and $I=\{43j:4\le j\le59\}$, and observe only prefix slots 0 through 3. Previously the entire prefix 0 through 31 was observed, fixing A3 output row 0. Obtain the same intermediate witnesses by adding the following observations in their proper order.

1. After the eight formal B0 products, observe the first formal F0 compression product (at most 256 scalars). H0 has zero input. The second compression maps are in the short prefix.
2. After later T1 rows, the A1 high product and formal B1 and D1 observations, add the first formal F1 product (at most 256 scalars). The first H1 map and both second maps use at most four big slots.
3. With S2 and E2 fixed observe the D2 reduced products (256 scalars). The two F2 and H2 layers use at most 64 small slots, exactly the four retained prefix slots. See [the layout](../compression/argument.md). Then observe A2 as before.

Each observation is affine given previous answers and the fixed independent tapes. The later unknown B2 pair $Y$ still enters S3 as a parameter. The 28 omitted prefix slots overlap $P_0$ in 12 places, so the tree reads 32,768 fewer raw scalar coordinates and at most 768 new scalar observations. These counts describe disclosure, not a claim of 32,000 independent new dimensions on every leaf.

The old observation tree refines the new one. With all earlier answers fixed, the S2 input and the A2 functionals coincide. Every old kernel direction remains allowed. Hence the earlier [70-product rank test](../placement/rank.md) can only get easier. After fixing T2 the old directions translating the B2 pair while preserving the A3 products for every $y$ are also valid. Use the [translation identity](../placement/argument.md) to replace $Y$ by an independent uniform $Y'$ while retaining $(S_3(Y'),A_3 S_3(Y')^\top)$ jointly. On the new leaves the tests use only the necessary answers and T2, so their failure mass is bounded by the old $2^{-7677}$. Apply the translation on good fibers, then drop the good indicator only for an upper bound. Do not reveal the old prefix again.

## A3 rank increment

Hold the smaller pre-A2 leaf and the 236 non-designated T2 products fixed. On a passing leaf the other 64 are uniform. Also fix $Y'$. Apart from row 9, all S3 inputs are now fixed. The raw 8,192 field scalars supplying row 9 inject into strings of 65,536 logical digits in $[-8,7]$. Comparison with independent digits costs $(2^{32}/q)^{8192}<2$. This comparison is for counting across T2 outcomes. For a fixed outcome the original tape is uniform on its affine fiber with all A2 observations imposed.

A rank failure means a nonzero combination of the target outputs plus a combination of any other A3 outputs pulls back into the earlier observation row space. Choose one A3 output row $r$ with nonzero target coefficient and restrict the dual identity to whole big slots
$$
 J_r=[32r,32r+32)\setminus(P_0\cup I\cup[0,4)\cup[120,128)).
$$
All other A3 output rows disappear. The 11 other S3 rows of this output have fixed coefficients. The specified restriction uses the flat row-major matrix of [equation (35)](../refs/akita.pdf#page=32). The restricted setup directions need not individually be in the kernel because the earlier equations remain on the right of the dual identity.

Let $n=|J_r|$. A T0-bearing S1 row touches $J_r$ when a block with segment starting at $16768+11b$ has some column modulo 256 in it. Count distinct such S1 rows as $l$. Add one possible suffix if $J_r$ touches $[128,195)$. The dimension of their restricted T1 dual space is at most $D=2048(l+\text{suffix})$. Its invariance under the simultaneous big-slot shift $X^{64}$ is crucial. All other equations are charged in a scalar space of dimension at most $W$.

| Contribution to $W$ | Dimension charged | Where |
|---|---:|---|
| Formal F0, formal F1, D2 | 256 each | First 32, 16, 30 big slots respectively |
| B1, D1 | 2,048 and 512 | First 224 and 220 slots respectively |
| High A1 | 2,048 | Rows 4 through 7, since earlier columns of Z1 outside $P_0$ and below 120 vanish |
| A2 | 3,840 | One A2 output row with 30 products |
| Other A3 sources | 1,408 | Eleven products |

B0 has no active read below slot 264. Other retained raw slots are explicitly omitted. All spaces on the right are fixed as the row-9 digits vary, including the **linear parts** of the A2 observations. The right sides of those observations need not be fixed while counting across leaves.

A nonzero scalar dual on one CRT component pulls back on the $16n$ small slots to a map of rank $1024n$ in the logical digits. This uses the perfect multiplication pairing and the invertible trace packing. In the physical coefficient pairing its image $S$ consists of pairs $(c,\pm i c)$ on every small slot with the same sign. The [shift argument](../placement/rank.md) gives $S\cap X^{64}S=0$. In one big slot a vector in the intersection must have alternating lanes with $c_0=c_{15}=-c_0$. Thus $S$ intersects the invariant T1 space in dimension at most $D/2$. Adding the other equations enlarges that intersection by at most $W$. For a target using both components the map has full rank $2048n$ and the entire $D+W$ is charged.

Each independent scalar constraint fixes a pivot logical digit once the other digits are given. A rank $d$ condition therefore has probability at most $16^{-d}$ in the comparison. There are fewer than $q^{64}$ or $q^{128}$ nonzero target duals of the respective types for a chosen support. The two margins in bits are
$$
 4(1024n-D/2-W)-32\cdot64,\qquad
 4(2048n-D-W)-32\cdot128 .
$$
The [enumeration](rank.py) and [saved slots](rank.json) give the following sufficient counts.

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Available big slots | 16 | 16 | 16 | 12 | 32 | 31 | 31 | 32 |
| Allowed touched T0-bearing rows | all | all | all | all | 20 | 19 | 19 | 24 |

The least margin at those limits is 1,536 bits. Use just 300 bits and union over at most eight rows, three supports and density two, leaving failure below $2^{-294}$. The first four images have the increment over all remaining 92 for every member of the family. All eight have the increment over the remaining 88 if the four touch limits hold. At most 19 occupied later rows suffices. The saved example also touches 27 distinct later rows overall while meeting the separate limits. It can be made into a full assignment by repeating its choices over the 56 positions.

## Joint consequence with the partial

On the passing fibers integrate the designated T3 images first. The kernel increment makes them uniform even given the other A3 images. Drop that rank indicator in the remaining positive moment and then apply digit comparison to row 9. Use [the partial lemma](partial.md) for its 32 lanes of type $(9,16)$, which gives joint domination by a uniform ring partial on the passing test. This proves a moment comparison for the target products plus their partial. Only the images have the preceding conditional uniformity. No such conditional claim about the partial given the other 88 products is needed or made.

For $n$ ring outputs the [moment factor](argument.md) is $e^{896n\theta}B(\theta)^{32n}$. The [certificate](anchor.py) charges density five, the applicable $2^{-242}$ partial exception, $2^{-294}$ rank exception and the earlier $2^{-7677}$ exception. Apply the tenth-moment transfer and 1.009 once. These variables precede any L3 nonce, so the events do not need a union over L3 candidates.

| Row 9 quantity | Threshold | Ideal joint mass above threshold |
|---|---:|---:|
| Partial only | 187,000 | $<2^{-200}$ |
| First four images | 600,000 | $<2^{-191}$ |
| First four and partial | 750,000 | $<2^{-215}$ |
| All eight, with touch limits | 1,120,000 | $<2^{-193}$ |
| All eight and partial, with touch limits | 1,250,000 | $<2^{-199}$ |

These are separate [one-sided bounds](anchor.json). The last leaves 11,350,848 for the other eleven rows at $U\le11,000,000$, $H\le1,300,000$, $C\le49,152$ and the correlated L4 cap of 24,950,000. The calculation does not show those rows fit.
