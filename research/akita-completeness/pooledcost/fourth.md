# The uncapped weighted fourth-power test on periodic rows

Fix the raw experiment of fourword/residual/README.md, equation (2), including all preceding honest stops, at the locked revision in reach.md. Use its T with the original thresholds. Let E require reaching L2 with enabled allowance and positive multiplier as in fourword/residual/envelope.md. Include the tensor stop even if considering a version that merely extends through it. Use the original unselected mask draw at L2. Take any fixed ordinary query.

Under the earlier written comparisons listed below, the following lower bound holds.

$$
 \mathbb E_{\rm raw} 1_E (T-1480)_+ >17.
$$

It holds for every admitted nonzero repeated row with digit-column period in 1–10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40, permitting a partial terminal period. It also holds for admissible fixed signed copies with signs repeating after 16 rows and periods in 1–10, 12, 14, 16, 18, 20, 32. If all original field values equal a constant c other than zero the bound improves to **130**.

Even the high-input term alone suffices for this obstruction. In particular, the sufficient expectation target 4.8 in fourword/residual/README.md cannot be uniform. The same conclusion holds if the zero-multiplier guard is omitted. This says nothing adverse about the smaller neighboring-digit test in envelope.md or the original charge. The one-draw pooled proposal cost can vanish while the displayed statistic is large.

## Submeasure and sources

Use a good submeasure G inside E, of unnormalized mass at least $p=0.99672$. The early stops and the guard estimate are in reach.md. Reserve the underlying comparison exceptions on the raw law, including noninvariance (oneextension/masks.md), the late-product determinant (fiveactive/sources.md, signedcopies/rows.md), and the image comparisons before any transfer to first success (oneextension/README.md § Image comparisons and exceptions). Also remove the zero common T0 image, of mass $q^{-2048}$, and the E1 augmented-rank exception in earlierenergy/earlier.md § E1 and the suffix, at most $2^{-63}$ per dense label. The slack over 0.99672 exceeds $7\cdot 10^{-7}$, enough for these losses even counted separately over 45 labels and for all activation losses below.

Here and throughout, an upper comparison $D_0=201/200$ applies **only to nonnegative tests of the projected coordinates it covers**. It includes the grid enlargement and more than the needed one-draw density. Use a different projection for each integral. Do not condition on G. Write $\langle f\rangle=\mathbb E[1_G f]$ and $\|f\|=\langle f^2\rangle^{1/2}$. When multiplying by indicators in the Lean inequalities take the value zero elsewhere.

We need live sources in the image comparisons, since a structural zero could bias the lower bound. All indices start at zero.

1. The common T0 image x is uniform. A nonzero short polynomial in the repeated row recurs beyond address 255. It repairs arbitrary changes in the first 256 setup entries, which therefore stay uniform given x. The 60 early S1 rows are nonzero by noninvariance and $6p_{\rm period}\le240$. Each contains the whole slot period. Rows 65 through 108 contain at least one entire copy of the nonzero signed image digits. For a nonzero constant field input the E0 partials are 64 copies of c in the first basis component, with the other components zero. This follows by summing all multilinear weights. Thus each row 60 through 64 is also nonzero for these inputs. Each of the indicated nonzero S1 rows uses only fixed data given x and early coins, so its T1 product is uniform by a short unit and the free first 256 entries. We exclude row 109 from this argument.
2. Each S2 block 0–11 contains a whole low L1 digit cell. Each such cell vanishes with probability at most $D_0(16^{-128}+2^{-390})$ on the raw L0 pass. Use the indicator Fourier expansion with unit total absolute mass and the low estimate below. In blocks 12 and 13 at least one raw E1 scalar polynomial is nonconstant. Indeed the early period has two different slots, and Boolean column and lane choices at some scalar offset see the difference. The same holds in block 14 by the augmented-rank argument for a late E1 row. Each chosen scalar is zero on at most $12/q^4$ of the E1 points. The choices precede this point.
3. Each S2 block 15–29 includes at least one T1 cell from a nonzero row above, including block 23 with rows at least 66 and block 29 with part of row 108. Its vanishing costs at most $D_0 16^{-128}$. Trace packing preserves whether a cell vanishes. The signedcopies/body.md, point15.md and tail29.md comparisons, or their cyclic29/README.md and signedcopies/sixteen.md replacements, now apply without any structural zero. They give whole T2 words in blocks 0–28, and individual whole or separately uniform half outputs in block 29. The number of split positions at the start of block 29 is respectively 0, 1 or 4. These are the separate comparisons of splitprice/README.md. Here a split means lack of a joint law across coefficient halves. That split describes a different calculation from the choice of rows for the original centered multiplier.

## Energy moments on G

For an ordinary cell let $e$ denote the squared norm after trace packing. On the complete balanced digit grid this is a sum of 32 squares with weight one and 96 with weight two. Its mean is 4816. Write $z=e-4816$. Its second and fourth centered grid moments are 157352 and 74125360508. For twice a half energy the corresponding moments are 314704 and 295887061216. The exact counts are checked in [weighted.py](periodic/weighted.py).

For each of the following ordinary cells use
$$
 \langle z\rangle\ge-15,\qquad \|z\|\le398. \tag{1}
$$
These are a single whole T2 cell, a T1 cell from the live rows specified above, an E1 cell from rows 65 through 109, and an L1 low digit cell.

For T1 and T2, drop unrelated indicators on each nonnegative test and use the uniform word comparison enlarged to complete digit grids. For E1 use one full T0 label of either sign in this row and the 176 by 128 augmented test of earlierenergy/earlier.md §§ E1 and the suffix, carriedcost/repeated.md and repeatcost/response.md. Conditional on the earlier coins and a good label, every nonconstant character on a single basis array has bias at most $11/q^4$. The fourth-order absolute Fourier mass bound $(224\cdot1200)^4$ therefore costs less than one unit in this moment. The same bound covers orders one and two. For the low cell use the nontrivial character bound $2^{-390}$ before density from carriedcost/repeated.md § The earlier L1 low and middle cells and repeatcost/response.md § Using signs without duplicating a word. Apply this after removing the L1 pass using the residue extension. The Fourier mass of z is at most $14336+4816$. These bounds allow at most one extra unit in the second and fourth moments before density. The joint-grid assertion below concerns T1 only.

To justify the first inequality of (1) under just upper comparisons, use the nonnegative test $(1300-z)_+$. On the complete grid its expectation is at most
$$
 1300+\frac{27\mathbb E z^4}{256\cdot1300^3}
$$
by the pointwise bound $(z-t)_+\le27z^4/(256t^3)$. When using character comparisons, **first** majorize this test by the nonnegative polynomial $1300-z+27z^4/(256\cdot1300^3)$. Its grid expectation uses the centered first moment. The first-order Fourier errors after density are below .001 and the fourth moment has the one-unit slack. Thus
$$
 -\langle z\rangle\le 1300(D_0-p)
    + D_0\frac{27(74125360508+1)}{256\cdot1300^3}+.001 <15.
$$
The same argument on doubled half cells uses 1900 and gives 21. Positivity of the majorizing polynomial follows by the same pointwise bound, or by maximizing $(z-t)/z^4$ on $z>t$.

For any two early T1 rows four apart, the projected products are independent on their full raw fibers. Ten late rows distinct modulo eleven in 68–108 may be adjoined. This is fiveactive/sources.md § Two early rows and ten late rows, with oneextension/masks.md supplying noninvariance in place of the earlier lane hypothesis, and signedcopies/rows.md for signed copies. The needed 12 cells take at most 1536 native coordinates. Thus the norms of a pair sum and a sum of twelve centered energies on G are at most 563 and 1378, respectively, from $D_0 n\cdot157352$ under the square root.

### The carried middle cell

For one L1 carried middle cell,
$$
                    \|e-4816\|\le1057. \tag{2}
$$
Use earlierenergy/earlier.md equation (1) as extended in carriedcost/repeated.md to four identical copies per slot, and repeatcost/response.md for the fixed mixed signs. All four occurrences of each given slot have a common sign since the input signs repeat after 16 rows and their T0 labels differ by 256. The argument permits different signs at different slots. The shared x is enlarged once. The comparison for a repeated orientation uses $F_2^2$ where the earlier signs argument uses $C$ or $J$, both of which dominate it. It requires only the lower digits after top-plane deletion. Retain the actual carries.

For completeness, let $f(z)=d_{\rm mid}(z)^2-43/2$ on the 256 residue classes, and let $c_s(k)=2|\widehat{f^s}(k)|$ for $s=1,2$ and frequencies $1\le k<128$, $16\nmid k$. Other nonconstant frequencies are absent or conjugate duplicates. Use the factors $b_{n,r}(k)$ of the cited equation for n distinct sites, with at most r taps in one lane. For the diagonal terms the bound is
$$
 416\left(1513/4+D_0\sum_k c_2(k)b_{1,1}(k)\right)<172091.
$$
The sum of the off-diagonal terms is at most
$$
 (224^2-416)D_0\max_{r=1,2}\left(\sum_k c_1(k)b_{2,r}(k)\right)^2 <944131.
$$
Take the sum **before** the square root. Both follow by extending through L1 failures, removing unrelated indicators from the nonnegative square, then expanding it. For $c_s$ the 16-point transform of $(x^2-43/2)^s$ is real by symmetry. Multiply its normalized magnitude by $2|\sin(\pi k/16)|/(16\sin(\pi k/256))$. The script reuses the outward cosine and kernel bounds of earlierenergy/middle_grid.py. No cross-cell independence is required.

## Coupling the price to the input energy

For the tariff $p_i$, set $b=p_i(4816)$ and take $l$ from this table. All integers in the support satisfy $p_i(e)\ge b+l(e-4816)$ by exhaustive check.

| band | b | l | whole s | whole t | split s | split t |
|---|---:|---:|---:|---:|---:|---:|
|0|364425229|284329|128645171|398618726|193940778|433574289|
|1|212949401|147959|66379242|229242807|99614891|245829668|
|2|156335912|140041|64979540|175914465|99590689|196500393|
|3|149991891|134074|62606658|169022237|96075172|189047134|

On a whole cell use $u(e)=p_i(e)$. On a split cell use the ceiling of the collective/mixture.py convex quartic evaluated separately at both doubled half energies, then averaged. This dominates the price at their mean by convexity and the verified majorant. The table supplies
$$
 s\ge l+\sqrt{D_0\mathbb E_{\rm grid}\max(u(e)-b,l(4816-e))^2},\qquad
 t\ge\sqrt{D_0\mathbb E_{\rm grid}u(e)^2}
$$
on a whole or doubled half grid, taking separate terms before averaging the latter.

For column j let m be the image count and a the number of split images there. Its weight $W=W_j$ is the minimum of the sum of prices and m times the price at the floor average. The lower supporting line gives $W\ge mb-ml+l\sum (e-4816)$. The raw sum of prices is an upper bound. Thus
$$
 \langle W\rangle\ge mbp-l(16m+6a),\quad
 \|W-mb\|\le S_j,\quad \|W\|\le N_j,
$$
where $S_j$ and $N_j$ sum the appropriate s and t entries for the m images. Indeed the absolute deviation is bounded by ml plus the sum of the nonnegative maxima in s. This uses only a triangle inequality, including when two halves are separate. All the claimed lower bounds on the means of W are positive.

At physical column j inspect cell indices $171(j-2)\bmod512+512k$ in S2. From the first 12288 cells there are eight low and eight middle cells, with eight high ignored. From 14368 through 15807 keep E1. From 15808 through 29759 keep T1, omitting rows 60–64 unless all five are live. Ignore the remaining nonnegative terms. Count as n the kept cells other than the eight middle cells.

Among these n are 15 early T1 rows at stride four and at least ten late rows starting at or above 68. Combine one early pair with ten such late rows, group twelve other early rows as six disjoint consecutive pairs, then keep the other $n-24$ cells as singles. Let A be the sum of the n centered energies and B that of the eight middle cells. We have
$$
 \langle A\rangle\ge-15n,\quad
 \|A\|\le1378+6\cdot563+398(n-24),\quad
 \|B\|\le8\cdot1057.
$$
In the A term write W as $mb+(W-mb)$. Use Cauchy on the latter part. In the B term use Cauchy directly on W. With $d_j=4816(n+8)-201000>0$, the result is
$$
 \langle W_j(U_j-201000)\rangle\ge
 d_j[mbp-l(16m+6a)]-15nmb-S_j[1378+6\cdot563+398(n-24)]-N_j\,8\cdot1057.
$$
This bound is a **sum** over columns. Some individual lower bounds can be negative. The sum exceeds $448\cdot10^{12}$ for all three split counts. For the fixed nonzero constants there are 0 split positions and rows 60–64 are live, giving at least $3293\cdot10^{12}$. See [weighted.log](periodic/weighted.log) for the six sums by band and the exact count checks. The code takes each specified column with its actual tariff band.

## Returning to T

Let $r=1480\cdot1580^3/(1600^4\cdot480^3)$ and $d=4r\cdot655^3(371/100000)$. The original $H^*(u)$ is at least $0.00371u-90$. Use the tangent to the fourth power at 655 to obtain
$$
 rH^*(u)^4\ge1480+d(u-201000).
$$
At $u=201000$ the affine tangent gives more than 1488. On G we have $V\le(S-g/100)/\alpha<850\cdot10^9$ and $VT\ge\sum W_j r H^*(U_j)^4$. Therefore
$$
 850\cdot10^9\,\mathbb E1_E(T-1480)_+
 \ge d\,\sum_j \langle W_j(U_j-201000)\rangle.
$$
This step keeps negative summands before averaging. The lower bounds in [weighted.log](periodic/weighted.log) are 18.9436 for the 18 unsigned whole periods, 18.6394 for the two unsigned one-split periods and 17.7295 for signed copies with four splits. For every nonzero constant the lower bound exceeds 130.13.

The accepted module Pool.WeightedTail proves mean_product_lower for the two Cauchy steps, high_tangent, point and excess for the final conversion under their displayed hypotheses. The probability comparisons are written arguments and the finite sums use rational or outward integer arithmetic. These are separate from the Lean proof.
