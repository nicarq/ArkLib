# A full word window in the last T1 row

Under the [original law](../law.md), the [price argument](price.md) gives
$$
        \mathbb E[1_{R_2}D]\le 11.816314924
$$
for every fixed admitted request. The earlier ceiling was [11.832063256](../narrow/README.md). This is an upper bound on a charge that may exceed one. It leaves the joint probability target open. All comparisons use the same 73,231-byte direct proof, proposal law and retry limits.

The new source for the estimate is the nonlinear S1 row 109. It reaches the low channels 64 through 191. This page proves a local uniformity estimate on the 128 words used by each of those cells. It extends the [fourteen-word observation](../twosides/setup.md#one-address-set-free) by counting incidence components that meet the unit locus.

## Choosing the free positions

Use the [shared ideal setup](../../historymass/README.md#experiment), the [corrected radix-eight root response](../../reference/model.py), [S1 and S2 order](../../moving/history.hpp#L94) and [digit map](../../law/prefix.hpp#L11). Write $q=2^{32}-99$, $F=\mathbb F_q$ and $R_n=F[X]/(X^n+1)$. Fix the nonzero root, ordinary query and setup-independent early coins including a raw L0 coefficient pass. For rows through 108 take all [live rows](../../shifts/argument.md#which-rows-are-active) and let A be the set of their residues modulo eight. Put $d=|A\bmod4|$. All these data precede setup integration.

Take the following two sets of setup slots, also indices of root columns.
$$
 J_r=\{153\le c\le 183:256r\le6c,\quad 6c+5<256(r+1)\},
 \qquad J_3=[153,169],\quad J_4=[171,183].
$$
For each set containing an occupied root column, choose such a column before sampling L0. A pass on which the six response digits there all vanish costs at most $2^{-128}$ in raw mass by [the one-column argument](../activation.md#selecting-an-active-block-before-the-setup). Thus outside the two exceptions, $3\notin A$ permits taking $J=J_3$ free of occupied root columns. Likewise $4\notin A$ permits $J_4$. If both are in A, use neither. Below we suppose a free J exists and write $j=|J|$.

Freeze the setup outside J. This fixes all T0 images, the formal high quotient A0 since the root response on J vanishes, and every S1 slot before the suffix beginning at column 128 of row 109. E0 and the consistency output were fixed by the earlier choices. Observe all eight ordinary B0 products and the D0 product. These are affine in the remaining $j$ big polynomials, with linear part fixed by the exterior. Once observed they fix all of S1. Indeed the two later rounds of bit compression use tape only below big slot 32 by [the compression order](../../moving/history.hpp#L74). In particular the last T1 row is now affine on this observation fiber, and the still-free variation is uniform on its kernel.

## How many scalar observations

Each B0 slice b uses the 128 T0 images starting at $128b$. At big address c its eight width-256 multipliers come from relative image $\lfloor c/11\rfloor$ by [the tap layout](../slice/README.md#read-positions-and-independent-inputs). Let k bound the number of slices with any active such image. In both choices of J the starting S1 row
$$
  \lfloor(16768+11(128b+\lfloor c/11\rfloor))/256\rfloor
$$
is at most 108. The residues modulo eight in order of b are $2,7,5,2,0,5,3,0$ for every $c\in J$. Each residue modulo four occurs twice. Thus $k=2d$ suffices, and we can use four if $d\le2$.

Let $\ell$ be the larger component rank of the eight reduced B0 outputs over the two fields of $R_{256}$ on the $8j$ free width-256 inputs. Let W be the scalar row space of the ordinary observations in the constant-product pairing on $R_{2048}^j$. It is fixed at the exterior. Its dimension is at most
$$
          D=256\ell+255k+511.
$$
Indeed the reductions cost at most $128\ell$ in each component, each varying product needs at most 255 additional high coefficients, and D0 has at most 511 genuine coefficients.

If $\ell>0$, select $\ell$ independent B0 rows on a larger component, using only the exterior. The first has a nonzero short multiplier, a unit in both components by the [two-factor argument](../coupled/side/digits.md#why-one-b0-output-is-available). Take all 256 coefficients of its reduction and the first 128 coefficients of each other selected reduction. These $m=128(\ell+1)$ words are jointly uniform **before** observing the products. Indeed conditional on the opposite component the other first halves are invertible affine readings of their independent chosen components, by the factors $X^{128}\pm\iota$. Their joint law is unchanged by the conditioning or the first chosen component. Unfreezing gives both components of the first row uniform and independent of those first halves.

Write $s=(S_1[109,c])_{c\in J}$. Slot c in this range consists of negative bits of the eight reductions. The 256 scalars beginning at offset $256((6+b)\bmod8)$ are minus bit $c-152-\lfloor(6+b)/8\rfloor$ of the respective **negated** canonical field words of slice b. This is the [F0 placement](../coupled/side/digits.md#which-side-to-choose). Therefore $jm$ selected coordinates of s are $jm$ distinct negative bits of the uniform words. Any pattern on them has probability at most $(2^{32}/q)^m 2^{-jm}$. No independence from the other coordinates of s is needed.

## Counting a lost projection on the unit locus

Take any 128 successive coefficients of T1[109]. Rank loss on the observation kernel gives a nonzero linear functional on these coefficients whose pullback lies in W, by [rankLoss](../../shifts/Fiber.lean). Represent it by $g\in R_{2048}$ using the constant term of a product. The 128 reversed exponents become degrees at most 127 after removing a unit monomial. Every such nonzero **F-rational** g is a unit, since both irreducible factors have degree 1024. The necessary condition is
$$
                            g s\in W .
$$

Set $N=2048j$. Over the algebraic closure, use homogeneous coordinates $([s:t],[g])$ in $\mathbb P^N\times\mathbb P^{127}$. The above condition cuts the Segre image by linear equations. Its components have total degree at most
$$
                        \binom{N+127}{127}.
$$
This is the degree of the original Segre variety from the leading coefficient of its Hilbert polynomial. For each cut retain contained components and apply the hyperplane degree inequality to the others as in [the degree calculation](../../shifts/argument.md#degree).

Discard the components missing the open set $t\ne0$, g invertible. This keeps every required pair over F. On that open set take $t=1$ and normalize one nonzero g coordinate to one. On each such chart the incidence is isomorphic to W times the unit part of the chart, via $([s:1],g)\mapsto(gs,g)$. Its inverse uses the regular map $g^{-1}$ on units. Every retained component consequently has dimension at most $D+127$. This open restriction is important since g may have zeros after scalar extension.

For a chart with $g_a\ne0$ count only the selected coordinate patterns of $s/t$. On the Segre image these are ratios $(s_i g_a)/(t g_a)$ of linear coordinates. On an irreducible component meeting the chart, if every selected ratio is constant, there is at most one pattern. Otherwise cut by setting a nonconstant one to zero or minus one. Each cut is a proper hyperplane section, reducing dimension and preserving the bound on the sum of the degrees. Discard any new components missing the chart. Induction as in [gridSections](../../shifts/Fiber.lean) gives at most $\deg(C)2^{\dim C}$ projected patterns for component C. Free unselected coordinates never enter the count.

Summing over charts and using the bit probability, conditional on any exterior with $\ell>0$ the probability of failure on this window is at most
$$
  (2^{32}/q)^m \,128\binom{2048j+127}{127}\,2^{D+127-jm}. \tag{1}
$$
Take the maximum over possible positive ranks before integrating over the exterior.

If $\ell=0$, every reduced B0 multiplier on J vanishes. Its representative has degree below 256 so the formal multiplier vanishes as well. Only the D0 row space remains, fixed **before** any setup is sampled. Use that fixed W of dimension at most 511 for this implication, then forget the zero-rank restriction. For any fixed active slice, the [marginal B0 reduction](../coupled/side/digits.md#why-one-b0-output-is-available) supplies the 256 words with extra cost $2^{-44000}$. Bound this part by (1) with $m=256,D=511$ plus that cost. This is an unconditional estimate on the intersection with zero rank.

## Passing to the low cells

Each of the 128 S2 cells at $15808+128\cdot109$ through $29887$ is one radix-16 plane on one of 16 contiguous 128-word windows. The [rational calculation](rank.py) verifies the placements, the bounds for every rank and the sum over these windows. With $d\le2$ the failure mass for the chosen J is below $2^{-244}$. For $J_3$ it is below $2^{-199}$ even allowing all eight varying slices. See [the margins](rank.log).

For one cell use only its own window success. Its 128 words are then uniform on those local fibers by translation. The balanced radix-16 grid comparison costs $(2^{32}/q)^{128}$ on a nonnegative test. This is at most the old half-row factor $(2^{32}/q)^{1024}$. The [one-channel mask argument](../../lowcost/low_charge.md#a-conditional-moment-from-one-channel) discards all other block factors in modulus, and so the same T1 error bounds apply. It requires no simultaneous uniformity of the windows, of two planes of the same words or of any earlier images. The geometric and physical steps on this page are written arguments. The arithmetic and [Lean inequalities for the price](price.md) check separate steps.
