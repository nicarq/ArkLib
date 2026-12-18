# Energy entering L2

Use the [fixed inputs and ideal experiment](README.md). All norms here are taken on the subprobability of earlier histories reaching the L2 search, with any extra restrictions required for a local estimate. Extend by zero. Removing restrictions on a nonnegative integrand and using one prospective draw each at L0 and L1 costs at most $251/250$ on the expectation by [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). We never divide by the chance of reaching L2.

## From raw T0 images to 16 consecutive outputs

Use the [native digit order](../law/prefix.hpp#L11), [image placement](../moving/history.hpp#L120) and [stride 16](../moving/history.hpp#L34). The first 16,768 big slots precede T0. The slot in column $j$ of L1 block $b$ has index $s=256b+j-16768$ within T0. Write $s=11i+u$ with $0\le u<11$. For $66\le b\le108$ these slots are inside T0. The slot’s eight 256-coefficient pieces read consecutive layer numbers $8u+t$, $0\le t<8$, of image $i$. Division by 11 gives the native group and remainder gives the balanced radix-eight digit.

Select slots with $8u\bmod11\le2$. All eight digits are below the top plane. They are distinct digits in **one native group of 256 field words**. Require row $i$ to be active. Its image is uniform in the big ring since one short nonzero entry is a unit in both factors. This comparison concerns one image alone, even when two images coincide. On the lower ten digits of each word the uniform grid has density cost at most $2^{32}/q$ because each residue modulo $2^{30}$ occurs at most four times. On a whole group use $\rho=(2^{32}/q)^{256}$.

[The layout calculation](front.py) checks all 256 columns using just the active residues of 862, 864, 959 and 961. For period eight it finds at least three selected blocks per column. For periods one, two and four it finds at least eleven. The repeated-band and two-type examples have all rows active and can use eleven. Write $h$ for this lower count. [controls.py](controls.py) reconstructs the counts starting from the native groups.

Consider 16 consecutive output coefficients starting at a multiple of 16. For a fixed selected block, positions $i=0,\ldots,15$ and shifts $s=0,\ldots,127$ access the 2,048 different residues $i-16s\bmod2048$, up to a common translation. These are distinct input **digits**, including when multiple digits come from one field word. Thus the grid comparison supplies independent radix-eight values for all these accesses. See [slotDigits and distinctResidues](ShiftPrice.lean). The negacyclic wrap changes signs only.

## L1 low squares

Freeze all L1 supports. On the fixed parity grid the low square $x(z)^2$, $x(z)=((z+8)\bmod16)-8$, has eight characters $\exp(2\pi \mathrm i k z/16)$ with $0\le k<8$. The sum of the per-mode maxima of the two absolute coefficient sets is at most 64.001. This is checked with the [existing interval transforms](../residue/verify.py#L74). The parity depends on the setup and supports. The envelope is taken before either is averaged.

Let $D$ be the weighted average of the 16 low squares with weights $1,2,2,2$ repeated four times and denominator 28. Expand $D^8$, grouping frequencies modulo eight at each output. The all-zero group gives exactly the moment under independent uniform samples on the fixed parity grids. For its upper bound $P$ the checker expands the eighth moment using the larger one-site moment at each degree zero through eight. All weights are nonnegative.

In every other group, keep one selected block. Integrate its 31 independent signs, discarding other factors after bounding their moduli by one. Each retained site gives the absolute cosine of $\pi\sum_i k_i a_i/8$ with the applicable wrap signs. On the digit grid at least one coefficient $k_i$ is nonzero modulo eight. Averaging the doubled phase over its eight uniform values gives zero. Therefore the mean squared cosine is $1/2$, even given the other coefficients at the site. The 31 sites read disjoint grid variables. By Cauchy–Schwarz their absolute product has expectation at most $2^{-31/2}$. The checker allows $0.5000000001$ per squared factor and uses $1/46340$ for the product. This handles the actual common support. Freezing any of the other responses while applying the grid comparison would need additional justification.

By the coefficient triangle inequality the nonconstant mass costs at most $64.001^8$. Thus
$$
 \mathbb E[1_I D^8]\le(251/250)(P+\rho\,64.001^8/46340)\le26^8.
$$
A 128-scalar physical cell combines eight such groups by the norm triangle inequality. Its energy has eighth norm at most $224\cdot26$.

## L1 middle, high and opening squares

For the carried middle value $y(z)=x((z-x(z))/16)$ expand $y^{16}$ on each parity grid of size 128. For frequency $k\in[1,64]$ the character is $\exp(\pi \mathrm i k z/128)$. For $k\le16$ all the per-sign cosines are nonnegative because the L1 multipliers have magnitude at most four. Drop a conjugate pair only if its real coefficient is nonpositive on both grids. At all other frequencies use the maximum coefficient magnitude on either grid, counting 64 once.

Retain $h$ usable blocks for a scalar. Apply Hölder with exponent $h$ to their products of absolute cosines. Each block separately has 31 independent grid accesses and density cost $\rho$. Thus each charged amplitude at $k$ has multiplier at most
$$
 \rho\left(\frac18\sum_{a=-4}^3|\cos(\pi ka/128)|^h\right)^{31}.
$$
This permits complete dependence of the actual images across blocks. Add the constant directly. After selection [the rational bounds](front.log) give $\|y^2\|_8\le52$ for $h=3$ and 48 for $h=11$. The [previous high-square bound](../pairenergy/spectrum.md#the-earlier-response-and-opening-digits) gives nine on a pass.

An [L1 partial](../moving/points.hpp#L87) at one carrier position is a multilinear polynomial in twelve fresh coordinates over $K=\mathbb F_{q^4}$. Fix the earlier witness before these draws. If constant, evaluate at a Boolean vertex. Its value is a single source coefficient of magnitude at most four, possibly zero. Otherwise choose a variable with nonzero derivative polynomial. The derivative vanishes on at most $11/q^4$ of assignments of the other variables by polynomial zero counting. Off this set the partial is uniform on $K$ as the chosen variable varies. Each field coordinate is then uniform. The balanced radix-16 string comparison costs $2^{32}/q$. A square in any opening plane therefore has eighth norm at most 47 by
$$
 \frac{251}{250}\max\left(4^{16},\ \frac{2^{32}}{16q}\sum_{i=-8}^7 i^{16}+\frac{11\cdot8^{16}}{q^4}\right)\le47^8.
$$
Each comparison uses just one coordinate on the shared point. The bound survives arbitrary dependence among all the partials.

## Splitting the high pair

For output column $j$ write $r=171(j-2)\bmod512$, $l=171(j-1)\bmod512$. The high pair reads cells $r,r+512$ of each block. Include blocks 0 through 14 and 29 in set $A$. Also include block 15 if $r<448$ and $l<448$. Set $B$ contains the other whole blocks. This choice leaves all [retained middle blocks](modes.md) in $B$.

Use [the previous autocorrelation](../pairenergy/spectrum.md#autocorrelation-of-a-set-of-cells) $R$, physical energy $U$ and constants $\kappa=171/10^6$, $\xi=1465/10^6$. Write $a,b$ for upper bounds on $\|\kappa R(A)\|_8,\|\kappa R(B)\|_8$. The first fifteen blocks contribute eight cells per response plane and six openings. Block 29 contributes the [actual suffix cap](../pairenergy/spectrum.md#three-sets-in-the-physical-layout) $c_r$. There is one extra opening if $r<448$. With $o_A,o_B$ indicating its location and $y_h$ the corresponding middle-square limit, first calculate the original allocations
$$
 a_0=8\kappa[224(8(26+y_h+9)+(6+o_A)47)+c_r],
 \qquad b_0=\kappa[G+8\cdot224\cdot47\,o_B].
$$
Use $a=a_0+9735\kappa o_A$ and $b=b_0-9735\kappa o_A$. When the extra opening belongs to $A$, the second cell in block 15 is an individually priced image that must move with it. The [check of the corrected allocation](../pairedlaw/kernel.md#correction-to-the-earlier-split) reproduces the original ceilings and shows that they remain sufficient in all affected cases.

Here $R\le8U$ handles all cells except the T1 images. Use [the group spectrum bounds](../pairenergy/spectrum.md#an-upper-comparison-for-the-spectrum) for those images, on their own marginal at position $r$. For the unequal-column case use groups of sizes 10, 10 and 4. For the two examples use four groups of five and one of four. Include at most four other images separately. The common upper bound is $G=212560$. For equal columns use seven pairs, the [ten late images together](modes.md#ten-late-rows-even-after-the-early-products) and up to four singles, giving $G=7\cdot16390+68650+4\cdot9735=222320$. The high and middle comparisons need no joint uniformity with each other.

As before set $d=\xi(U(A\cup B)-25\cdot14336-28\cdot6000)_+$. The 25 covers sixteen lower response cells, up to seven openings and two suffix cells. Only the eight high cells and positive image excesses remain. Therefore $\|d\|_8\le\xi(8\cdot224\cdot9+28\cdot175)\le30.81$. The program rounds $a,b$ up to hundredths at each position. [The mixed calculation](joint.md) uses all three bounds.
