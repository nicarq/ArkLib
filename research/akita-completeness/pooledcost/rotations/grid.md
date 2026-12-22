# Certifying physical row 9

Use the original [shared tape](../../historymass/images.md#where-the-randomness-comes-from) and setup-independent early coins. At a reached L2 prefix all 300 T2 images are already fixed. Their S3 slots start at $3312+8u$ for $0\le u<300$. Physical row 9 consists of slots $4608,\ldots,5119$, exactly images 162 through 225. Each of the 512 columns thus has one designated plane. All these images are from the seven blocks 16–22.

## The marginal law

Use [the linear-observation argument](../../carry/next.md#a-packed-row-built-from-linear-observations) separately in each block. Specifically use one raw proposal at each of L0 and L1, fixing the early coins including a feasible L0 response. On this comparison remove later setup-dependent restrictions for nonnegative costs. All the S1 inputs used in these seven T1 windows are fixed before the setup. Their T1 words are linear observations. A live input supplies at least 1,024 scalar dimensions through one complete half of a product. On that block the failure of joint surjectivity costs less than $2^{-19450}$ in raw mass. On every good observation the ten T2 images of this block are uniform. If the block is structurally zero, use the separate rule below. This argument allows the same addresses to occur at different levels. No joint uniformity between blocks is required.

On a live good fiber the 128 scalar words of one image are independent uniform in the field of order $q=2^{32}-99$. The eight balanced base-16 digits per word give an injection into the eight-digit grid, so a nonnegative event is bounded by its independent uniform digit-grid probability times
$$
 (2^{32}/q)^{128}\le q/(q-128\cdot99).
$$
This follows from $(1+x)^{-128}\ge1-128x$ at $x=99/q$. Only a **single** digit plane enters each test below. The [packing formula](../../law/prefix.hpp#L32) gives 32 singleton magnitudes $|x|$ and 48 pairs $(|x+y|,|x-y|)$ on disjoint independent inputs on the grid, where x and y are uniform on the integers −8 through 7. The two outputs of a pair are priced together.

## One exceptional event per column, tilt and angle

For the [fixed mode calculation](support.md) put
$$
 d_j=\lfloor256(1+g j^2-r_j)\rfloor,\qquad S=\sum_i d_{a_i}.
$$
Take $b=1+c/256$ with $c=2,3,4$. For each c compute the mean
$$
 \mathbb E b^{-S}=
    (\mathbb E b^{-d_{|x|}})^{32}
    (\mathbb E b^{-d_{|x+y|}-d_{|x-y|}})^{48}.
$$
[The checker](modes.py) returns 0 or a positive integer L with $b^L\mathbb E b^{-S}\le2^{-42}$ verified by an upper bound. Choose the greatest of the three returned integers. The choice is determined by the mode alone, so only one Markov inequality is used. The probability that (3) of [the support comparison](support.md#keeping-one-row-in-the-calculation) fails with $l=L/256$ is at most $2^{-42}$ since failure implies $S<L$. At zero the condition always holds.

A mode consists of a tilt and an angle in $0,\ldots,256$. The factor magnitudes are unchanged under $\theta\mapsto-\theta$ and $\theta\mapsto\pi-\theta$. The 77 tilts used cover all the energy knots at which we use this calculation. The [selected mass of the union](columns.log) is therefore bounded by
$$
 1.000421\left(
  7\cdot2^{-19450}
  +512\cdot77\cdot257\cdot 2^{-42}\frac{q}{q-128\cdot99}
 \right)\le 2305\cdot10^{-9} .
$$
Here the [first-success comparison](../guards.md) is on the earlier reached law. The test runs over **all** possible modes before any later selection of the energy level. No conditional law of an image given the other cells in its column was used.

## Computation at each knot

Use $U=2^{74}$. All rounded quantities used as upper bounds are on the mesh $1/U$ unless specified otherwise. [modes.py](modes.py) brackets each required cosine by symmetry, starting at angles zero and $\pi/2$ and using the positive square root in the half-angle formula for intermediate angles. All indices are integers modulo 1,024. The nontrivial recursion doubles the index, so the power of two dividing it increases. Use the upper endpoint for
$$
 r_j^2\ \text{before rounding}=
 \frac{w^{2j}+w^{-2j}+2\cos(2j\theta)}4 .
$$
Take the upper square root as $r_j$ in both (2) and (3). Round g up from the maximum of zero and $(r_j-1)/j^2$ for $j>0$. Thus the discretized loss uses the **same** r and g as the deterministic estimate.

Use the upper numerator and lower positive denominator for
$$
 A_k^2=\frac{1+w^{-66}+2w^{-33}\cos(33\theta)}
             {1+w^{-2}-2w^{-1}\cos\theta}.
$$
For each $0\le k\le256$ add the two square-root bounds at $\theta_k$ and $\pi-\theta_k$. Multiply by two on interior indices only. At 256 the two equal terms account for both $\pi/2$ and $3\pi/2$. This counts all 1,024 angles.

Square roots are rounded outward by integer square roots. Negative powers of b in the grid check use successively rounded-up division and positive ones use binary powering with upward rounding on each multiplication. All summands in the support calculation are nonnegative. [columns.py](columns.py) uses the two endpoint weights of the chord with an upward-rounded argument at the lower endpoint. For the ratio Z round its bases and products upwards. The minimum of the two upper bounds remains valid for each mode.

Finally multiply the sum in (1) by $65536\cdot10^9$, since the column has 128 rotations and the final price will be divided by $512\cdot10^9$. The rational factor $w^{-496}/1024$ is applied exactly before taking a ceiling to whole price units. Use the smaller of the result and the old price $C_k$ at energy $50k$, retaining just $C_k$ below 34,000. The index k here is the energy index, independent of the angular index in (1).

On a structural zero replace this designated energy by **4,816 for the estimate only**. At upper knot $50k$ for the enlarged total, the actual column can then use the old bound $C_{\max(0,k-96)}$ since $4816\ge96\cdot50$. A zero observed by chance on a live fiber is handled by the live calculation and its exceptions.

In both cases the [maximum excess](columns.log) of the resulting price over $.832 C_k$ at the 2,451 knots through 122,500 is at most 7,704,822 units, attained after upward rounding at 50,100. We use 8,000,000 units. The proof checks the proposed tilt at each knot, without relying on its optimality. The [next comparison](retry.md) handles larger energies.
