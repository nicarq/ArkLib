# Controlling one output while retaining the original setup law

Use the [root conditions and notation](README.md#conditions-for-the-image-bound). Fix the independent coins through the L0 proposal, keeping a passing L0 response. The digits of that response are the six radix-eight slots of [the corrected layout](../../reference/model.py). For each prospective L1 test retain its own needed coins and pass conditions. In this calculation $U$ is uniform on the 2,560 big setup entries. All changes of U describe fibers of this same law.

Write $F=\mathbb F_q$, $q=2^{32}-99$, $R=F[X]/(X^{2048}+1)$ and $T_0=MU$. The [ordinary products](../../fifteen/argument.md#exposing-just-the-data-needed-by-this-block) have the following roles.

* A0 is the difference of the ordinary mask times image products and the ordinary response times tape products. Its reduction is zero. Its 2,047 high coefficients are a linear function of U at fixed coins.
* D0 has 511 coefficients and fixed multipliers from the root opening.
* B0 consists of eight products with 511 coefficients each. At fixed $T_0$ their multipliers are known. At address $11s+u$, $0\le s<128$, $0\le u<11$, band b uses the eight width-256 slices at offsets $8u$ through $8u+7$ of the 88 slices encoding $T_0[128b+s]$. See [the placement](../../moving/history.hpp#L117). There are no terms on the last 1,152 addresses.

## Dimensions available for B0

Protect a set $H\subset[0,1408)$ of big addresses and optionally A0 or D0 or both, of total scalar dimension at most d. Choose one row basis of M over each big CRT field. Call a residue s unusable if any of its eight rows $128b+s$ misses either basis. There are at most $\Delta$ such residues. All remaining images have the independent uniform law on R, since projection in each field has full row rank there.

Allow changes on the first 1,408 addresses outside H and outside the eleven addresses of each unusable residue. Allow arbitrary changes on the tail to preserve $T_0$. In one sign the latter condition on the allowed early coordinates is that their M-image lie in the image of the tail. Its codimension over that field is at most the rank loss on the tail. Use a fixed linear lift to cancel the image on the tail. The sum s of the dimensions of the two projected kernels therefore satisfies
$$
 s\ge 2(1408-|H|)-22\Delta-e=2(1408-|H|)-\Lambda.
$$
The two signs may have different free coordinates. After lifting and imposing the optional measurements, the space loses at most d **scalar** dimensions. This smaller space of variations is fixed before drawing U.

Take a nonzero dual of the eight products, given by eight length-511 sequences $\lambda_b$ over F. Let r be the largest rank of a Hankel matrix $(\lambda_b[i+j])_{0\le i,j<256}$. For a band attaining r, consider its digit variables as formal scalar indeterminates. At every allowed address the dual pullback on U contains eight independent copies of the Hankel image, since the eight digit slices are disjoint. In dual CRT coordinates these are four copies on each sign. Indeed one takes an invertible pair of scalar combinations of each slice with the slice four places later, since $X^{1024}$ maps to opposite square roots of minus one. The same combination acts on every coefficient of a slice.

On each sign choose coordinates on which projection of its kernel is bijective. The dual subspace supported there restricts injectively to the kernel. All other digit variables can formally be set to zero. The tail correction has no B0 pullback. Thus the rank of the map of the formal variables into the dual of the variations is at least $4rs$ before the optional measurements and $4rs-d$ afterwards. The two projections need not be independent as functions of **random short digits**. We use only this rank in the formal variables.

## Counting actual digit solutions

The joint distribution of all words in the common basis rows is dominated by twice the uniform full centered 32-bit grid, since $2\cdot1024\cdot2048\cdot99<q$. Indeed the density is bounded by $(1-99/2^{32})^{-1024\cdot2048}<2$. We can include the unused digits of every word on this grid. For each independent word, expose the ten lower balanced base-eight digits first, independent uniform on $[-4,3]$, then the last digit. Given the lower ten it is uniform on four consecutive integers. The interval may depend on those digits.

For a fixed affine system in the digits, scan its columns in reverse exposure order, selecting a column whenever it increases the span. Each omitted column is a linear combination of **later** selected ones. In the selected basis the equation for a pivot fixes that digit using only earlier digits. Hence the probability of all constraints is at most $4^{-c}$ at rank c. More precisely it is at most $2^{-3c+t}$ if at most t top digits can be selected. This reasoning allows inconsistent systems, dependent top digits and columns of zeros.

Here is a count for the dual sequences. For one sequence form the functional L on polynomials of degree at most 510 with those entries on monomials. Let $h_k$ be the rank of $(P,Q)\mapsto L(PQ)$ on the spaces of degrees at most k and $510-k$. The ranks are symmetric around 255. If the left kernel W is nonzero at k below 510, then at $k+1$ it contains $W+XW$ of dimension at least $\dim W+1$ by the highest degree. Thus $h_{k+1}\le h_k$ from the first nonzero kernel onward. A strict decrease before the center would force a later increase by symmetry. Consequently $h_k\le h_{255}$ for $k\le255$.

If $h_{255}\le r\le255$, there is a nonzero polynomial P of degree at most r annihilating L against every shift through degree $510-r$. Up to scaling there are at most $q^r q/(q-1)$ choices of P. The $511-r$ shifts are independent, leaving $q^r$ choices of L. At rank 256 the trivial $q^{511}$ suffices. For eight sequences the count at maximum rank r is at most $2q^{16r}$ since $(q/(q-1))^8<2$.

Failure of surjectivity of B0 on the chosen variations therefore has probability bounded by
$$
 4\sum_{r=1}^{256} q^{16r}4^{d-4rs}.
 \tag{1}
$$
The factor four covers both the count and digit density. Failure depends on $T_0$ and the fixed maps. On success the ordinary B0 values are independent uniform scalars given $T_0$, the protected addresses and the specified measurements, by translation on a uniform affine fiber.

| Use | Maximum $\lvert H\rvert$ | Maximum $\Lambda$ | d | Minimum s | Failure below |
|---|---:|---:|---:|---:|---:|
| Block 6 | 64 | 2090 | 2047 | 598 | $2^{-175}$ |
| Blocks 7–9 | 96 | 2090 | 511 | 534 | $2^{-2700}$ |
| Blocks 15 and 29, preserving no extra measurements | 320 | 2090 | 0 | 86 | $2^{-173}$ |
| Block 15, preserving A0 and D0 | 96 | 1900 | 2558 | 724 | $2^{-161}$ |

## Early zero columns

For block 15 with the larger $\Lambda$ limit, when $\Delta\le2$ and the first 213 columns are zero, protect at most 96 addresses and vary only the first 213 outside these and unusable residues. This automatically preserves both $T_0$ and A0, since the root response on those columns also vanishes. D0 costs 511. Thus $s\ge 2(213-96-22)=190$.

In the chosen band at most $20\cdot8$ width-256 slices in these first 213 addresses are top layers. Each contributes rank at most r to the formal image before restriction. Freeze the other bands on the comparison grid. The selected top columns have rank at most $160r$ together. Use the more precise digit count to replace (1) by
$$
 4\sum_{r=1}^{256} q^{16r}2^{1533-2120r}<2^{-72}.
$$
This includes the density factor once. The bounds use [integer and rational checks](repair.py).

## Two uses of the same calculation

1. To free $H=H_a$, first use the deletion hypothesis to extend any prescribed changes there while preserving $T_0$. Then correct the B0 change by the surjection fixing H with $d=0$. Given $T_0$ on success and B0, H is uniform. The lift may depend on $T_0$. Other observations are charged separately.
2. To compare a test involving $T_0$, H, some fixed linear observations, B0 and independent coins, first restrict to success with the corresponding d. Replace B0 by an independent uniform vector on the success event. The joint integrals on that event agree exactly. For nonnegative tests drop the success event in the comparison law. This restores the original marginal of U with the independent vector. In particular the next list of possible patterns can use fixed maps that do not depend on $T_0$. This calculation never asserts uniformity given an earlier stop or a selected mask tuple.

[The output comparisons](outputs.md) specify which use applies at each block.
