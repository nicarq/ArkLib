# Nonzero openings in the first three folds

[Summary](argument.md) · [Rank calculation](rank.md) · [Executable definitions](points.hpp) · [Reference calculation](reconstruct.py)

## Point law

Use the same [56-entry root](../denseb/setup.md#experiment), fp32 direct profile, single group, one claim, Lagrange basis and ideal random-oracle conventions as before. Put $q=2^{32}-99$, $K=\mathbb F_{q^4}$ and $Q=q^4$. Let $R_d=\mathbb F_q[X]/(X^d+1)$. The [point generator](point.py) uses 100 elements of $K$ with separate coordinates drawn by rejection from 32-bit words. The following offsets count elements of $K$ starting at zero.

| Half-open interval | Source | Axes in increasing bit order |
|---|---|---|
| [0,30) | Root claim point | 5 low coefficient, 6 carrier, 9 position, 10 block |
| [30,56) | Direct ordinary point after L0 | 4 low coefficient, 7 carrier, 8 position, 7 block |
| [56,78) | Direct ordinary point after L1 | 2 head, 20 tail |
| [78,80) | L2 tensor row batch | 2 batch |
| [80,100) | L2 tensor endpoint | 5 packed lane, 10 position, 5 block |

The root point is an input. The experiment samples it independently to exercise the full space. The conditional rank and energy calculation also permits a fixed input point passing the same checks. A fresh endpoint means the specified sum-check labels are independent of the setup and earlier coins in the ideal experiment. The [paper, Figure 4](../refs/akita.pdf#page=46) forwards the ordinary endpoint on the direct route. The [axis split](../independent/sources/akita-types/src/subring_coefficient_packing.rs#L121) and [little-endian equality table](../independent/sources/akita-algebra/src/eq_poly.rs#L245) set the coordinate order. The single-claim schedule has no extra set of padded claims.

## Constructing E0, E1 and E2

Write $w(r,x)=\prod_i(x_i r_i+(1-x_i)(1-r_i))$ for the equality weight at Boolean index $x$. For the first two stages use [equations (56) to (59)](../refs/akita.pdf#page=41). With stride $s=32$ or $16$ and $d=2048/s$, the $j$-th carrier coefficient in block $b$ is
$$
 E_{b,j}=\sum_{h,a} w(r_{\rm pos},h) w(r_{\rm pack},a) S_{b,h,sj+a}.
$$
Store the four coordinate planes in order, with the carrier index fastest. The opening matrix reads 256-word subcolumns, then digit planes within each subcolumn, as in the [witness index](../independent/sources/akita-params/src/witness.rs#L1115). Preserve the high half of the ordinary product of the partials with the carrier challenges plane by plane. It vanishes at L0 because each live partial only occupies carrier index zero. At L1 it contributes 512 coordinates before decomposition. The [implementation](../independent/sources/akita-cpu-backend/src/arithmetic/coefficient_packing_fold.rs#L531) adds the wrapped terms positively to the quotient. The [check](reconstruct.py) also verifies that the reduced carrier sum agrees with the contraction of the folded source.

After the [tensor reduction](../refs/akita.pdf#page=40), compute $E_{2,b}=\sum_{h<1024}w(\rho_{\rm pos},h) S_{2,b,h}$ in $R_{128}$ by [equation (66)](../refs/akita.pdf#page=42). The field basis $(1,e_1,e_2,e_3)$ uses $e_i=X^{16i}+X^{-16i}$ as in [Section 3.1](../refs/akita.pdf#page=22). The C++ calculation uses $e_i e_j=e_{i+j}+e_{|i-j|}$ for positive $i,j$, with $e_0=2$, $e_4=0$ and $e_{4+a}=-e_{4-a}$. The Python calculation uses a polynomial variable $z=e_1$ with $z^4-4z^2+2=0$, $e_2=z^2-2$, $e_3=z^3-3z$. It multiplies the logical field coordinates before packing. These routes agree on all 30 outputs.

The [tensor check](field.py) expands
$$
 \prod_{i=0}^{19} ((1-r_i)\otimes(1-\rho_i)+ r_i\otimes\rho_i)
   = \sum_{u=0}^3 \beta_u\otimes v_u
$$
for the 20 tail coordinates of the incoming ordinary point. The tested factor is $\theta=\sum_u w(\eta,u)v_u$, with $\eta$ the row batch and $\rho$ the tensor endpoint. Both affect the factor. The one-group [Theorem 5.1](../refs/akita.pdf#page=41) charges $22/Q$ for $\theta=0$ over fresh coins at this level. We count this event before conditioning on a successful reduction.

## Four extra active S2 rows

The following estimate holds for the stated root under independent uniform root and first outgoing points. It needs no observed rank or numerical sample. Use the first early proposals on an ideal tape, stopping on failure. It bounds the joint mass of reaching a check and encountering the stated degeneracy. It does not bound the probability of failing a prior proposal.

1. For $b=327,1010$, the root coefficient at carrier index zero is a nonzero multilinear polynomial in the 5 packing and 9 position variables. At a Boolean selector isolating one of its occupied positions it equals the nonzero root value. Thus either partial vanishes with total probability at most $28/Q$ by polynomial zero counting. For a fixed root point with both partials nonzero, omit this term. For an arbitrary caller-chosen point they can vanish.
2. The root response supplies S1 rows 17 and 40. Each has exactly one occupied position $2r$ with the embedded nonzero challenge of its block. The opening digits of block 1010 occupy S1 row 65. Each nonempty row has at least one carrier coefficient of its L1 partial which is a nonzero polynomial of degree at most $8+4=12$ in the new point. This follows by selecting a nonzero input coefficient at a Boolean vertex. All three partials are nonzero except on mass at most $36/Q$. The partial digits start at small position $12288+32r$, hence these three rows activate S2 rows 12, 13 and 14.
3. Block 327 places its opening digits in S1 row 61 at big columns 193 and 194. At least one of these ring elements is nonzero. The corresponding A1 setup slot is unused in the formation of S1. It lies outside the active A0 reads, the first 32 slots used by F0 and H0, and every B0 and D0 read for this root. A nonzero short polynomial in $R_{2048}$ with coefficients of absolute value at most 4 is a unit. Indeed a vanishing projection to one of the two degree-1024 factors would give $a\pm i b=0$ coefficientwise with $i^2=-1$. This forces $a^2+b^2=0\bmod q$ and then $a=b=0$. So T1 row 61 is uniform in $R_{2048}$ given S1 and the other setup slots, before observing its image. The zero event costs $q^{-2048}$. Positions $15808+128\cdot61$ through $15808+128\cdot61+127$ lie in S2 row 23.

Packing preserves a nonzero digit vector. Thus, on reaching S2, the joint mass of a missing row among 12, 13, 14 and 23 is bounded above by
$$
 64/Q+q^{-2048}<2^{-121}.
$$
For the fixed-root-point variant with the two required partials nonzero, the bound is $36/Q+q^{-2048}$. These statements concern support. Four nonempty rows need not be independent.

## Two fresh-slot arguments for D0 and D1

For block 327, D0 reads only big slots 449 and 450, independently of T0 and B0. Whenever its partial is nonzero, at least one of its eleven 256-word digit polynomials is a unit by the same two-factor argument. Vary that 256-word setup input while holding the others fixed. The reduced D0 output is an affine bijection of it. This proves uniformity before observing D0 or its descendants. It does not assert uniformity of its ordinary high half.

Given S1 and the first outgoing point with a nonzero partial at row 17, D1 reads its sixteen 256-word digit polynomials against big slots 34 and 35. Neither enters S1. One unit input suffices here too, with coefficient bound 8. T1 row 61 uses neither slot. In particular one can first reveal the setup outside 193, 194, 34 and 35, then sample 193 and 194 for T1 row 61, then 34 and 35 for D1. This gives a product law for that image and the reduced D1 value prior to any other T1 observations. A1 and D1 reuse the setup. The later rank argument preserves the full D1 product explicitly.

One can also charge a zero reduced D0 or D1, a zero E2 partial on row 23 and a failed L2 tensor check. For a nonzero S2 row, its evaluation at the fresh ten-variable position point is a nonzero vector polynomial, by restriction to Boolean vertices. A nonzero component costs at most $10/Q$ to vanish. Thus the earlier row degeneracies together with these extra failures cost at most $96/Q+2q^{-256}+q^{-2048}$ in the random-point version. This is a union bound over the original coins, without conditioning on a nonzero tensor factor.
