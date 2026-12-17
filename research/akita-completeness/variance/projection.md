# Two hidden ring elements per active setup row

## Direct check on the saved inputs

First take the [free setup coordinates](argument.md#grouping-by-the-physical-image). In each active output row $a$, use the union $F_a$ of the complete 16-slot groups containing its certified pivots. These choices depend only on the earlier observation. Expose all other independent coordinates, with the paired sums preserved in the three periodic cases.

In a row with two distinct indices $i,k$ in $F_a$, write
$$
 U_j=R_j+X+(j+1)Y,\qquad R_i=R_k=0.
$$
The two pivot equations recover $X,Y$ since $k-i$ is a nonzero base-field scalar of magnitude below 1,024. The remaining equations then determine each $R_j$. The map is a bijection on the product of the free ring coordinates. Equivalently apply the bijection separately to each of 128 coefficients. The [change of variables](Projection.lean) checks this with first two scalar weights $s,t$ satisfying $s\ne t$. Given the residuals, $X,Y$ remain independent uniform ring elements. They are coordinates of the existing setup.

For block $b$ the two new multipliers are
$$
 C_b=\sum_{j\in F_a} S_2[b,j],\qquad D_b=\sum_{j\in F_a}(j+1) S_2[b,j].
$$
The [check](compress.py) verifies in each CRT field that neither projected row vector $(C_b,D_b)$ is zero and every distinct pair has nonzero determinant $C_bD_c-C_cD_b$. Multipliers after summing need not be short. Both factors are checked directly. Each image is uniform and every required pair is jointly uniform for **every fixed residual**. Other images only enter as fixed offsets, or through other independent output rows.

The [price calculation](argument.md#choosing-a-price-without-consulting-a-hidden-value) uses only the original visible data and the images from its own eight-column group. All affected groups therefore have exactly the same marginal and pair laws as under the original exposure. The same mean and variance bounds and the same final price hold after additionally fixing these residuals. The completion probabilities themselves need not coincide.

The [table](project.tsv) records two ring elements, or 256 scalar words, per active setup row. In the field example, six rows with 30 available images each need twelve ring elements. Thirty images produced from two ring elements cannot be jointly uniform. Only the indicated single and pair distributions are used. The [perturbation test](perturb.cpp) moves the entire setup along these directions and also tries independent changes of the original free coordinates.

## Existence when the explicit weights fail

The weights $1,j+1$ are an example-specific certificate. The following argument works for arbitrary multipliers under the same disjoint-row exposure. It preserves the rank tests that already hold. It does not convert proportional image rows into independent ones.

In each CRT component let $Q=q^{64}$ be the field size. For each setup output row choose two independent uniform direction vectors in its free coordinate space, only for the existence argument. For a nonzero image functional the two projected coefficients are independent uniform scalars. They both vanish with probability $Q^{-2}$. For a pair of linearly independent functionals the two direction images are independent uniform vectors of length two. If the first vector is nonzero, the second lies in its span with probability $1/Q$, since the span has $Q$ points. The zero first vector costs $Q^{-2}$. The [kernel count](Projection.lean) handles the line with a nonzero pivot, exchanging coordinates as needed.

There are at most 30 images and 435 pairs per setup row. A union bound over the two components and ten rows gives
$$
 20\left(30/Q^2+435(1/Q+1/Q^2)\right)<1 .
$$
[compressible](Projection.lean) checks this for every field size at least $4294967197$. Thus some directions preserve every nonzero individual projection and every already independent pair. Choose a successful pair of directions using only the multipliers. If they span less than dimension two, extend their span up to the lesser of two and the available dimension. Complete to a basis separately in both components and recombine by CRT. Expose its other coordinates. On rows with no free directions no conclusion about new randomness follows.

This construction is a mathematical reduction. It needs no additional prover computation, random oracle calls, messages or setup words. The missing part of the arbitrary-root argument is the distribution of the earlier observations, including which free directions exist and how much the conditional means vary.
