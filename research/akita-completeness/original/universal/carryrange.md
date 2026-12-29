# Varying the number of active raw rows

Use [rankcarry](rankcarry.md) with the same common indicator and projection condition and the relevant d from halfbands or quarterbands. Run [carryrange.py](carryrange.py) beside [rankcarry.py](rankcarry.py). The columns are m, whole and partial cents of a bit per rank, bits at d=1968 using at most eight groups per row, the same using the original total of 336 groups, bits at d=1536 using eight groups per row, then the complete whole-word price vector in cents for ranks 0 through 10.

Choose any even m from 6 to 44. The two squares are unchanged. Use m independent rows in the Fourier product with Hölder exponent m. Take any sublist of the selected native words jointly uniform and independent of all remaining relevant readings. Unselected words stay fixed across the four corners, including structural zeros. Selected words can have arbitrary fixed translations before taking balanced digits since the translated words remain independent and uniform. The geometric intersection is still measured on all of T.

## Prices

For whole words substitute m for 44 in rankcarry, using the Fourier norm of order m and the convolution to power m/2. The centered upper quotient histogram is independent of m. The checker computes all pivot subsets recursively at each histogram using the same upward integer rounding. Write pₖ for the resulting price in hundredths of a bit at rank k.

For each partial length and orientation select a candidate g among the finitely many interval weights in rankshared, compute its exact average positive shortfall and use the same binomial formula with exponent m. Take the worst case among lengths at each rank. Write s for the minimum certified price per partial rank in hundredths of a bit. All prices are checked by integer powers.

Each selected interval of four columns uses 32 chunks in the raw strip. In every alignment this gives exactly two whole groups and one or two partial groups. A row with gᵢ groups has 256 whole words and 64(gᵢ−4) partial words. The latter have at most 64(24−gᵢ) ranks after recomposition. The total pivot count with every word available is at least 4096−d−64gᵢ, so at least a=4096−d−24·64 pivots are whole. For any b≥s put

    L(b)=max_{0≤k≤10} (bk−pₖ).

The price in cents is at least

    ba−256L(b)+64s(24−gᵢ).

Every extra whole pivot above a displaces at most one partial pivot charged at s. Optimize b and average over rows. Use Σgᵢ≤8m or the sharper min(8m,336−6(44−m)) for a subset of the original 44. Six complete rows give at least 3074 bits at d=1536. At d=1968 the 36-row price is at least 4745 bits, and 38 give at least 4808.

For each missing word of length ℓ subtract at most b(ℓ−1) cents before averaging. Restricting its recomposition kernel to zero costs at most ℓ−1 ranks, each costing at most b in the affine inequality. Thus omissions may occur anywhere, even inside a row. One can instead charge b times the actual rank lost on the recomposition kernels.

## Exact repeated readings

Rows with identical source words at identical raw offsets can merge when all their uses in B are included. At t≡t′ modulo 11 the digit positions match. Equality of the native readings still needs to be checked. A must use only the held complement J. On the common raw vector the multiplier is the sum of the masks. A known translation after digit extraction disappears in the alternating difference. Different translations of one native field word before digit extraction do not in general merge.

The sum mask is invertible unless all integer coefficients vanish. Vanishing modulo one sign factor forces q to divide the sum of squares of each pair of coefficients 64 apart. Those coefficients have absolute value at most 44, so all vanish. An odd number of masks cannot cancel since each has odd support. Omit canceled rows. This is a fixed-mask argument and a probability statement over masks would have to account for insufficiently many usable rows.

More generally assign independent word variables to disjoint batches. In each use the actual linear map from the direct sum of word recomposition kernels to the projected raw array, including every occurrence in B of each variable with its own mask and offset. At rank rᵢ with Nᵢ whole words and at most Pᵢ partial ranks the same calculation gives at least

    s rᵢ+(b−s) max(0,rᵢ−Pᵢ)−Nᵢ L(b)

cents. This includes repetitions at different offsets if the retained digits form a prefix, suffix or full word and A uses only their complement. A repeated use does not count as an independent draw. This form requires the actual rank and does not presume that varying mask sums across sites are invertible.
