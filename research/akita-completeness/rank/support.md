# A test that needs no fresh witness digits

This result holds for **every fixed L3 input** of the [pinned profile](../witness/input/fp32_dense.aks) satisfying the stated support bounds, whatever the earlier setup disclosures. It uses fresh protocol challenge draws only. Rows may be identical, dense within each occupied polynomial, or chosen as arbitrary functions of setup. No matrix rank, Gram, digit independence or root typicality assumption is needed.

Let $r$ be the number of nonzero S3 rows and $b$ the number of distinct positions occupied across those rows. All indices are physical before the current fold. Let $d_j$ be the number of nonzero polynomials at position $j$. The challenge and encoding assumptions are as in [the admission calculation](../joint/admission.md).

| At most this many rows $r$ | Positions sufficient for L3 | Positions sufficient for the L4 budget | Positions sufficient for both |
|---:|---:|---:|---:|
| 1 | 512 | 183 | 183 |
| 2 | 512 | 156 | 156 |
| 3 | 512 | 129 | 129 |
| 4 | 164 | 102 | 102 |
| 5 | 22 | 75 | 22 |
| 6 | 6 | 48 | 6 |
| 7 | 2 | 21 | 2 |

On the last column the conditional probability given the L3 input of L3 exhaustion or reaching and exhausting L4 is below $2^{-173}$. The same applies using the mixed test below. The table is a sufficient set of shapes, not a frequency estimate. Four rows at the same 102 positions permit 408 occupied polynomials. This includes a range of inputs beyond the earlier 26-entry test, which also allowed arbitrary scattered positions across all twelve rows. Neither test contains the other.

## A tighter scalar comparison

For a single response coefficient and a threshold $T$, use the convex function $(z-h)_+$ divided by $T-h$ with $0\le h<T$. Centered negacyclic wrapping simply changes signs. No reduction modulo the field occurs before the response test. For each row the physical position comes from [packing](../independent/sources/akita-types/src/field_reduction.rs#L362) logical digits in $[-8,7]$, including smaller binary entries and padding. Enlarge to the real cube $[-8,8]^{128}$. More generally it suffices that the physical entries have a real packing preimage in this cube.

1. For fixed supports the expectation of the hinge is convex in the logical digits since the signed response is linear. Maximize on vertices, or express each point as a mixture of vertices. Every vertex has **the same physical magnitude inventory**. There are 32 singletons of magnitude eight. The 48 Hadamard pairs each have one value of magnitude 16 and one zero. This gives 48 sixteens, 32 eights and 48 zeros. The comparison does not require the enlarged vertices to be legal digits.
2. Condition on a [colex cylinder](../selection/law.py) selecting $k$ uniform optional indices out of $n$ and $f=31-k$ prescribed indices. All signs remain independent. For fixed other terms the sign average of a convex function is nondecreasing in the magnitude of one term. Indeed for $0\le x\le y$ the points $\pm x$ are complementary convex combinations of $\pm y$. This is the [signed replacement lemma](Rank.lean). Assign the largest magnitudes to the prescribed positions. To justify a swap with an optional position, when both are chosen the sum law is unchanged, and when only the prescribed position is chosen its magnitude increases. Swaps with unused positions follow immediately. The optional positions receive the largest remaining $n$ entries. This upper bound allows different assignments in each cylinder and for each scalar.
3. The prescribed entries are all sixteens. Write $a,b',c$ for the remaining optional counts of sixteens, eights and zeros. For $i+j+l=k$ count $\binom ai\binom{b'}j\binom cl2^l$ times the convolution of $f+i$ signed sixteens and $j$ signed eights. Summing over cylinders counts exactly $2^{129}$ signed choices of the comparison row. The actual distribution is bounded in convex order. The dominating law is independent of the fixed other terms, so replace the rows one at a time and convolve the comparison law $d_j$ times.
4. For this sum $Z_d$ define
$$
 u_d=128\sum_{T\in\{496,529\}}\min_{h\in 8\mathbb Z,\ 0\le h<T}
 \frac{\mathbb E(Z_d-h)_+}{T-h},\qquad u_0=0.
$$
Use symmetry for the negative tail. The trial failure probability is at most $\min(1,\sum_j u_{d_j})$ by union bound. The comparisons need hold only at one scalar at a time. The actual rotations need not be independent. The $u_d$ are nondecreasing since adding a centered random row increases every convex expectation.

The [integer calculation](support_only.py) rounds $u_d$ upward in billionths in [the table](support_only.json). For example $u_3\le0.000209698$ and $u_4\le0.005853121$. At most three active entries per position, even spread across all twelve rows, give single-attempt failure below 0.108 across all 512 positions. This concerns L3 alone. At 102 positions with four active entries the bound is below 0.598, so L3 exhaustion is below $2^{-3000}$. For the general table and mixed test require $\sum_j u_{d_j}\le0.960637$, giving exhaustion below $2^{-237}$ and the same selection factor 26 as before.

## The deterministic L4 part

Each occupied position can contribute at most $2\cdot224\cdot16^2=114688$ in the two response planes after a successful L3 nonce. Zero positions contribute nothing. By [equation (66)](../refs/akita.pdf#page=42) a zero source row gives a zero partial. Its eight inner images also vanish. An active row costs at most $9\cdot344960$ by the [seven-plane layout](small.md). Thus it suffices to check
$$
 114688 b+9\cdot344960r+49152\le24200000 .
$$
At $(r,b)=(4,102)$ this gives 24,165,888. [Lean checks the last implication](Rank.lean). The [prior L4 admission calculation](../extension/notes.md) for every such input completes the estimate via $2^{-237}+(971/1000)^{4096}<2^{-173}$. No transfer of the setup distribution is involved.

## Checks on real layouts and limits

Both [reconstructed ideal histories](../selection/reached.json) pass the three-per-position L3 test. The [regression tests](test_rank.py) found 12 occupied entries in 12 positions with maximum depth one for the first, and 350 entries in 267 positions with maximum depth three for the second. Both occupy all 12 rows. The deterministic L4 test in this note is inconclusive for both. Their earlier, stronger no-rejection results and [separate image arguments](../extension/notes.md) still apply. There is no claim here that a four-row history occurs frequently or that every root has a sparse continuation.
