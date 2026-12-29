# Testing the fixed contribution before any L2 mask is drawn

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

For the [eleven-donor comparison](shift.md) with fixed-part limit 7,500, the following test on S₂ replaces all 512 fixed-part tests. The price of the replacement is less than 2⁻¹⁵¹ in joint probability, including first-passing selection. Everything in the test is computed on the original S₂. The modified array below only defines a mathematical matrix.

Replace the logical digits of the eleven donor blocks by −1/2 and then pack. For each j=0,…,511 form the real matrix A sending the 30 full 128-coordinate masks to their pair of response cells at j,j+512 in this array, each output i scaled by √wᵢ with the [packing weights](earlier.md). A has 256 rows and 3,840 columns. Let G=AAᵀ. Require for each j

    tr G ≤ 34,500,000,    tr(G²) ≤ 5,700,000,000,000,    ‖G‖ ≤ 685,000.

These are sufficient conditions. Whether they occur often enough for arbitrary fixed inputs is open.

## The truncated support

Let S be a uniform subset from the first 2⁹⁸ weight-31 supports in colex order on 0,…,127. For every T of size t,

    Pr[T⊆S] ≤ .246ᵗ.

The prefix is closed under exchanging an included position for an earlier absent position. For such an exchange in T, map supports containing T injectively into the supports containing the new T. Leave a support alone when it already contains both sites and otherwise perform the exchange. The two images are distinguished by presence of the later site. Thus the maximum occurs at T=[0,t).

Partition the prefix greedily. With k free sites still to place and N ranks remaining, take the largest n with binom(n,k)≤N. The complete piece consists of every k-subset of [0,n) and the already fixed larger sites. Subtract its size, fix n and continue with k−1 until N=0. This is exactly the recursion in [Stock.unrank](../StockSampler.lean). Within a complete piece position n is absent. Thus if t>n the desired set cannot occur, and otherwise the count is binom(n−t,k−t) when k≥t and zero when k<t. [shape.py](shape.py) checks the bound for all 32 sizes, starting with the full count at t=0. Larger t have zero probability.

Given S, average the independent signs of a prospective mask c. For all u,

    E exp(⟨u,c⟩) = E ∏_{i∈S} cosh(uᵢ)
                 ≤ ∏ᵢ (1+.246(cosh(uᵢ)−1))
                 ≤ exp(.2625 ‖u‖²/2).

The first inequality expands the nonnegative products in cosh−1 and uses the inclusion bound. [Prefix.lean](../Prefix.lean) proves both inequalities starting with the inclusion counts. For the scalar comparison it takes the first five terms of each series together, proving the required cubic polynomial is positive on nonnegative arguments after removing u². Each later coefficient satisfies the inequality separately. The 30 masks are independent before selection, so the identical estimate applies to their concatenation. There is no factor for changing to a different support law.

## The quadratic moment

Let ξ denote this concatenation, V=.2625, Y=710000 and L=685000. For an auxiliary independent standard Gaussian vector g in dimension 256, integrate exp(⟨g,Aξ⟩/√(VY)). First integrating g gives E exp(‖Aξ‖²/(2VY)). First integrating the masks gives at most E exp(⟨g,Gg⟩/(2Y)) = det(I−G/Y)^(−1/2). The last identity follows by orthogonal diagonalization and one-dimensional integration, since L<Y. This comparison uses the directional estimate, without any independence assumption inside the support. It is the same Gaussian calculation used in [the subgaussian quadratic-form result](../external.md#conditional-response).

For each eigenvalue λ of G, the logarithm series above degree one gives

    −log(1−λ/Y) ≤ λ/Y + (−log(1−L/Y)−L/Y) λ²/L².

Use −log(1−L/Y)<3.35. By Markov the negative log of the upper bound for ‖Aξ‖≥7500 is at least

    (7500²/(VY) − 34500000/Y − (3.35−L/Y)·5700000000000/L²)/2
    > 161 log 2.

The scalar checks use lower Taylor sums for the exponentials and rational arithmetic. The joint cost over 512 columns and the selected proposal is below 1.01·512·2⁻¹⁶¹<2⁻¹⁵¹. This is valid on each tested S₂ leaf. After paying the exception use exactly the fixed-part estimate of [shift.md](shift.md), dropping the new matrix indicator when no longer needed. The test itself only uses non-donor entries. It is never used as an assumption of independence on a selected path.

## Certifying the three matrix quantities

The trace is 224 times the squared energy of all the input cells in the pair. Let A₀ be A before the coordinate factors √w. On the unitary negacyclic Fourier basis A₀A₀ᵀ is a direct sum of 128 Hermitian matrices Dₖ of order two. At each odd root, take the two evaluations from each block as a column and sum their outer products. This is Dₖ. The nonzero eigenvalues of G equal those of the compression of the weight matrix between two square roots of this direct sum. Multiplication by w=2−1{4 divides i} in the Fourier basis couples groups k,k+32,k+64,k+96. Its matrix on each group is W=(2I−J/4)⊗I₂, where J is the 4 by 4 all-ones matrix. Thus

    tr(G²) = 3 Σₖ tr(Dₖ²) + (1/16) Σ_groups tr((Σ_{k in group} Dₖ)²)
           ≤ (13/4) Σₖ tr(Dₖ²).

For the operator norm bound each Dₖ above by its largest eigenvalue upper estimate dₖ times the identity. In each group it suffices that diag(dₖ)≤2r(2I−J/4)⁻¹=rI+rJ/4. The resulting operator cap is 2r. Write h≥s for the two largest dₖ. If h≤r the test passes. Otherwise require s<r and

    (h−r)(4(r−s)+3r) ≤ r(r−s).

For fixed first coordinate the smallest possible contribution of the other three and the rank-one term is at least the square of the first coordinate times 1/(4/r+3/(r−s)), by weighted Cauchy. This proves the test. The checker takes a passing integer r, with no need for an exactly optimal r.

[shape.cpp](shape.cpp) doubles every input to make the means integral, and rounds the cosine table to 17 fractional bits. The original error of at most one unit at 48 bits plus rounding is below one unit at 17 bits. Each Fourier component thus has integer error at most the sum of the absolute doubled inputs at the common scale 2¹⁸. Bound each diagonal from above and both parts of the off-diagonal in absolute value by expanding the two error intervals. The program rounds these bounds up before computing squared norms and the two-dimensional eigenvalue formula. Conjugate frequencies have identical bounds. A signed dot product contains at most 128 terms of magnitude 32·2¹⁷. Products of two such sums fit in 64 bits, and accumulations over rows use 128 bits.

## Replay

The ordinary Python replay checks [the stored summaries](shape.csv) and their correspondence to the previously recorded witnesses. Recompute from both [paired runs](../paired/README.md) with

    clang++ -std=c++20 -Wall -Wextra -Werror -O3 shape.cpp -o /tmp/akita-shape
    python3 -B shape.py --binary /tmp/akita-shape --first DIR1 --second DIR2

All 96 recorded inputs pass. The maxima are 34,366,752, 5,690,845,861,571 and 683,808 respectively. The narrow margins motivate testing the actual weighted matrix. They do not establish a probability over the earlier history.
