# L3 with no mask-size test

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use [the earlier comparison](earlier.md) with eleven donors. Keep the donor and T₂ projection conditions. Choose one of the rows below. Let z be the fixed part of the two weighted response cells in each column, including the donor means as defined there. Replace condition 3 by just the displayed bound on ‖z‖ in each column. No test on Hⱼ or K is required. In the first two rows require oⱼ≤6750 at j<240. In the last four rows require only the stated sum of opening prices on j<80.

| Group | Tilt | ‖z‖ at most | Opening condition | Maximum measured sum across both batches |
|---:|---:|---:|---|---:|
| 32 | 8.5 | 8,500 | Per-cell limit 6,750 | — |
| 64 | 5 | 10,500 | Per-cell limit 6,750 | — |
| 32 | 8.5 | 6,500 | Sum ≤56 | 24.04882 |
| 32 | 8.5 | 7,500 | Sum ≤44 | 26.70625 |
| 64 | 5 | 8,000 | Sum ≤79 | 31.14354 |
| 64 | 5 | 9,750 | Sum ≤43 | 38.18646 |

**The joint probability of reaching L3, meeting the conditions and exhausting the 4,096 proposed trials is below 2⁻¹⁴⁵.** In fact the same bound holds for the joint event with one-attempt rejection above .975 in place of exhaustion, dropping the retry charge below. The measured sums use [two paired batches](../paired/README.md) for one request. The price depends on the chosen row. These numbers are not estimates of how frequently the conditions hold for other requests.

## Pricing the mask maximum

At an odd root, condition on the support of a fresh L2 mask and average its independent signs. For a unit direction in the complex plane write xᵢ for the projections of the 128 powers of the root. The one-row directional moment at s is the support average of the product of cosh(sxᵢ). Extend the nonnegative sum to the whole shell and apply the elementary symmetric mean inequality. This gives

    E exp(s projection) ≤ ρ (avgᵢ cosh(sxᵢ))³¹ ≤ ρ exp(31s²/4),
    ρ = binom(128,31)/2⁹⁸.

For the second inequality the mean square is 1/2, fourth moment 3/8, by the second and fourth geometric sums. For k≥3 the 2k-th moment is ≤1≤(2k−1)!!/2ᵏ. Compare power series. For a standard two-dimensional Gaussian G independent of the row value Y, use E_G exp(√(2t) G·Y)=exp(t|Y|²). Integrating the directional inequality gives E exp(t|Y|²)≤ρ/(1−31t) for 0<t<1/31. Only the comparison uses the Gaussian.

The eleven prospective masks are independent. There are 64 conjugate pairs. Thus K>5000 costs at most

    64 (ρ/(1−31t))¹¹ exp(−5000t) < 2⁻¹⁶⁰,   t=.03.

[shift.py](shift.py) checks the strict comparison with a lower Taylor sum. The original first-passing density payment applies to this cost as to the autocorrelation test of [earlier.py](earlier.py).

## A tail curve for the high plane

On K≤5000 let N be the chosen bound on ‖z‖. Let B be the donor matrix of [earlier.md](earlier.md) and Y the weighted centered contribution. With σ²=85/4 write

    R = σ²·2·11·224·2·31,     L = σ²·4·5000.

Then σ² tr(BᵀB)≤R, σ²‖BᵀB‖≤L, σ⁴ tr((BᵀB)²)≤RL, and σ²‖Bᵀz‖²≤LN². [Shift.lean](../Shift.lean) proves the union of the centered quadratic and linear tail bounds in the original common randomness. In particular, except on probability ≤2 exp(−t),

    ‖z+Y‖² ≤ N² + R + 2√(RLt) + 2Lt + √(8LN²t).

Combine this with [high_plane](../Quadratic.lean) applied to the 256 coordinates with total weight 448. At t=.693148 j, j=2,…,163, let hⱼ be the resulting upper norm square plus 448·27925, divided by 42325, rounding each radical and then the final result up to integers. Here the subscript denotes a probability level. The high-plane cost H exceeds hⱼ with probability at most 2^(1−j). Pay 512·2⁻¹⁶² for any exceedance of the last bound. For all increasing nonnegative tests the remaining variable min(H,h₁₆₃) is dominated by the discrete variable Z with mass 2^(1−j) at hⱼ for j=2,…,163 plus the residual 2⁻¹⁶² at the last atom. This is a one-dimensional marginal bound.

## Adding the costs without separating their randomness

Let W be the sum of the two low-plane energies and W* its comparison variable from [propagate.py](propagate.py). The comparison applies to a linear function and to (x−u)₊² for each strike u. For a spline knot k and u+v=k, u,v≥0, we have

    ‖(W+min(H,h₁₆₃)−k)₊‖₂
       ≤ ‖(W−u)₊‖₂ + ‖(min(H,h₁₆₃)−v)₊‖₂
       ≤ ‖(W*−u)₊‖₂ + ‖(Z−v)₊‖₂.

This is the triangle inequality in L². It is valid even when the same raw digit affects both terms. Minimize the last sum separately at each knot over splits in steps of 50. The rounded support endpoints are multiples of 50. Outside one endpoint a minimizer can be moved back to the endpoint since the corresponding term is zero and the other can only decrease.

The quadratic spline at step Δ=100 from [the column calculation](earlier.md) has the exact expansion

    y₀ + d₀ x/Δ + Σᵢ (cᵢ−cᵢ₋₁)(x−iΔ)₊²/Δ²,      c₋₁=0,

where y₀ is the first piece's constant term including its half-slope adjustment. Every coefficient is nonnegative. Thus the separate minima give an upper expectation. The code rounds the linear means and positive-part L² norms up in units of 2⁻⁴⁴ using integer sums and roots. The entire expression is then rounded up in units of 2⁻⁷⁴. Independence across distinct paired columns is still used only on the T₁ grid at fixed masks and fixed non-donors.

## Two opening comparisons

For the first two rows of the table, replace each F by the upper expectation just proved, with opening limit and binary suffix added separately. The certified remaining Markov exponent is at least 147 or 150 respectively. With donor exception ≤2⁻¹⁵¹ the total is bounded by

    2⁻¹⁵¹ + 1.01²·1.001 (2⁻¹⁵⁵ + 2⁻¹⁶⁰ + 512·2⁻¹⁶² + 2⁻¹⁴⁶ + 2⁻¹⁴⁸ + 512·2⁻¹⁶⁰)
    + .975⁴⁰⁹⁶ < 2⁻¹⁴⁵.

For the remaining four rows apply [the common endpoint calculation](../terminal/early.md). Use the full low-plus-high cost at all occurrences of the paired low cost, including the protected positions in Cauchy's inequality. Leave both members of a protected pair unexposed. The new comparison is uniform in all fixed contributions of norm ≤N. Those contributions are fixed by the non-donors and the prospective masks before the split. The same opening proof therefore applies with

    L(n,r,b) = charge(shift.price(n,r,a,b,N)),
    L₅(v) = L(5,50⌈v/50⌉,b),    L₄(v) = L(4,224+50⌈v/50⌉,b).

Use the sum of L₅(oⱼ) for the test. The two constant prices are now L(5,0,b) and L(5,224,b). The combined new mask and last-tail charge 2⁻¹⁶⁰+512·2⁻¹⁶² is below the 512·2⁻¹⁶¹ allowance already in that calculation. [early.py](../terminal/early.py) checks all four replacements. Run `python3 -B shift.py` and `python3 -B ../terminal/early.py` here. Both rely on the earlier Fourier, rank and endpoint reductions. These computations do not establish the prices or ranks on the uncovered histories.
