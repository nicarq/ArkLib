# Four binary reductions with arbitrary earlier compression maps

**Which hypothesis does this eliminate?** In the [triangular](triangular.md) and [forty-product](fourlate.md) routes to the fifth field of [TierEstimates](../TierBudget.lean), delete the eight-cell test on H₀,H₁ and the condition that C₁ have deficiency at most one on [64,256). Keep the condition of deficiency at most four on [168,256). Also delete the eight-cell test in [few](few.md). These are sufficient hypotheses for the V₃ step. The earlier directional tests and the remaining [unrestricted obligations](../unrestricted.md) still need proofs.

[Paired H](pairedh.md) already removes the eight-cell test on the weak lift using a marginal D₁ comparison. Here D₁, both H maps and the extra scalar constraints can have arbitrary laws. This works without the weak lift. We control four nested spaces of dual relations.

## Local statement

Take the degree-128 ring R in [StockSource](../StockSource.lean) with p=2³²−99 and signs X⁶⁴=±ι as in [grouped](grouped.md). On 32 setup cells impose two **formal** maps H₀,H₁, each a sum of ordinary polynomial products of the length-128 inputs with arbitrary fixed length-128 multipliers. Include at most ten additional scalar linear equations. Denote this combined map by U. Fix all of it before the following grid.

For each of four new reduced outputs and every cell choose a multiplier with 128 independent binary coefficients, all choices independent. Either alphabet {0,1} or {0,−1} works. Except on mass below 2⁻²¹⁹ the four reduced products on ker U are jointly onto R⁴. The result for two outputs follows by adding dummy rows and projecting.

## Greedy order

Start with two cells. If the polynomial columns of the H pair have rank two over the rational function field take a pair with nonzero determinant. Their formal map alone has scalar rank 256 by injectivity. In rank one take a nonzero column and any other. The first gives 128 dimensions and the whole formal pair has dimension at most 255 since projection to a nonzero component is injective on its image. In rank zero take any two. Thus the remaining rank increment of U is at most 264 in all cases.

Add the remaining 30 cells greedily by largest current rank increment tᵢ. The increments are nonnegative and nonincreasing by the dimension formula for sums of subspaces. On each cell the directions correctible on earlier cells alone to preserve U have codimension tᵢ. Choose a linear section on this subspace. These choices depend only on U. Test just these directions with their corrections.

## Nested dimensions

Do the calculation for each of three supports, both signs, the first sign alone and the second sign alone. Let w=128 or 64 be the associated scalar dimension of one output. Use the whole dual on the allowed signs in the dimension estimates. Count only final candidates with **exactly** this support across their four entries.

Let dⱼ for j=1,…,4 be the dimension of the surviving dual relations supported on output rows 1,…,j. Initially dⱼ=wj and d₀=0. Expose the bits on the first two cells. Upon adding a cell of cost t, update the dimensions in increasing order. Except at conditional cost at most 4·2⁻¹²⁸,

    d′ⱼ ≤ (dⱼ + d′ⱼ₋₁ + t)/2,     j=1,…,4.

Indeed fix all other new binary cells and vary only the multiplier of output j. Two distinct choices differ by a unit on both signs by shortness. In the intersection of their surviving spaces the j-th component must annihilate that difference times every correctible direction on this cell. The previous corrections cancel. The projection to component j thus has dimension at most t. Its kernel on the intersection has dimension d′ⱼ₋₁, identical for the two choices. The two surviving spaces lie in the same dⱼ-dimensional space, so at most one choice can exceed the stated bound. Take the union over j. Call failure of any of the four inequalities at a cell a miss.

For a fixed remaining candidate, test each later position conditionally on the earlier ones. With both signs active across its entries, the linear map from all four new multiplier arrays to the unrestricted dual cell has rank 128 by the product of fields. The test permits an affine space of dimension t there. Binary pivots give price at most 2^(−128+t). With a single sign choose a row active on it, freezing the other three. Its projected multiplier must lie in an affine subspace of dimension at most t. Each scalar pivot has at most four values a±ιb, which identify both bits. The entire sign projection determines the binary cell. Thus use 2^(−128+2t) in this case. In both counts the earlier corrections use only earlier bits.

## Stopping before the final tests

On the deterministic increment list run the recurrence with equality over the rationals. Write D₄(i) for its fourth component after i updates. We can choose i≤25 before seeing the bits with

    128(30−i) − (128/w) Σₖ>ᵢ tₖ − 32D₄(i) > 228.

Use the weighted mean of the left sides with weights 8, fourteen ones, 3 at consecutive indices starting at 10 for w=128 and 9 for w=64. It is affine in the increment list and nonincreasing in each entry. Every allowed list is a convex combination of zero and lists equal to 264/k on the first k cells and zero afterwards. Use the weights k(tₖ−tₖ₊₁)/264 with t₃₁=0, assigning the remainder to zero. [fourbinary.py](fourbinary.py) checks the 30 nonzero vertices by exact rational arithmetic. The two minima exceed 228 and 229 respectively. This use of a weighted mean chooses just one stopping index for each support and U.

If there is no miss in these i steps count at most p^D₄(i) candidates and apply the remaining tests, giving mass below 2⁻²²⁸. If one step misses, take the next cell too. The i successful costs are coordinatewise at most the first i costs by monotonicity, and a missed restriction cannot increase any space. Hence the same dimension bound holds after i+1. The final tests lose at most 128 bits. For each possible first miss the cost 4·2⁻¹²⁸ is paid before these tests, which are conditional on the exposed values including the missed one. Two misses in all 30 trials cost at most binom(30,2)·16·2⁻²⁵⁶. Summing over all three supports proves the stated grid bound.

## Application to the original observations

Use the directions of [beyond](beyond.md#four-first-reductions) on [32,64) and fix [0,32). This preserves the second binary layers once the first reductions are held. The maps H₀,H₁ on these directions are the two formal compression sums of [Stock.compression](../StockFold.lean). For the triangular test a change on [32,64) costs at most **four** scalar conditions to correct C₁ on [168,256). Take its image in the quotient by the image on that correction window. The same is true for intermediate corrections with D₃, since their original argument already allowed four conditions there. Restore the first D₂, higher equations and exterior equations by the same sections as in triangular. In fourlate retain its row-11 correction on [168,256) with the first D₂ as well. In few the earlier one-condition calculation suffices.

First apply the two-output bound to the preliminary V₂ test, using the B₂,D₂ upper comparison. This licenses the V₂ comparison before proving the later projections. For the final test use the joint four-output bound on the indicated directions before imposing either pair of reductions. The last two outputs being onto on the kernel of the first pair then gives V₃. To price failure integrate B₃,D₃ first after their previously established rank tests, then discard intervening indicators and integrate B₂,D₂. In these upper comparisons only H₀,H₁ and the possible C₁ equations enter the local bad event. All are fixed before the four binary lists and the rank implications use only the existence of the other corrections. There is no use of a later uniform V₃ law in proving V₃. As in [earlier](../terminal/earlier.md), field-to-bit comparison for four independent 256-word lists costs (2³²/p)¹⁰²⁴<2. Even four such uses cost less than 2⁻²¹⁶, fitting the existing exception allowance.

In particular this removes the extra H test on every history where the other indicated tests apply, without an assumption on the likelihood of those histories. It supplies no estimate of the mass on other paths.
