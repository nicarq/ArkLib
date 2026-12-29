# L3 from the first matrix images

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

This is a written bound on a joint event in [Stock.Coins](../Challenge.lean). It keeps the setup shared, uses the selected original nonces, and needs no additional proof bits. It integrates the first two planes of Z₂ over earlier randomness. The one-column estimates need neither independent coordinates of Z₂ nor a distributional assumption on its carries.

## Statement

Fix the polynomial and query before the setup. Choose a row in the following table before revealing the variables used in its comparison. Use [the T₁ donor hypotheses](../rank/donor.md) for m specified blocks of S₂ among 16 through 28, chosen at the time stated there. Call the corresponding comparisons valid on the paths satisfying those early tests. Use consecutive groups of g columns starting at zero. Tests below are proof conditions only and do not enter the prover.

| m | g | Tilt a | Opening plus high plane allowance A |
|---:|---:|---:|---:|
| 10 | 64 | 5 | 10,500 |
| 11 | 64 | 5 | 11,000 |
| 12 or 13 | 64 | 5 | 11,750 |
| 11 or 12 | 32 | 9 | 10,000 |
| 13 | 32 | 9 | 10,500 |
| 10, 11 or 12 | 512 | 4/5 | 11,750 |
| 13 | 512 | 4/5 | 13,250 |

Let j range from 0 to 511. Write x for the integer L2 response before decomposition. Take cells p=j and j+512 of x, each of width 128. A physical cell consists of logical entries transformed by P = [Stock.pack](../StockSource.lean). Squared energy after P is a sum of logical squares with weights wᵢ equal to 1 on multiples of four and 2 elsewhere. Their sum is 224 and sum of squares 416. Put

    d₀(x) = (x+8) mod 16 − 8
    d₁(x) = (⌊(x+8)/16⌋+8) mod 16 − 8
    h(x)  = ⌊(x+136)/256⌋
    Wₚ = Σᵢ wᵢ (d₀(xₚᵢ)² + d₁(xₚᵢ)²)
    Hⱼ = Σₚ∈{j,j+512} Σᵢ wᵢ h(xₚᵢ)².

Then zⱼ in [the column decomposition](tiles.md) is Wⱼ+Wⱼ₊₅₁₂+Hⱼ on a passed L2 trial. The formulas on arbitrary integer inputs serve as extensions in upper bounds.

Take the intersection of the donor hypotheses with these conditions on the original history.

1. On the actual pre-T₂ affine kernel, projection onto all words of the images for **each** group is surjective. The largest group has 20, 40 or 300 degree-128 polynomials for g equal to 32, 64 or 512 respectively.
2. In columns j<240 the actual opening energy oⱼ is at most A−3250.
3. For every j either Hⱼ≤3250 or both of the following hold. K, the maximum over all roots of X¹²⁸+1 of the sum of squared mask magnitudes on the m donor rows, is at most 1,000. The weighted Euclidean norm of the two response cells, computed with all donor raw digits replaced by their mean −1/2 **before packing**, is at most 4,500.

**The joint probability of reaching L3, satisfying these conditions and exhausting all 4,096 L3 proposals is below 2⁻¹⁴⁵.** The probability of reaching L3 outside these conditions still requires a bound or a separate admission argument. In particular no claim of surjectivity for every input follows from this calculation.

## Order of the comparisons

First use [the T₂ calculation](spectrum.md) on the true earlier leaf including the chosen L2 mask. All later estimates use nonnegative majorants depending only on S₂, that mask and independent earlier data. Drop any rank indicator before applying the donor comparison. The [L2 rejection bound](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) is .0047198061 uniformly. Its selected passing mask has subprobability dominated by the single fresh proposal law times 1/(1−.0047198061)<1.01. One can remove the passing indicator after using all its consequences. This step is valid with S₂ fixed under the real law.

The [donor lemma](../rank/donor.md) charges less than 2⁻¹⁵² in joint mass and a factor at most (2³²/q)^(2048·110)<1.01 on remaining expectations. On the comparison grid hold all other inputs to S₂ fixed, including unused digits. Each of the m donor blocks has independent raw digits uniform on −8 through 7. For fixed prospective L2 masks, distinct p use disjoint sets of these digits. They are independent even though the same mask acts on every p. No such claim is made on the set selected by a rank or nonce test.

## Autocorrelations of the masks

Put d=31m. For a displacement ℓ from 1 to 127 let Nℓ be the total directed overlap of the donor supports with their shifts and Aℓ the corresponding signed negacyclic autocorrelation summed over donors. Then Σℓ |Aℓ| ≤ 30d. Outside a fresh proposal mass below 2⁻¹⁵⁵ the following simultaneous bounds hold. The last two columns are the moment budgets derived below.

| m | max ∣Aℓ∣ | max Nℓ for ℓ≠64 | N₆₄ | μ | V |
|---:|---:|---:|---:|---:|---:|
| 10 | 129 | 184 | 223 | 9,980 | 1,360,000 |
| 11 | 136 | 197 | 239 | 9,900 | 990,000 |
| 12 | 142 | 209 | 253 | 9,840 | 780,000 |
| 13 | 148 | 221 | 268 | 9,800 | 620,000 |

A shift consists of cycles of even length L=128/gcd(ℓ,128). On a broken cycle the edge sign products are independent fair signs. On a full cycle their product is −1, from an odd number of wraps. The moment at s>1 for either sign of the sum is therefore at most ((s+s⁻¹)/2)^N. For a full cycle the exact expression subtracts ((s−s⁻¹)/2)^L. This includes the reversed pair at ℓ=64, where A₆₄=0.

For t≥1 sum the nonnegative support weights t^N over the entire shell but divide by the original 2⁹⁸. The numerator for one mask is the coefficient of X³¹ in

    tr([[1,X],[1,tX]]^L)^(128/L).

The transfer matrix records the new selected site and whether the preceding one was selected. Its traces obey T₀=2, T₁=1+tX and Tₖ₊₂=(1+tX)Tₖ₊₁−(t−1)XTₖ. The m rows are independent. [earlier.py](earlier.py) takes t=(s+s⁻¹)/2 for the signed bounds and t equal to the moment radius for overlap. It checks each Markov bound at the first integer above its cutoff, below 2⁻¹⁶⁴. There are fewer than 2⁹ tests.

## The two low planes of one cell

Write f=d₀²+d₁²−43, a centered function on ℤ/256. For normalized Fourier coefficients use [the certified trigonometric intervals](certificate.py). Put G=.993612, and let |k|ᵣ be distance to rℤ. The modulus ψ of the characteristic function of one uniform digit at frequency k/256 satisfies

    ψ(k) ≤ G^min(|k|₂₅₆²,64),     ψ(128)=0,     ψ(124 through 132) ≤ 1/15.

The absolute Fourier sums of f and f² are below 112 and 8,460. For f the amplitude at 128 is 1/2 and the combined amplitudes in residues 1, 2 and 3 modulo 128 are bounded respectively by u=13.214, 3.41 and 2. The sum at 129 and 130 alone is below 1/4. For f² the constant is 756.5 and the combined amplitude in residue 1 is below 125. Negative residues have identical bounds.

For one or two output frequencies form v in each donor by applying the transpose of its negacyclic mask to the sparse frequency vector. The raw digit transform uses Pᵀv. Give each coordinate of v cost min(|vᵢ|₁₂₈²,16). A singleton of Pᵀ pays its cost. A pair a,b pays twice both costs in total. Indeed if one of |a±b|₂₅₆ is at least eight it pays 64. Otherwise half sums and differences of their small representatives give representatives for a,b modulo 128 and the sum-of-squares identity applies. Thus the 32 physical singleton positions, [0,16) and [64,80), have multiplier one and the other positions two.

Write e for total unweighted cost. As the two output sites rotate together, the costs rotate, up to signs of the contributing frequencies at a wrap. Use the signed rotation of the second frequency, which leaves the Fourier amplitudes unchanged and keeps the chosen autocorrelation sign. The cost L on singleton positions averages e/4. By the convex chord in 0≤L≤e for G^(2e−L), the average absolute transform with weight wᵢ is bounded by (G^e+3G^(2e))/2 and with weight wᵢ² or wᵢwⱼ by R(e)=G^e+3G^(2e). These use only the maximum weight in each case.

A single frequency 128 gives zero because an odd support has at least one odd coordinate after Pᵀ. Frequencies with |k|₁₂₈≥2 cost at least 4d. This bounds the absolute deviation of E Wₚ from 9,632 by

    D = 128 u R(d) + 112·224 G^(4d).

For E(Wₚ−9632)² the diagonal is at most 416·756.5+256·125 R(d)+8460·416 G^(4d). For the off-diagonal, the pairs with both residues ±1 give cost 2d±2Aℓ. Summing the four sign combinations and rotations costs at most

    J(Aℓ) = 256 u² (R(2d+2Aℓ) + R(2d−2Aℓ)).

J is convex even. Use the chord from zero to the listed maximum a₀ of |Aℓ| and Σℓ |Aℓ|≤30d. For the remaining pairs with overlap at most c the following bounds include all frequency multiplicities.

* Both 128 cost at most 1/4 in amplitude. With one 128 and one actual ±1 or ±2, at least one entry per donor stays within four of 128 modulo 256. Charge 2·112·15⁻ᵐ. For the other frequency near 128 use the residue cost d and the amplitude bound at 129,130 and their negatives. Charge G^d. This avoids requiring an odd entry after adding two near-parity frequencies.
* If either residue has magnitude at least four, the unmatched positions give 112² G^(16(d−c)). For magnitude three the bound is 8·112 G^(9(d−c)).
* The remaining pairs with magnitudes 1 and 2 cost at least 5d−4a₀, those with both 2 at least 8d−8a₀. Their amplitude sums are at most 8·3.41u and 4·3.41².

Multiply the residual at the ordinary overlap by 224² and add 128·4 times the residual at the special overlap. Shifting the center adds at most 2D(μ−9632)+(μ−9632)². The exact checks give E Wₚ≤μ and E(Wₚ−μ)²≤V uniformly in the fixed contributions.

## The high plane

Use [high_plane, centered_digit and donor_high](../Quadratic.lean). The inequality 42325h(x)²≤x²+27925 holds on every integer. A centered raw digit is a sum of independent signs times 1/2, 1, 2 and 4, hence subgaussian with proxy 85/4. Stack the two cell maps from raw centered digits, multiplying output i by √wᵢ. Write B for their matrix and z for the fixed weighted offset. Its block for one donor uses the negacyclic mask after P. Diagonalizing all masks at the 128 odd roots gives squared operator norm at most K for the concatenated masks before weighting and packing. Each of the latter two operations contributes at most a factor two to the squared norm. Thus for K≤1,000,

    ‖BᵀB‖ ≤ 4,000
    tr(BᵀB) ≤ 2·13·224·2·31 = 361,088
    tr((BᵀB)²) ≤ 4,000·361,088.

Here every mask row has squared norm 31 before P and B is nonzero. For ‖z‖≤4500 the quadratic-form theorem from [PaperLib](../external.md) gives probability at most exp(−112)<2⁻¹⁶¹ for Hⱼ≥3250. The mask and offset tests are independent of the raw donor cells on the comparison grid. Thus the alternative in condition 3 costs at most 512·2⁻¹⁶¹, with no conditioning on a passed response.

## A finite comparison for W

The [propagation check](propagate.py) uses increasing convex functions h with nondecreasing second derivative, allowing continuous first derivatives and piecewise constant second derivatives. Put M=14336+6300, Y=min(W,M), d′=M−μ and b=μ−V/d′. Then E Y≤μ and E(Y−μ)²≤V. The quadratic tangent to h at b agreeing with h at M majorizes h for all 0≤Y≤M. Indeed the quadratic remainder divided by (Y−b)² is the integral of (1−t)h″(b+t(Y−b)) from zero to one, increasing in Y. Its value at M is nonnegative and the tangent slope is nonnegative. Thus the quadratic has nonnegative derivative at μ. Its expectation is bounded by its expectation on a two-point law with mean μ and variance V, supported on b,M with probability V/(V+d′²) at M. On these two points the function and quadratic agree.

For the amount removed above M, let X be the first-plane energy. Then

    h(W)−h(Y) ≤ max(0, h(X+14336)−h(M)).

One donor suffices to compare X. Modulo 16 its packing image contains all even vectors. The mask is a unit since X¹²⁸+1=(X+1)¹²⁸ modulo two and support weight is odd. Invertibility lifts modulo 16. Hold the other contributions fixed. The result is uniform on a coset containing all even increments. Conditional on its parity vector, the coordinates are independent uniform within their own parities. Each odd square is dominated for increasing convex tests by equally mixing its two neighboring even squares, with 8² represented by (−8)². A uniform odd digit gives exactly the uniform even square law under this replacement. Iteration gives the all-even independent comparison Xₑ. This use of convexity also applies to the displayed positive part.

Consequently add the atoms 14336+Xₑ for Xₑ>6300 to the two-point law, subtracting their total mass at M. The script checks nonnegativity, rounds atoms upward to a multiple of ten and convolves twice. This is valid for Wⱼ+Wⱼ₊₅₁₂ by independence on the donor grid and translation of the test function. No independence between the two digit planes of one cell is used.

## Propagating the prices through two observations

Use the increasing price C of [the high-frequency calculation](spectrum.md). Write T for the grid energy of n image cells in one column, and tₙ for its cutoff from [tiles.py](tiles.py). Define

    rⱼ = (A if j<240 else 3250) + 224·1{80≤j<272}
    nⱼ = 4 for 80≤j<240 and 5 otherwise
    Fⱼ(x) = ( E[1{T≤tₙ} 2^(a C(T+rⱼ+x))] )^(g/512).

Conditional on the true earlier leaf meeting the projection test, pay ρ₂(2⁻¹⁴⁸+512·2⁻¹⁶⁰) for the high frequencies and cutoffs, where ρ₂=(2³²/q)^(128·300)<1.001. For the rest, if Q₃>.975 then the sum of certified prices exceeds .975·512. Apply exponential Markov with parameter a/(512/g) in base two, then Hölder with exponent 512/g for the groups. Within a single group the projected field words can be compared to the independent digit grid. This yields the additional bound

    ρ₂ 2^(−.975 a g) ∏ⱼ Fⱼ(Wⱼ+Wⱼ₊₅₁₂).

The formula uses the actual pointwise consequences oⱼ+Hⱼ≤rⱼ before adding any bit suffix. For paths meeting condition 3 via its second alternative but violating Hⱼ≤3250, charge the high-plane bound separately. Remove the other tests and integrate this product in the comparison order above.

To bound F from above [propagate.py](propagate.py) rounds the image energy up to a multiple of 50, evaluates powers of two with 28 fractional exponent bits rounded up and 74 fractional value bits rounded up, and extracts successive square roots upwards. Take Δ=100. Let Bᵢ bound F((i+1)Δ) in these units. Start with y=B₀ and d the least even integer ≥B₁−B₀. On interval [iΔ,(i+1)Δ] put

    c = max(previous c, ⌈(Bᵢ₊₂−2Bᵢ₊₁+Bᵢ)/2⌉),   initially previous c=0
    h(iΔ+uΔ) = y + d/2 + du + cu²,     0≤u≤1.

Update y to y+d and d to d+2c. The derivative is continuous and nondecreasing, as are the second derivative steps. Inductively y≥Bᵢ and d≥Bᵢ₊₁−Bᵢ, so the entire piece dominates F. The domain includes both rounded cells. Independent donor cells allow integration column by column. The checked product with the Markov factor costs at most 2⁻¹⁴⁶ on the comparison grid.

The total joint charge is bounded by

    2⁻¹⁵² + 1.01²·1.001 (2⁻¹⁵⁵ + 512·2⁻¹⁶¹ + 2⁻¹⁴⁶ + 2⁻¹⁴⁸ + 512·2⁻¹⁶⁰) + .975⁴⁰⁹⁶
    < 2⁻¹⁴⁵.

The last term uses fresh L3 proposals with the original one-attempt rejection probability. The first term pays the donor lemma once.

## Replay and scope of the measurements

Run the following from this directory with assertions on. The first command checks both recorded batches against their original source digests. The next two check the proof arithmetic.

    python3 -B measure.py
    python3 -B earlier.py
    python3 -B propagate.py

To recompute the summaries use [raw run directories](../paired/README.md), once with each batch.

    clang++ -O3 -std=c++20 -Wall -Wextra -Werror measure.cpp -o /tmp/measure-early
    python3 -B measure.py --binary /tmp/measure-early --runs DIR --batch first --save NEW

Use the first m rows of 16,17,18,19,20,21,24,25,26,27,28,22,23. The checker reconstructs the exact L2 response, uses [fixed-point cosines](../Roots.lean) with one unit of error per summand in each component, and computes twice the fixed offset with integers. Across the two sets of 48 recordings the largest K bound was 838, squared offset 11,445,570, opening energy 6,330, Hⱼ 339 and sum oⱼ+Hⱼ 6,571. These are measurements from one request. The measurements neither check projection ranks nor estimate the exceptional probabilities required for arbitrary inputs.
