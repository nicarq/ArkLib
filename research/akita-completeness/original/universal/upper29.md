# Row 29 from an affine upper product with arbitrary dependencies

Fix any input and a set of b=1 or 2 bands, including any low bands. Use the original tape, [StockSource](../StockSource.lean) and [StockFold](../StockFold.lean). On meeting any test below the corresponding T₂[29] comparison costs less than **2⁻¹⁸⁵** in variation on the reached submeasure. The tests use only the ranks before reading the selected upper coefficients. This does not price missing every test. Run [upper29.py](upper29.py) with [clipped16.py](clipped16.py).

## The rank test

Hold Ω as in [attainB1](attainB1.md), the earlier masks and points, then all T₁ values and the reductions of B₁ and D₁. Take the formal readings at both compression steps of L1 in their true order. The remaining setup law is uniform on an affine leaf. The selected multipliers below use slots of this very tape.

Select the actual A₁ upper quotient and any k of the five upper products from the four formal B₁ slices and formal D₁. Hold the unselected uppers. Omit each forced final zero from the selected coordinates. In each tested band **hold the setup keys of the selected upper digits**. These are big offsets [14,22) for A₁ and one each at offsets 22,…,26 for the five smaller uppers in order. Write n=2047+255k and let d be n minus the affine scalar rank of the selected coordinates through the listed observations. No geometric restriction on this deficiency is imposed.

| Bands | k | n | Maximum d | t in units of 1/240 |
|---:|---:|---:|---:|---:|
| 1 | 0 | 2047 | 149 | 24 |
| 1 | 1 | 2302 | 252 | 26 |
| 1 | 2 | 2557 | 358 | 28 |
| 1 | 3 | 2812 | 465 | 30 |
| 1 | 4 | 3067 | 575 | 31 |
| 1 | 5 | 3322 | 685 | 33 |
| 2 | 5 | 3322 | 52 | 21 |

The test and selection can use the data through both compression levels before the upper observations and key observations. The comparison retains the listed observations of the chosen test. Other setup-affine readings with fixed coefficients can be held too, evaluating d through them. Any added observations must preserve uniform affine leaves and be made before the selected upper values. No earlier comparison prices a dependency on L2 selection here. On reached events use the raw comparison after L1 and discard later stopping indicators as in [grouped](grouped.md).

## A bound on an arbitrary affine source

Take n one-word functions gᵢ of unit modulus. Let fᵢ be the supremum of their absolute normalized Fourier coefficients. On a uniform affine subspace of codimension d, even with arbitrary additional linear modulation,

    |E ∏ gᵢ|² ≤ t^(−2d) ∏ max(fᵢ²,t)       for 0<t≤1.

To verify this, write W for the dual of the direction space and W[I] for its vectors supported on I. Maximize 2 dim W[I]−|I| over subsets I, and hold coordinates I. On the remaining set J the new dual is V=W projected on J with dimension d′=d−dim W[I]. Then |I|+2d′≤2d and 2 dim V[A]≤|A| for every A⊆J by testing I∪A.

Take a distribution on coordinate bases of V whose marginal vector x has minimum squared norm. Every basis with positive probability minimizes the sum of xᵢ over the basis by a directional derivative. Any such basis uses the full rank of coordinates with xᵢ≤1/2 before selecting from the rest, since otherwise a lower-weight exchange is possible. Hence if A contains all coordinates with xᵢ>1/2, every supported basis uses exactly dim V[A] coordinates in A. Their marginal sum cannot exceed |A|/2. This forces A empty.

By Fourier inversion on the remaining affine space, take absolute values, then apply Hölder with this basis distribution as in [halfspace](halfspace.md). The bound is the product of counting norms of the transforms at exponents 1/xᵢ. Indeed for each basis take the product of powers 1/xᵢ on its coordinates, whose sum over V factors by the basis bijection. Extract zero-weight coordinates by suprema. Interpolate the counting norms between the supremum and the 2-norm one. Squaring gives factors fᵢ^(2−4xᵢ). Each costs at most max(fᵢ²,t)t^(−2xᵢ), and the removed coordinates each cost an additional t⁻¹ against their clipped factors. The bound follows from |I|+2d′≤2d and is independent of the held coordinates.

## The actual characters

At a fixed nonzero output character the selected coordinates contribute just such a product of digit phases. All other cells have fixed multipliers. Their character, averaged over the remaining setup at fixed selected coordinates, is either identically zero or a constant phase times a linear modulation, by factorization through the affine image. Thus the preceding estimate applies. Positions 224 through 431 of row 29 in ordinary cells are exactly these upper blocks before selection. All are aligned to complete 128-word cells. Removing the forced final zero does not change the coefficients of any other word.

The clipped bound uses only the character and the selected setup keys. Drop the test indicators for its expectation. Under the unconditional setup law, if both small signs occur in the union of the character supports, the eight digit frequencies at every word are independent uniforms across all selected words. Indeed for each actual cell the key contributions sum independent linear images onto both signs, then the packing transpose is invertible. If just one sign occurs, the frequencies are paired at distance 64 with multiplier ±ι as in [onefresh](onefresh.md), with independent groups of size at most two. This uses the original marginal even when rank and modulation depend arbitrarily on the selected keys.

For both signs use the clipped expectation C(t) of [clipped16](clipped16.md). For one sign, use Cauchy on each pair, at cost per word at most √(A+t²), where

    A = q(2³²/q)⁴ (Σ_{|j|<16}(16−|j|)² / 16⁴)⁸.

Indeed the expected fourth power of the supremum is bounded by the expected sum of the fourth powers, at most A by the four-digit identity in onefresh.md. The clipped square of the squared supremum adds at most t².

Summing the squared character bounds therefore costs at most

    t^(−2d) (2^(4096b) C(t)ⁿ + 2·2^(2048b) (A+t²)^(n/2)).

Each of the three terms is below 2⁻³⁸⁰ by the rational checks. Sum over at most 32 selections before taking a square root. Parseval and Cauchy over leaves give the claimed variation, which may be removed on the retained marginal for the uniform upper comparison.
