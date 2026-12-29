# The 120 response images and the third opening row

Fix any coefficient table and ordinary point. Use [the weak root test](suffix.md) on a returned root mask. No fixed T₁ row test, point condition or additional rank hypothesis on D₀ is imposed. The statements are written probability arguments for [the stock experiment](../Challenge.lean). See [response.py](response.py) for the counts and [the seven groups](together.md) for a stronger comparison including raw products.

On arrival, outside a joint exceptional mass below 2⁻⁷⁷⁰⁰, all the T₂ products with source rows 0 through 11 and 14 admit simultaneous comparison by independent uniform field words, even together with any collection of products on nonzero opening rows 12,13 using at most one of these two rows per band. There is a single good event before the comparisons. The conclusion is domination of nonnegative tests of the indicated readings on that event by the expectation under the independent field law. It does not retain the earlier setup. Unsuccessful paths contribute nothing. The remaining test on the returned root can itself cost probability one for some requests.

## Setup directions

Use the root comparison of [suffix.md](suffix.md#root-comparison), preserving the first **640** big setup positions, D₀, T₀, and the root high product. The B₀ correction now uses [640,1408) with lifts through [1408,2560). A nonzero eight-tuple of duals of joint Hankel rank r imposes at least 768·8r−511 equations on the independent T₀ digits. Use the projective count of [tile.md](../rank/tile.md) and two bits per scalar pivot. The total failure is below 2⁻¹⁰⁹⁷⁰. The grid density is less than two by Bernoulli's inequality. The result allows any change of the first 640 big slots preserving D₀ on those slots to be corrected on the exterior while preserving T₀, B₀ and the root high product.

Before exposing D₀, the tape through slot 1407 is uniform at fixed T₀ and attainable root high product. In particular D₀ with any preceding subprefix is independent of T₀. In estimating a subsequent rank failure one may use the independent B₀ comparison, dropping the preceding success indicator. The prefix through 639, D₀ and the substituted B₀ are then independent of T₀. The high product may depend on T₀ and need not be uniform. Its only effect on X₁ at this point is in the actual first quotient. By [foldParts](../StockFold.lean) that quotient touches row 109 in local big positions 129 through 140. Nothing in the root compression products uses this quotient.

## The opening projection on row 14

Let sᵣ be a packed row of X₂ and Y(r,b) its T₂ product with band b. The two opening rows s₁₂,s₁₃ are fixed at a fixed L1 point. The next row s₁₄ uses L1 opening values at rows 64 through 95 and is fixed by T₀. On each sign of the degree-128 ring require that the projection of s₁₄ lies outside the span over the sign field of the projections of s₁₂,s₁₃. A failure restricts at most 128 scalar pivots that determine that projection and hence the entire row. There are at most (33²)¹²⁸ choices by [the shortness argument](grouped.md). This uses the span even when its two generators are dependent or zero.

To bound each atom of s₁₄ use only the 30 rows t=66,…,95. For any L1 point some pair (c,h) with 0≤c<256 and 0≤h<16 has nonzero extension-valued weight in openingEarly, since the weights sum to one. Fix a nonzero scalar component of this weight. In each row vary the T₀ digits at offsets 16i+h of its big slot c, 0≤i<128, except any top planes. The eight planes of 256 words in a big slot encounter at most one top plane. At least 112 lower letters are therefore varied. Their contributions at the chosen component go to distinct output coordinates i with the same nonzero factor.

On the full centered grid the ten lower radix-eight digits of one word are independent. The top digit is a uniform four-way choice translated by a bit depending on the lower digits. Condition on the underlying four-way choice and all nonvaried lower digits. There are at most two touched 256-word groups per row, and only 16 word offsets in each. List the top translation bits in those positions, at cost at most 32 bits per row. With a list fixed, all other terms in the chosen equations are fixed, even if a top digit occurs in a neighbor's opening. Specifying the row s₁₄ specifies every opening by unpacking and recomposing over the field. Consequently for each list there is at most one assignment of the varied lower digits. This proves the bound

    2 signs · 2 grid density · (33²)¹²⁸ · 2^((32−3·112)·30).

The test uses no information about successful L1 or L2 selection. At fixed T₀ satisfying the test the desired opening products are jointly uniform before the other observations, by independence of the first 640 slots from T₀ and full rank on both signs in every used band.

## Adding the response products

After the setup observations above, fix the first 32 big slots, hence all root compression values. This fixes X₁. Take the actual L1 proposal on each reached path, and keep the desired opening products. For a failed rank test on the 120 response products there is a nonzero tuple of output duals annihilating all the remaining directions. Restrict to a band b and row r with a nonzero multiplier λ on a chosen small sign, and within that band vary just the big slots

    W = {u : 39≤u≤60 and 3 divides 64r+u}.

This is outside the first 32 slots. Before imposing D₀, restrict the variation further to the chosen small sign in each ordinary cell. Every other row r′≤11 reads only positions floor((64r′+u)/3) outside the range 129 through 140. The quotient therefore does not enter any of these coefficients.

Allow the other eleven response rows and all three opening rows to contribute arbitrary duals on this sign, and allow 511 scalar degrees for D₀. Dividing by λ gives a space of dimension at most 14·64+511 for the sign projection of sᵣ on W. This counts possible projected arrays by at most (33²)^(14·64+511). The subspace may depend on the other coefficients, so we check that they stay fixed in the following variation.

For each c=(64r+u)/3 select one different raw slot in an X₁ row t in 96 through 108 for which 8(256t+c−16768) is divisible by eleven. Its eight planes are the first eight lower planes of a single group. All the groups used for the different c are distinct. Keep their other lower digits and the underlying top choices fixed. Every top adjustment can touch only c+1. In the twelve-row response positions of W any such change belongs to the same row r, at a later c. The openings in 12,13,14 are unaffected by these rows. Thus the subspace just counted is fixed.

An admissible whole assignment determines the three low bits at the response at every chosen c because the corresponding X₂ slot is the low radix-16 plane. Process c in increasing order. The one varied input at c is determined modulo eight by that response and all earlier choices. Its mask is a unit modulo eight since it has odd weight and X²⁰⁴⁸+1 is a power of X+1 modulo two. The eight possible input digits are different modulo eight. Thus each proposed array has probability at most 2^(−6144|W|) on the grid before density. This implication uses passage, where the response agrees with its signed representative. It places no distributional assumption on a passed proposal.

Union over the multipliers (at most q⁶⁴), twelve rows, ten bands, two signs and 4096 prospective L1 proposals and use the grid density less than two. The response rank failure costs below 2⁻²⁵⁴³⁰. On successful leaves integrate the response products at fixed opening products. Drop the earlier indicators and extra observations, then apply the opening law proved above. The sum of the three exceptions is below the claimed bound.
