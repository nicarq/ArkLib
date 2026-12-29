# An L2 output test before the point is drawn

Use any fixed input and query of [Stock.Challenge](../Challenge.lean). One sufficient hypothesis for its third stage is

    Pr_fresh[three successes and A★ > 39/40] ≤ 0.967·2⁻¹³⁶.

The [fresh law](outputlaw.md) uses a single prospective mask draw at each of L0, L1 and L2 and the original shared setup. The score below needs none of the ten point coordinates for the L2 opening. It is evaluated only for the proof.

**What this removes.** No upper-tail estimate on the actual L2 opening is required. This tightens the residual test on Z₂ and T₂ using a check on X₂ itself, including the previously capped rows 12–15 and 29. No native image or lift hypothesis is used. The displayed probability bound is **open**. The lookup tables and comparisons are written mathematics with arithmetic checks. The final probability implication is [third_of_draw](../DrawLaw.lean).

## A certificate on the known X₂

Use a row of X₂, padded as in [Stock.block](../StockSource.lean). For each of the sixteen banks in [bankprice](bankprice.md), unpack at each of 1024 vertices the two logical K letters with that bank index. Their multilinear extensions in ten variables give the logical K pair of the opening by [the embedding](../../images/partial.md). The actual packed opening has eight prime-field words per bank, before radix-16 decomposition. For t=0,…,15 the weight of bank t in a packed plane of X₃ is 1 for 4 dividing t, and 2 otherwise, by Stock.pack. This is an energy identity even for pairs crossing banks. The two output squares of a packed pair total twice the sum of its two input squares.

Group banks by ⌊t/4⌋. In each group take the 8 by 10 Jacobian of the eight logical outputs. Let H and J be the minors in the first eight and last eight columns. Both have total degree at most 65. In fact the degree-nine homogeneous part of each column is the same vector of leading coefficients multiplied by the product of the other nine variables. Any determinant term taking these parts from two columns vanishes by alternation. The degree bound is 9+7·8.

Use this row when all four groups pass the following sufficient test. On the line Xⱼ=t+j+1 for j=0,…,9, require one minor to have degree 65 and the two restrictions to have gcd one. This proves the multivariate polynomials coprime. Any common nonconstant factor would retain its full degree on this line by degree additivity in the minor of degree 65. In particular there is no randomness in choosing the line. The evaluation point of the honest protocol remains unchanged.

For such rows the sum of energies of **any** n planes in the opening has the following simultaneous bound off a total fresh mass less than 2⁻¹⁴⁶.

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Bound | 14,336 | 26,824 | 36,444 | 45,052 | 53,092 | 60,768 | 68,176 | 75,380 |

Fix the whole prefix before the fresh point, as in [EndpointLaw](../EndpointLaw.lean). Write Q=q⁴ and η=2³²/q. The two minors vanish together with probability at most 65²/Q² by [the coprime count](divisor.md). For either nonzero minor at the point, fix the two coordinates outside it. The remaining eight outputs have at most 8! nonsingular preimages for each prescribed vector. Indeed if there are m preimages, take m interpolating polynomials of individual degree at most d with identity values on them. Multiply these by all monomials of total degree at most l in the eight outputs minus the target. The products are linearly independent by expanding at a root in the lowest degree of a proposed relation and using its invertible linear part, as in [star](star.md). Each individual degree is at most d+l, giving m·binom(l+8,8) ≤ (d+l+1)⁸. Let l tend to infinity.

Convert the eight K values to their 32 physical words by the invertible packing map. At uniform values the digit grid costs a factor at most η³² by extending to a full interval of 2³² representatives. For n planes and A(x)=∑_{d=−8}⁷ x^(d²) the count is given by A(x)^(8n) A(x²)^(24n). Above one quarter of the tabulated value its relative tail is at most 2⁻¹⁷⁸. By addition over all 120 groups the failure charge is at most

    120·(65²/Q² + 2·255·8!·η³²·2⁻¹⁷⁸) < 2⁻¹⁴⁶.

There is no independence assertion across groups or rows.

## Computing A★

Use the six scores of [sorttile](sorttile.md) with ordinary openings. These are S₀, S₉₀ and S₁₂₆ from [outputlaw](outputlaw.md), each with either no further removal or the worst of the prescribed 19-image removals. In a tile with an opening use the first applicable table below, keeping the actual T₂ and Z₂ cells required by that score. Use the binary cap.

1. A zero row of X₂ has zero opening.
2. A certified row uses the table above.
3. Rows 16–28 use [critical](critical.md).
4. Rows 0–11 meeting either [support test](bank24.md) use the [response table](bankprice.md). Fix the choice of support and route for each of these rows before setup, independently of whether step 2 succeeds.
5. Use 14,336 per plane otherwise.

One may always fall back to a later applicable rule. Take the minimum of the six prices, allowing also the earlier bounds of outputlaw. The upper bounds are for the actual eight energies by weak majorization with the nonincreasing increments of each table. For tests with 19 images removed this applies on the simultaneous event for the valid positions of sorttile. The maximum over allowed patterns ensures the computed price includes this one. The same inclusion is needed for any adaptively selected image list. No such maximization is required for an opening test at a known prefix.

For [third_of_draw](../DrawLaw.lean) take A to be the passing score and P the union of the corresponding tests with the actual opening and actual low image values. Use the covered bound 2⁻¹⁴³ of [spectralbill](spectralbill.md), valid here since three fresh successes also reach on first passes. Charge the event O of critical at most 2⁻¹³⁶/80. Put the 19-image, response-table and certified-row exceptions together in E. Their joint mass is bounded by

    2⁻¹⁵⁰ + 2⁻¹⁴⁵ + 2⁻¹⁴⁶ < 0.004·2⁻¹³⁶.

Thus outside E and O, A implies P. This gives the stated remaining hypothesis with the original first-passing selection. In particular failure of the algebraic certificate is not itself an exception. It simply changes the price.

## Checks and scope

[open8.py](open8.py) checks the exact convolution, charges and table. [open8.cpp](open8.cpp) checks the optional certificate on saved physical X₂ rows. It inverts packing, expressing the Stock basis as 1,X,Y,X(Y−1) with Y²=2, X²=2+Y. It translates one Boolean axis at a time, sums edge differences by Hamming weight and interpolates the determinants on t=0,…,65. Its controls check field multiplication, interpolation, common factors, a zero row, a low-rank row and a generated positive case.

Run the prepoint, response_opening, hidden_images and output sections of [replay.py](../replay.py) with the prerequisites of the linked estimates. To reproduce the optional diagnostics from this directory use the following with each directory containing stock run folders.

    c++ -std=c++20 -O3 -ftrapv open8.cpp -o /tmp/open8
    python3 -B open8.py /tmp/open8 /path/to/runs ...

Among the same 142 saved records as in outputlaw, 128 certified every row and 14 had all rows zero. The checker also verifies the tables against the actual openings in the saved X₃. The maxima below round upward. The column count refers to removed images.

| Fixed images | Keeping all other images | Removing 19 more |
|---|---:|---:|
| 0 | .373430 | .517669 |
| 90 | .526628 | .690209 |
| 126 | .631718 | .792999 |

These observations prove no tail estimate over the honest law. For comparison, applying the same tables to [the 174-image diagnostic](ordinary174.md) makes all 142 best placements pass and only 14 worst placements pass. The best placement need not be valid. That diagnostic is excluded from A★ and from the E charge above.
