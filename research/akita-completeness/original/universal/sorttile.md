# Eliminating 19 more image values from the two L2 estimates

The target is the pre-opening comparison in [outputlaw](outputlaw.md). At every fixed input and query, remove the values of the [19 selected low images](adjacent.md) from each earlier test for a cost below 2⁻¹⁵⁰. The selection uses T and the request. It can stay correlated with the remaining energies. No native rank test or openness of the setup prefix is assumed. This is an alternate sufficient condition. It still needs the stated tails for the retained energies.

[halfbill](halfbill.md) instead incorporates these same images into a direct 169-image test at X₃. Here we need no opening values and we may choose to keep the 90 or 126 earlier images in the residual.

## Half energies

For an image in row r and band b the tile is (30+10r+b) mod 64. The 24 possibilities with r=23,…,28 and b=0,…,3 occupy distinct tiles. Remove all four of row 23 and three in each remaining row as specified in adjacent. For one image let Yₐ be the energy in plane a. A half contributes the sum of 16 digit squares at weight one and 48 at weight two. This is an exact decomposition of the energy into two parts even though packing mixes the halves.

Outside a joint event below 2⁻¹⁵⁰, every selected image simultaneously satisfies the following bound on the sum over any subset of its eight planes.

| Size | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Bound | 13,196 | 22,102 | 29,832 | 37,038 | 43,930 | 50,604 | 57,120 | 63,510 |

For a fixed subset of size n, use the independent digit grid on 64 words at loss η⁶⁴. With A(x)=∑_{d=−8}⁷ x^(d²), the counting polynomial of that half is A(x)^(16n) A(x²)^(48n). [sorttile.py](sorttile.py) uses the logarithmic derivative recurrence of [prices.py](../../reference/prices.py) with these exponents. Multiplication by A(x)A(x²) gives the exact recurrence. The upper tail beyond half the displayed bound costs at most 2⁻¹⁶⁶. A full violation requires one half to violate. Count both halves of all 24 candidate images and all subsets, for a total at most

    2⁻¹⁵¹ + 48·255·η⁶⁴·2⁻¹⁶⁶ < 2⁻¹⁵⁰.

The first term includes the earlier comparison failures. Charge the second half separately only in the 64-word endpoint estimate of [blocked](blocked.md). The affine projections and the packet tests have common failures, and both half projections are charged for the additional affine tests. The checker includes the arithmetic of this exclusion. The chosen comparisons dominate on their branches before stopping, so the same bound applies to the fresh law with three successful attempts. This step needs neither independent halves nor a law conditional on Z₂.

## Rearranging eight columns

Use any one of S₀, S₉₀ or S₁₂₆ in outputlaw. Hold fixed the list of selected images. In each tile let v be the vector of eight residual energies excluding the opening and the selected low image if present. Include the binary cap. For a capped opening add 14,336 to each entry. For an ordinary opening in rows 16 through 28 use its subset bounds from outputlaw. Outside those rows use the cap where present in both tests.

Sort the residuals in decreasing order. For each applicable subset table add its successive differences starting at zero, in order. Each list of differences is decreasing. Let w be the result. Every partial sum of the true energies sorted in decreasing order is at most the corresponding sum of w, by taking that subset in each of the applicable tables. Thus the rounded indices xᵢ, namely the true energies divided by 50 and rounded up, satisfy

    ∑_{i≤j} xᵢ ≤ ∑_{i≤j} yᵢ,    yᵢ = (wᵢ+49)/50.

Let F be the table for this tile including its number of already covered images. Use the nondecreasing convex minorant H of F on an integer grid extending strictly past y₁, linearly interpolated. Put g(t)=max_{i≤t}(F(i)−H(i)) on integers. Then

    ∑ F(xᵢ) ≤ ∑ H(yᵢ) + ∑ g(⌊(y₁+…+yᵢ)/i⌋).

Indeed H is a constant plus a nonnegative combination of a linear term and positive parts. Each sum of positive parts is the maximum of partial sums minus the corresponding length times the cut. The partial sum bounds therefore apply to H. Each xᵢ also obeys the individual running-average bound in the second term. This argument does not assume convexity of the numerical Fourier table. The checker floors H at grid points, adds one unit when evaluating its interpolation and uses the floored values when bounding g. Tiles without a subset allowance use the original prices directly.

## Remaining probability

[The critical point analysis](critical.md) and [third_of_prepoint](../EndpointLaw.lean) supersede the two estimates below. It now suffices that the joint mass of three fresh successes and failure of both A and the worst A′ is at most 0.967·2⁻¹³⁶. [Outputlaw](outputlaw.md) gives the exact predicates. This is open.

### Earlier sufficient pair

Add each fixed fee, divide by 512 and use the minimum score. Call the two resulting estimates A′ and C′. Take the valid rank selection for the probability estimates. It suffices to prove on three successful fresh proposals

    Pr[A′ > 39/40] ≤ 0.84·2⁻¹³⁶,
    Pr[C′ > 39/40] ≤ 2⁻²⁴.

To apply [third_before_opening](../EndpointLaw.lean), define the two prefix failures by **nonexistence** of a pattern of the required sizes with both the displayed subset guarantees and a passing score of the corresponding kind. These predicates depend only on the prefix. The rank selection witnesses existence off the failure sets just bounded, so add at most 2⁻¹⁵⁰ to each right side. This fits 0.85·2⁻¹³⁶ and 2⁻²³ respectively. The two successful patterns need not agree. Each one separately proves the required implication into P. For the same reason one can also allow the earlier passing tests from outputlaw. This avoids any need to infer the earlier root proposal from X₂.

For diagnostics, take the maximum score over the possible low selections in each test. Start with all 24 low products covered and add back the largest change from restoring one in each of rows 24–28. This is exact because their tiles are disjoint. The first two columns below use no low selection, for comparison. Maxima are rounded up over the 142 saved records of outputlaw.

| Fixed score | Ordinary | Capped | Ordinary with 19 hidden | Capped with 19 hidden |
|---|---:|---:|---:|---:|
| S₀ | .606467 | .675288 | .779504 | .858523 |
| S₉₀ | .759943 | .800292 | .973766 | 1.024862 |
| S₁₂₆ | .860806 | .898346 | 1.071031 | 1.119834 |

The 126-image version passes on only 14 records after hiding these additional images. S₀ passes on all records. This illustrates why retaining a choice of tests helps. These are arithmetic diagnostics, with no probability interpretation for the unrestricted request. Run [sorttile.py](sorttile.py) with the same runs directories as in outputlaw.
