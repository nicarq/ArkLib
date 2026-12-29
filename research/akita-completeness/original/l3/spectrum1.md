# Charging spectral failure to a single image plane

Use [the physical column](../columns.md) with the masks of [Stock.laterMask](../StockSampler.lean). The following are two deterministic tests on one packed plane. The probability calculation assumes only that this plane has independent uniform logical letters in −8 through 7. For an upper comparison on a submeasure, use the test as part of the nonnegative integral over that grid, multiplying by the original comparison factor.

Write F for the transform of a single cell at a given rotation and frequency as in [spectrum](spectrum.md). For each of the 67 tilts q of [spectrum3](spectrum3.md), put

    R₁(q)=average w(q,j) |F|,    R₂(q)=average w(q,j) |F|².

Use the uniform average over 128 rotations and 1024 frequencies. The weight is 1/(5 |1−q exp(2πij/1024)|) at |j|≥40, and zero on the remaining frequencies. Let Eᵢ be the event that Rᵢ exceeds 2⁻²⁰ at some tilt.

If a column has one plane outside E₁, its price is bounded by [the packed-pair table](pairprice.md). This also holds if two different planes in the column are both outside E₂, since the average of w |F F′| is at most the geometric mean of the R₂ values by Cauchy–Schwarz. The other cells in the high-frequency estimate cost at most the same K exp(cE) used in [spectrum](spectrum.md), with the designated cells omitted or replaced by zeros. These are pointwise implications. Neither the two planes nor the rest of the column need to be independent.

For a grid plane and each fixed j the second moment is bounded by c(q,j) of [spectrum3](spectrum3.md). Let a(q) and b(q) be the weighted averages of √c and c with the same w and the same normalization. By the triangle inequality in L², E R₁(q)² ≤ a(q)². By linearity E R₂(q) ≤ b(q). Markov's inequality and the tilt union give

    Pr(E₁) ≤ 2⁴⁰ Σ a(q)² < 2⁻³⁴,
    Pr(E₂) ≤ 2²⁰ Σ b(q) < 2⁻⁴⁵.

[spectrum1.py](spectrum1.py) checks the strict inequalities using the coefficient recurrence and rounded root bounds of spectrum3. The estimates have 34.084 and 45.591 bits respectively. They are too weak to discard the two events. [The 150-image calculation](../universal/spectralbill.md) includes both inside the exponential moment instead.
