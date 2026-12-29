# A column test for the unchanged L5 range check

Let E be the energy of the actual 7×128×128 signed source, with all scheduled padding. Use [the conditional energy theorem](uniform.md) and [the pool and transfer estimates](../quadratic/positive.md). At L4 and terminal no further test is needed when 31E is within the corresponding cap. At L5 the following test suffices for the encoding check. It uses the physical magnitudes, without any rank, cross-correlation or distribution assumption. The event that histories pass this test still needs to be estimated under the preceding folds.

Fix a column. Work first on the **full** signed shell of each of the seven masks. Each scalar S in that column has the same marginal law, since the shifts with sign changes permute the uniform masks. This symmetry is used only before filtering. Let M = 1024 and q = 123/125, unrelated to the field modulus. For 0 ≤ j < M put θⱼ = 2πj/M and

    bⱼ(a) = |(q^a exp(−iaθⱼ) + q^−a exp(iaθⱼ))/2|
           = √( ((q^a + q^−a)/2)² + (cos(2aθⱼ)−1)/2 ),
    Bⱼ = (1/896) Σₐ nₐ bⱼ(a),

where nₐ counts the occurrences of the magnitude a among the 896 coefficients of the column.

For an integer x, put G(x) = q^[x mod M]/(1−q^M) using the least nonnegative residue. For any integer threshold T,

    1{S≥T} ≤ q^(T−S) G(S−T).

On S ≥ T the exponent after multiplying the powers is a nonpositive multiple of M. The other side is always nonnegative. The Fourier coefficients of G are 1/[M(1−q exp(−iθⱼ))] by the geometric sum. For each frequency, condition on all supports and average first over independent signs. The modulus is the product of bⱼ on the 217 selected sites. By the sampling inequality in [positive.md](../quadratic/positive.md) and arithmetic-geometric mean across the seven rows,

    |E₀ q^−S exp(iθⱼ S)| ≤ Bⱼ^217.

Use symmetry for the rejected values ≤ −2081 and charge the other excluded endpoint 2016. Before testing magnitude at any coordinate, condition the seven masks to be inner. The density ratio is at most α^−7 with α = .7115 by [the certified majorant](uniform.md). Sum over the 128 rotations and 128 columns. The probability of **any** overflow under independent inner masks is bounded above by

    L = 128(q^2016 + q^2081)/(M α⁷) Σ_columns Σⱼ Bⱼ^217 / |1−q exp(−iθⱼ)|.

If L ≤ .0029 and E ≤ 47,009,140, then a full L5 attempt passes both checks with probability at least

    .9927 (.464/16.5 − .0029) > 1/40.

For L4 the same formula uses .000237 and E ≤ 25,033,103. For the terminal stage it uses zero and E ≤ 36,624,205. Each leaves exhaustion below 2⁻¹⁴⁹. These are three separate conditional conclusions. No mean computed from the planner is used.

## Replay

Run `python3 -I range5.py --sample example.csv --read first.csv second.csv`. The sample is the largest bound among the two recorded batches of [setup pairs](../paired/README.md). Each of the 128 lines is a histogram with entries for magnitudes 0 through 64. The script recomputes the sample in integers, using the half-angle enclosures and upward-rounded powers from the [L3 certificate](../l3/certificate.py). It uses the upper cosine endpoint in the squared magnitude and the lower denominator. Conjugate frequencies have equal costs. For the two batches the script checks the recorded bounds only. Their CSV columns are the run name, SHA-256 of the source and the price rounded up in units of 10⁻²⁴.

For fresh raw inputs pass `--runs DIR --output FILE`. All 96 recorded inputs satisfied the range test, with maxima below .001765 and .001723 respectively. These data share a request and are paired within each batch. The price is sufficient even if the history was selected by earlier rejections, because its premise fixes the actual source before the next fresh attempt.
