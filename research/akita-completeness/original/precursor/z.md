# T₄ projections of smaller sets and the original Z

Use the model, observation order and layout of range.md. Write k∈{2,4,6,8,10,12}. Suppose the projection onto **each set of at most 3k of the 56 T₄ polynomials** is surjective on the earlier affine fiber. A weaker sufficient version tests just the images supplying the lower cells for any k columns, plus any k images for the energy estimate. No joint independence of all 56 is assumed.

The following statements price the original Z in original/quadratic/positive.md. They complement the stronger direct result of range.md when the full rank hypothesis there is unavailable. Use the 560 known cells and E₀ as in that proof. For a magnitude a let w(a) be exp(7 a²/75000) rounded upwards by the Taylor comparison in z.py. It uses an upper geometric tail after degree 16 and rounds up to multiples of 10^-9. Put

    Y(cell) = (sum of w over its 128 coefficients / 128)^31.

Let μ be the independent 32-bit grid expectation of Y of one packed lower plane, rounding up to 10^-14 after computing the grid moment. For a top plane use T=((32w(2)+48(w(4)+1))/128)^31. This bounds the true unrounded exponential statistic since its 32 singles have magnitude ≤2 and the sum of the two squares in a pair is ≤16. For each j let

    c_j = ceil(μ^l_j T^t_j ∏ Y over the known cells in that column).

On the following simple profile

    E₀≤23,500,000,    Σ c_j/128≤181,000,    max c_j≤1,400,000,    Σ c_j²≤10^13,

the probability of Z>250,000 or E₅>47,009,140 is bounded as follows. These are conditional bounds on the stated earlier affine fibers and also joint bounds after integrating over the qualifying histories.

| k | Images needed at once, at most | Upper probability |
|---:|---:|---:|
| 2 | 6 | .010734735 |
| 4 | 12 | .000341698 |
| 6 | 18 | .000025611 |
| 8 | 24 | .000003377 |
| 10 | 30 | .000000685 |
| 12 | 36 | .000000196 |

For the same price test, both recorded batches pass the precursor numbers. Using the individual vectors c_j, the largest conditional Z-only price at k=12 over the two batches is ≤.000000003176 if the projection holds. This says nothing about the rank of those actual histories.

## Proof

Let μ₀ be the unrounded grid expectation of the rounded cell law Y. Majorize 128Z by Σ c_j W_j where W_j is the product of Y/μ₀ on the l_j lower cells in column j. This is a pointwise upper bound. On the independent centered grid the W_j are independent, of mean one, since even different lower planes of one word are independent. The k-th power of Σ c_j(W_j−1) is nonnegative because k is even. Its expanded terms each inspect at most 3k images. The actual affine law therefore gives exactly its expectation under *independent uniform field words*, by matching each signed monomial before any inequalities. Apply density ≤1.001 to the entire nonnegative polynomial to move from that field law to the independent grid. This order is essential to preserve centering.

For one lower cell, add the independent contributions from 32 single digits and 48 pairs. Each pair uses w(|a+b|)+w(|a−b|), so the two physical components are retained jointly. Binomial convolution gives the first 31k moments of the sum and hence the first k moments of Y. Raise each normalized moment to l_j and binomial-expand around 1 to obtain grid centered moments of W_j. In the polynomial expansion of independent centered variables replace each signed moment by its absolute value rounded up in units 10^-14. The direct computation prob uses these bounds with c_j.

For a profile let K_i be the maximum of the three centered moment bounds at order i. Coefficientwise in nonnegative Taylor bounds use

    ∏_j (1+Σ_{i≥2} K_i c_j^i x^i/i!)
        ≤ exp(Σ_{i≥2} K_i 10^13 (1400000)^(i−2) x^i/i!).

The program major differentiates the right side and takes coefficients recursively, rounding upward. Multiply the k-th derivative bound by 1.001/[128(250000−181000)]^k. This gives the Z price.

For the energy price use just the 280 lower planes after bounding the top cells by 224·4 each. The lower total has grid mean 280·224·683/2. The even moment centered there matches the independent field-word expectation under the rank assumption on k images. Apply the same density argument, then convolve centered squared digits with weights one (32·280 copies) and two (96·280 copies). Divide by the k-th power of the remaining gap. The displayed numbers sum the two separately rounded prices.

Run python3 -B z.py ../paired/runs ../paired-check/runs. The recording paths are optional. This result prices E₅ and Z only. Invoking original/quadratic/refined.md still requires its shape conditions. In contrast, range.md integrates the uniform energy theorem and a separate full-shell test.
