# A small L3 admission exception before revealing the matrix images

Fix the input and query before the ideal setup, and use the actual first passing nonce at each level. In the [affine observation order](../images.md) stop after reaching the L2 search, deciding it and fixing its selected response Z₂, before observing T₂. Earlier failure gives no event. Write Q₃ for one minus the one-attempt L3 admission probability of the resulting physical S₃. Compute Q₃ after the rest of that witness is known. These are sufficient tests in the proof only.

**On any such observation with a passing L2 search satisfying either test below, the probability that Q₃ exceeds 39/40 is below 2⁻¹⁴⁵.** The joint contribution of all these observations to L3 exhaustion is below 2⁻¹⁴⁴. The unproved term is the reached mass outside the tests. Variables across different groups can be dependent. The second test uses no information about the L2 opening.

## Inputs to the two tests

The first 3,072 cells of S₃ hold six rows of Z₂. Let zⱼ be the sum of the six physical squared norms in column j. Next are 240 opening cells, then 2,400 T₂ cells, then 192 bit cells. All cells have width 128. Let oⱼ be the opening energy in the column, zero for j ≥ 240. For test A, compute it with the fixed point, which requires no additional setup reads. For test B set oⱼ to 14,336 for j < 240, its deterministic maximum. The 192 bit cells have energy at most 224 each by [the binary cap](../../reference/argument.md#2-bounding-the-cost-for-every-compression-pair). This charges them regardless of subsequent measurements or dependence on T₂.

The eight planes of image i occur at positions 3312+8i through 3319+8i, reduced modulo 512 for the columns. Thus columns in a group of eight are fed by the same n images, with n=4 in columns 80–239 and n=5 elsewhere. Split the columns into consecutive groups of g starting at zero. For each group restrict the projection onto **all scalar words of its images** to the remaining setup kernel. Write d for the number of missing dimensions of this projection. This is a separate rank test for each group. It is taken on the same earlier leaf before any of the target images are revealed. No rank across groups is needed. An upper bound for d can be used. Put

    eⱼ = zⱼ + oⱼ + 224 · 1{80 ≤ j < 272} + 128 d,
    Hⱼ = eⱼ + 4816 n.

Round Hⱼ upwards by the step in the table. The price Uⱼ below is in bits, and a group’s d is used in **each** of its columns.

| Test | g | At most this many image polynomials together | Tilt a | Step | Required Σ Uⱼ |
|---|---:|---:|---:|---:|---:|
| A | 8 | 5 | 40 | 250 | ≤ 10,624 |
| B | 64 | 40 | 14 | 50 | ≤ 5,820 |

For example for test B with d=0 the deterministic condition zⱼ≤19,750 in every column suffices. The sum criterion allows larger individual contributions. For a version with some images fixed by the observations, move their actual energies into eⱼ, decrease n and use the rank requirement just on the remaining images. Their identities must be chosen from that leaf. All n from zero through five are supported by the calculation.

## One group at a time

For each group keep a maximal independent set of projected scalar functionals. Their values are independent uniform field words conditional on the earlier leaf. For the other d words add independent dummy uniforms **in the probability calculation**. The actual omitted digit has squared magnitude ≤64 and packing weight ≤2, hence the actual energy in column j is at most Hⱼ−4816 n+Xⱼ, with Xⱼ the energy from the completed image words. Indeed each omitted scalar contributes at most one digit to a given column. These bounds are simultaneous on the enlarged probability space. All groups retain their actual dependencies.

Let C(v) be the increasing [Fourier price](review.md) in units of 1, so that Q₃ ≤ Σ C(Eⱼ)/512 at physical column energies Eⱼ. Use the next multiple of 50 for v and price 512 past the last entry. Use the density comparison for just one group. Its completed field law is dominated by the uniform 32-bit grid at cost

    ρ ≤ (2³²/(2³²−99))^(40·128) < 1.001.

On that grid all eight radix-16 digits of each word are independent. Different images also use disjoint words **within the group**. Hence the Xⱼ of the group are independent and the law of Xⱼ is the sum of 32n squares with weight one and 96n squares with weight two on uniform digits −8 through 7. Its mean is 4816 n. The cumulative counts from [square_cdf](../../reference/prices.py) are coefficients of

    (Σ_{k=−8}^7 x^(k²))^(32 n) (Σ_{k=−8}^7 x^(2k²))^(96 n)

summed through the specified energy. The recurrence follows by logarithmic differentiation. It checks total mass, mean and variance exactly. Take cutoffs

    t₀,…,t₅ = 0, 10941, 18352, 25095, 31515, 37734.

Each grid probability Pr[Xⱼ>tₙ] is at most 2⁻¹⁶⁰. Charge any such exception by a union bound of 512 ρ 2⁻¹⁶⁰. Otherwise use the following logarithmic price

    2^Uⱼ ≥ E_grid[1{Xⱼ≤tₙ} 2^(a C(Hⱼ−4816 n+Xⱼ))].

[tiles.py](tiles.py) rounds the exponent inside up to a whole bit, then rounds the logarithm of the resulting rational moment up to a whole bit. [before_point.py](before_point.py) uses steps of 1/128 bit for both. It brackets 2^(i/128) with adjacent multiples of 2⁻³⁶, testing by raising to power 128. It uses the larger endpoint for the exponential and the smaller for certifying an upper logarithm. All price decisions are integer comparisons.

## No independence across groups

Let B=512/g and Y_b be the product of the terms inside the last expectation for group b. On the complement of the cutoff exception, if Q₃>39/40 then

    (∏ Y_b)^(1/B) ≥ 2^(a g · 39/40).

Hölder bounds the expectation on the left by (∏ E Y_b)^(1/B). Each factor E Y_b is at most ρ times 2 to the sum of its Uⱼ, by the independent grid on **that group only**. Applying Markov gives an additional cost at most

    ρ 2^(Σ Uⱼ / B − a g · 39/40).

The exponent is at most −146 in A and −146.1 in B. With the cutoff exception the total is below 2⁻¹⁴⁵. Choose the applicable comparison on the earlier observations before exposing any T₂. If both pass one need only charge once. On the remaining good histories (39/40)^4096 < 2⁻¹⁴⁹ by [retry_price](../Exceptional.lean). This gives the claimed joint bound after integration. The retry power stays inside the expectation.

## Checks

Run these commands in this directory with assertions enabled.

    python3 -B tiles.py --read first.csv second.csv
    python3 -B before_point.py --read first_z.csv second_z.csv

The CSV files record the run, source SHA-256 and 512 initial Hⱼ with d=0 and actual oⱼ, or the 512 values of zⱼ alone for the files ending in _z. The second replay checks the compatibility of both measurements and bounds every inferred opening energy. With 23 hypothetical omitted field words per group, the largest test A sums were 10,191 and 10,300 in two batches of 48. With one omitted field word per larger group, the largest test B sums in units of 1/128 bit were 739,567 and 744,911 against 744,960. Two omissions per group exceed this test in some records. Pass a [raw run directory](../paired/README.md) via `--runs DIR` and optionally `--output FILE` to recalculate the data. These measurements are paired, share one request, and test only the energy inequalities. They supply no rank or earlier exceptional probability bound.
