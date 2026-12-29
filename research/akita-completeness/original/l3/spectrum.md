# An L3 range estimate using four or five existing image cells

In the original [observation order](tiles.md), stop before T₂. Charge the actual opening or use the deterministic upper bound. For each of the 512 columns, project the remaining setup onto all scalar words in the **n** images supplying this column. Let d be the scalar deficiency of this projection in a space of n·128 field words. Require

* d≤4 if n=4,
* d≤17 if n=5.

On these observations the following simultaneous conditional statement holds, except with probability below 1.001·2⁻¹⁴⁸. Let Vⱼ be the actual packed energy in column j. The conditional rejection probability Q₃ for the completed witness is bounded by the average of the following increasing prices at the 512 values Vⱼ. Use [the table](conditional.txt) with a ceiling to a multiple of 50 and price 512 after its final entry. This is a written proof with integer arithmetic checks.

| Energy cap | [Bound for any input](review.md) | Bound here |
|---|---:|---:|
| 45,000 | .166291911 | .120864457 |
| 48,000 | .321595300 | .235984063 |
| 51,500 | .647383137 | .483092430 |
| 53,750 | .972115269 | .733392739 |
| 55,000 | 1.202021418 | .911037882 |
| 60,000 | 2.595840856 | 2.003046232 |

In particular the largest tabulated cap with price ≤.975 rises to 55,350. This comparison keeps the original truncated supports, signs and packing. Binary suffix cells may depend arbitrarily on the images. No independence of columns is needed for this statement.

## A second moment on the upper frequencies

Use the [tilted Fourier bound](review.md#finite-tilted-fourier-bound) with no padding. Write q for the real tilt, M=1024, θ=2πj/M and z(a)=(q⁻ᵃ exp(iθa)+qᵃ exp(−iθa))/2. For a fixed row and rotation the transform after the independent signs is

    F = (1/2⁹⁸) Σ_S ∏_{i∈S} z(aᵢ),

where S runs through the actual colex prefix. The magnitudes aᵢ include all 128 physical coefficients in the rotation. Permutations and negacyclic signs preserve the calculation below, since z is even and we keep the correct pairs.

**On a single independent digit plane, E|F|² ≤ 2⁻⁵⁵** for 40≤j≤512 and all 67 tilts q=1−s/10000 with s=100,105,…,430. Other upper frequencies are conjugates. The grid plane comprises independent uniform digits −8 through 7 before packing, hence 32 independent singletons and 48 independent pairs. Pair magnitudes have the law (|x+y|,|x−y|) for two such digits x,y. Swapping sides of a pair does not affect the polynomial below.

To square F take two supports. A site has four membership patterns with factors g=(1,z,conj(z),|z|²) and degrees e=(0,1,1,2). Form the two nonnegative polynomials

    S(u) = Σᵢ |E gᵢ(|x|)| u^eᵢ,
    D(u) = Σᵢ,ₖ |E [gᵢ(|x+y|) gₖ(|x−y|)]| u^(eᵢ+eₖ).

Take absolute values **after** the grid expectation within each independent group. Then extend the nonnegative sum to all support pairs of combined size 62. For every u>0,

    E |F|² ≤ S(u)³² D(u)⁴⁸ / (2¹⁹⁶ u⁶²).

The normalization is still the square of the prefix cardinality. This argument never replaces the actual support distribution by a full uniform shell at equal density.

[spectrum.py](spectrum.py) checks the inequality at positive rational u separately for every frequency and tilt, using the cosine intervals of [certificate.py](certificate.py). Each complex component of z is rounded with error ≤10⁻⁹. Both true and rounded complex magnitudes are at most 1.27. Replacing up to four factors in a product has error ≤4·1.27³·√2·10⁻⁹ <24·10⁻⁹ by telescoping. This is charged after averaging each pattern, including repeated appearances of one site. The integer radius test uses u=v/20. The residual denominator is 20^(32·2+48·4−62).

## Using the moment without assuming a new distribution

For one column, let R be the average over the 128 rotations and M frequencies of the product of |F| for its n image cells, with the terms at signed frequencies of absolute value below 40 replaced by zero. Define R separately for each q. Under the independent completed grid the n cells in one column use distinct images. Jensen gives E R² ≤2^(−55n) by the preceding moment, without assuming independent rotations or frequencies.

Return to the original fiber. Keep a maximal set of independent scalar readings and complete the omitted d with independent dummy readings in the calculation. Their joint law costs at most ρ=(2³²/(2³²−99))^(128n) relative to the uniform 32-bit grid by [the digit comparison](../images.md). Each of the d omitted field words contributes just **one** digit to this column. If the event R>2⁻²⁰ holds for the true dependent values, it holds for at least one of the 16ᵈ replacements of those digits. The completed grid chooses one of these with probability at least 16⁻ᵈ conditional on the retained words. Therefore

    Pr[R>2⁻²⁰] ≤ ρ · 2^(4d+40−55n).

There are 512·67<2¹⁶ tests. The two stated deficiency bounds give the claimed total loss. The choice of the independent set uses only earlier observations.

## Fourier inversion

At signed frequencies of absolute value below 40, [enhanced.py](enhanced.py) applies the existing power-mean, pair and rotation inequalities directly with the unpadded kernel. At the other frequencies |1/(1−q exp(iθ))|≤5, checked by the cosine interval at j=40. For each non-image row bound |F| by the support average of the product of y=max(1,|z|). Include the same upper factors for the n image rows since these factors are at least one. Apply the cylinder bound of [the original calculation](review.md#sharpened-power-mean-for-the-other-frequencies) before rotation averaging. With p=31/126, B₀=(q⁻¹⁶+q¹⁶)/2−1 and E≥Vⱼ this bounds their product by

    K exp(p B₀ E/256).

Indeed y(a)^r−1≤r B₀ a²/256 and the total rotated weight is at most p times the unweighted sum. The exact K used by the script includes the twelfth power. Multiplying by R and summing the upper frequencies for each one-sided threshold t costs at most

    65536 qᵗ · 5 · 2⁻²⁰ · K exp(p B₀ E/256).

The two thresholds are 496 and 529. Each low-frequency comparison for a fixed magnitude is convex in the energy cap as in review.md. The additional exponential is also convex. Interpolate upwards on each interval with a common pair of tilts and take the minimum with the earlier unconditional table. The table also uses the deterministic zero region from Cauchy–Schwarz and the cap 512 for an entire column, which alone makes the final average at least one. The calculations check all tilts used, including the final interpolation knot.

## Consequences before seeing T₂

Apply [the group calculation](tiles.md) with the new price, 1/128-bit rounding, the individual rank tests above and the indicated additional group projection test. For a group of g consecutive columns let D be its total scalar rank deficiency on the joint images, always evaluated on the same pre-T₂ kernel. The group calculation adds 128D to each of its g column energies. D can exceed an individual d. A high-frequency failure is paid once outside the group calculation. No new conditional independence is claimed after discarding it.

| g | At most this many T₂ polynomials at once | Tilt | Budget for 128ΣUⱼ | Sufficient zⱼ cap if D=0 |
|---:|---:|---:|---:|---:|
| 8 | 5 | 40 | 1,359,872 | uses actual opening |
| 32 | 20 | 21 | 1,042,841 | 20,550 |
| 64 | 40 | 14 | 745,062 | 21,500 |
| 128 | 80 | 10 | 564,224 | 22,150 |
| 512 | 300 | 6 | 364,697 | 22,850 |

The last four tests pay **the maximum for every opening** and need no opening distribution. The zⱼ are the six response-cell energies from [tiles.md](tiles.md), summed by column. Larger individual zⱼ can pass a total budget. A group of at most 300 images has density factor <1.001. For any earlier observation passing a test the probability that Q₃>.975 is at most

    1.001 (2⁻¹⁴⁸ + 512·2⁻¹⁶⁰ + 2⁻¹⁴⁶) < 2⁻¹⁴⁵.

Including the original 4,096 attempts leaves a joint L3 exhaustion cost below 2⁻¹⁴⁴ on the qualifying observations. Choose a passing test before the images are exposed. No multiplicity factor is necessary. How often one passes remains a separate question.

Run `python3 -B spectrum.py`, `python3 -B enhanced.py` and `python3 -B spectral_test.py` with assertions on. The last checks every budget and replays the 96 recorded energy profiles. Its reported losses change the energy allowance only. They do not measure actual rank. For instance, at g=64 and D=12 the maximum bills in the two batches are 696,123 and 701,175. The individual d tests on each set of four or five images would still have to be checked separately.
