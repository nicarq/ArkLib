# Keeping the actual first compression at L5

**Which hypothesis does this eliminate?** Remove the requirement that the two reduced first compression products V₃ be jointly onto, including on a leaf where every setup cell they use has already been determined. The replacement test is on earlier linear readings. At fixed T₃, require the two outer products and two opening products to remain jointly onto while keeping the first 64 setup cells. The [prefix calculation](root64.md) and [sequential comparison](staged.md) weaken this test. They allow different signs to be held for each product, chosen before seeing either bit list. This leaves a conditional fifth-stage estimate. In particular a request can still fail F₃ or the earlier tests with probability one.

Fix the request and ordinary point before the [original coins](../Challenge.lean). Use the hypotheses in either row below, F₃, the stated replacement, d₄=0 and actual p₄≥1/200. On this intersection G,

    E[1{reach X₅, G} (1−p₅)⁴⁰⁹⁶] < .764 · 2⁻¹³³.

| Earlier law | Energy cost in units of 2⁻¹³³ | Range cost before the small transfer error |
|---|---:|---:|
| [Four marginal comparisons](separate4.md) | .335 | .304 |
| [Six occupied intervals](columns5.md), p₃≥1/40 | .463 | .300 |

These are separate sufficient estimates. No probability over requests or change to any mask, digit or transmitted bit enters either one. The argument is written, with the arithmetic checked by [seedprices](seedprices.py), [seedpower](seedpower.py) and [totaldegree](totaldegree.py). Use replay sections `last_bits` and `mask_differences` in the [original checker](../replay.py).

## Where the shared setup enters

Use the affine exposure of [images](../images.md) and the comparison order of [joint](joint.md). Start from the actual law and apply the T₄ comparison first on the later directions, without adding any earlier observations. Retain the actual L4 acceptance until using the corresponding positive majorants and geometric selection price 200. In the odd-column exception use the positive lower-tail test before any T₄ price. At this point all occurrences of the two first compression answers are through their negative bits in X₄. No estimate below conditions T₄ on an extra prefix.

At a leaf after T₃ put U=(U₀,…,U₆₃), the first 64 cells of the same setup in R=𝔽ₚ[X]/(X¹²⁸+1), p=2³²−99. Sample U from its actual conditional law. By the replacement test the outer and opening answers are independent uniform vectors of 256 field words each even with U fixed. Dominate their negative bits by two independent 8192-bit grids at total density η⁵¹², η=2³²/p. Apply this only to the positive integrand. In [Stock.compression](../StockFold.lean) each grid B gives the actual value

    W_U(B) = Σᵢ Uᵢ Bᵢ ∈ R,

where Bᵢ are the unpacked, signed bit cells. The two occurrences of U are identical. Neither W is presumed uniform. For the one-sign version of [root64](root64.md), compute that sign of each W by this formula and use independently uniform values on the other sign. The argument below then takes Fourier coefficients only in the computed sign, averaging over the uniform complement. The law used as reference in both versions is a pair of independently uniform R values independent of both bit grids.

The layout of [X₄](../StockFold.lean) is essential. On the first bit grid and the second, the raw L4 response columns affected by each piece are as follows. The four sets of columns are disjoint.

| Grid | Direct bit columns | Columns from W | Opening affected |
|---|---|---|---|
| 1, outer | 244–255, 0–51 | 116–147 | Direct bits enter rows 6 and 7, W enters row 7 |
| 2, opening | 52–115 | 148–179 | Both enter row 7 |

Each direct list covers every residue k modulo 64 once. The W lists cover k=52…63,0…19 and k=20…51 respectively. In a fixed prospective response all remaining entries of these columns are translations fixed before the two grids. Each raw column is linear in its own bit cell plus that translation.

## A bound taken before conditioning

For any fixed complex phase a(B) with modulus one define

    d_U(a)² = Σ_{ξ≠0} |E_B a(B) ξ(W_U(B))|².

Use all nontrivial additive characters of R, also for a one-sign test by enlargement. For U sampled **before any readings**, independently of a,

    E_U d_U(a)² ≤ (p¹²⁸−1)·2⁻⁸¹⁹² < 2⁻⁴⁰⁹⁶.

Indeed in the square take two independent bit lists. Unless equal they differ in a cell by a nonzero polynomial with coefficients −1,0,1. This is a unit by the [short-pair test](../universal/grouped.md). Thus the difference of products is uniform on the original setup and the character averages to zero. An equal pair costs 2⁻⁸¹⁹².

For any function g on W the absolute difference

    |E_B a(B)g(W_U(B)) − E_B a(B) E_W g(W)|

is at most d_U(a) times the uniform L² norm of g by Fourier inversion and Cauchy. Averaging a uniform complementary sign only decreases that norm. This comparison works even with g chosen after U. For a probability mixture of phases with weights independent of U, the square root of the weighted mean of d_U(a)² is at most 2^(−2048+b) outside mass 2^(−2b), by Markov. The same holds for continuous mixtures.

### When to exclude a prefix

The exceptional set is evaluated on the original unconditional prefix, the independent L4 proposal table and the independent L4 point. Use the union for every index, including indices the prover would never try. The following order is important since conditioning on a good prefix can spoil a full-rank comparison.

1. Presample the full L4 proposal table. Use the actual first success. Before imposing any prefix condition take the conditional expectation of the true event or the true retry price through T₄ on each original fiber. At this step d₄=0 permits the usual uniform integral. On a failing rank the original restricted event contributes zero. Retain the upper bound one, even if a positive majorant is larger. The odd-column exception needs no T₄ integration.
2. If using just one sign of the prefix, condition on both earlier bit answers and the two retained sign outputs of the compression. By [root64](root64.md) integrate the complementary sign uniformly on its good rank event. Keep the upper bound one on this conditional average, with zero on an excluded earlier record. The choice of the comparison is fixed before these bit answers. In particular this calculation has not conditioned on an observed first-success index, which can depend on the sign just integrated.
3. View the resulting bounded function of the retained record again on the original sample space. Its integral is unchanged by conditional expectation. In the one-sign case the retained compression outputs are exactly the functions of that sign of the actual U and the bit lists. Split the integral here according to the good-prefix event. Its bad part costs at most the original bad-prefix probability, since the integrand is bounded by one. No equality identifying the old event *on the good subset* is used.
4. On the remaining part release the cap of one and apply the positive majorants. Keep only the good-prefix test for the current candidate in the sum over first success. Dropping the tests on other indices allows the original geometric sum with price 200. The resulting estimate uniform in the other translations allows U to be integrated out before applying the T₃ comparison.

## Transfer of an exponential test

For a raw column with tilt t use the exponential of its weighted squared low residues modulo 64 divided by exp(224·341.5t). At scalar weight w, the normalized Fourier sum of absolute values is exp(w·682.5t). This follows from [the shifted nonnegative coefficients](joint.md) of the period-64 exponential at every t≥0. Thus the product of direct response factors on grid i has an absolute Fourier expansion of total mass at most

    Aᵢ = exp(224·682.5 Σ_{direct i} t).

Its weights are fixed by the tilts. Pulling each frequency back to the bit grid needs just the mask, since the translation contributes a constant phase. The normalized product gᵢ on its W columns is nonnegative and has supremum at most

    Bᵢ = exp(224·682.5 Σ_{W i} t).

Use gᵢ on ordinary uniform R, writing Gᵢ for its mean. Thus its L² norm is at most √Bᵢ (1+Gᵢ)/2. This saves half the logarithmic cost on the W columns at the expense of averaging two positive terms.

The two normalized opening exponentials affected by the grids are h₆,h₇. Expand them in prime-field characters **before** the three-branch Hölder step. Let C₆,C₇ be bounds on their absolute coefficient sums. Opening words are affine in all direct cells and all W bits after fixing the endpoint. At fixed frequencies their phases separate across the two grids. On each direct grid we obtain phases a(B) depending only on the mask, point and frequencies, times translation phases. On the W side the new phases have modulus one. Hence the same L² bound holds. This separation includes the first twelve cells of grid 1 in row 6.

Use weights proportional to the absolute Fourier coefficients, keeping uncombined frequencies if there are coincidences. For grid 1 mix over its own direct frequencies and both opening frequencies. For grid 2 use its own direct frequencies and just row 7. In the [sequential comparison](staged.md) also take a separate grid 2 mixture with its direct frequencies alone, for use after removing both opening rows. Any excess weight may be padded with a fixed phase. The mixtures use no data determined by the setup, provided all tilt choices are covered. For each grid on a good prefix write d=2^(−2048+b).

At each frequency expand the product of the two answers as a product of the two independent reference answers plus three errors. Bound them as follows.

* In the first error use the comparison on grid 1 and the reference on grid 2. Charge d A₁√B₁ C₆ C₇. Remove both openings and the direct factors of grid 1. Use the average of retaining and removing its W factors. Keep the ordinary grid 2 response factors by positivity.
* For an error on grid 2 only, row 6 can be left unexpanded since it does not use that grid. Charge d A₂√B₂ C₇ with the corresponding deletions, retaining row 6 on the independent reference for grid 1.
* For two errors use d² A₁√B₁ A₂√B₂ C₆ C₇. Cauchy on the common mixture of both direct frequency lists and both opening frequencies gives this product of the two root mean squares. The second marginal ignores row 6. There is no independence assertion about the two copies of U.

Each removed factor is replaced by one in normalized units. After restoring its normalization, the erased response cost is exp(224·341.5t). Every uniform translation bound used below is at least this large. The same check for the opening costs is given below. The remaining reference expressions have independent grids, after paying at most η²⁵⁶ on W. The density on the original B grids is paid just once. At this point no expression uses U separately, so integrate out its conditional distribution and use the original T₃ upper comparison with no prefix retained. This works as well when the choice between the ordinary full-rank proof, the one-sign comparison and the two-sign comparison was made on a T₃ leaf before the bit answers. Restore the ordinary principal integral once over their union.

## Energy

Use [the aggregate response comparison](../terminal/aggregate.md) with s in {40,60,74} millionths, t=s(1+(1+1/.12)/4096). For rows 6 and 7 dominate each opening word by the [middle envelope](../terminal/listgrid.md) g plus four. Normalize the row by exp(224s(ν+4)) where ν=1717.9375. Thus C₆,C₇≤exp(224·13000s) by the power series and submultiplicativity of the Fourier norm. Both single-error costs apart from d are below 2¹⁹³³ since

    224 (682.5·80t + 2·13000s) < 1933 log 2.

Here 80 counts 64 direct cells and half of 32. Set b=90. The sum of errors adds at most the factor 1+3·2⁻²⁴ after applying the positive bounds.

[seedpower.py](seedpower.py) recomputes the opening charges with this envelope and the same endpoint tests as [earlier](../terminal/earlier.md). It bounds the exponential moment for each smoothed word by averaging exp(t′(bin/16+4+1/16)) over the middle histogram of [listbins](../terminal/listbins.cpp), for the required word tilt t′. The bins round g down by less than 1/16. The series through degree 40 with one extra copy of its last term bounds the exponential since the argument is below six. The ordinary field image bound applies to rows 4 and 5. The three rows 4 through 6 use triple tilt and a cube root. Row 7 uses the original tilt. Each eight-word second-moment ratio in the Cauchy step is at most three with these upper prices. Thus the same .375 logarithmic charge suffices. The row normalizations for omitted opening factors fit in these prices as well.

With nominal first-four-row price 1,700,000, the extra log costs are bounded by 7.680, 11.587, 14.431 respectively. All charged response columns cover their omitted cost. For the direct Fourier bounds use the zero term, and for each fallback the checker verifies its normalized cost is at least one. At multiplier **4096** the three nested lists of tilts have exponents at least 64.04, 86.21, 95.26. Only after these checks apply the geometric multiplier by taking the following price for excess b=max(0,U₄−1700000),

    min(1, (200/4096) exp(−max(95.26−.000074b, 86.21−.000060b, 64.04−.000040b))).

The extra factor 1+3·2⁻²⁴ is paid separately. [seedpower.py](seedpower.py) replays both energy integrals of [separate4](separate4.py) with this price. Thus 200/4096 is used exactly once.

## Range

Use [the degree-60 comparison](totaldegree.md). Each monomial has interpolated tilts sₖ at columns k=0,…,63. The sum is at most .00132. Write iₖ for its orders, so sₖ≤.000022iₖ. For a given k the four raw response columns with that residue all use sₖ. An opening plane at k uses the same tilt. The affected opening factors have k=18,…,23. Normalize each plane by Φ(sₖ)³² Φ(2sₖ)⁹⁶ on the uniform low-digit alphabet, as in [joint](joint.md). These prices fit the opening bounds including on a removed factor by log convexity. In particular an interpolated tilt needs only its interpolated exponential when applying the comparison. Apply the earlier numerical interpolation to the independent law after the transfer. [seedprices](seedprices.py) checks the log prices of the response factors against 224·341.5t on all grid entries, which suffices under interpolation.

For the range use the true functions exp(u digitⱼ(y)²)/Φ(u) for j=0,2,4 and u=sₖ or 2sₖ. Their normalized period-64 coefficients after shifting the digit by 32 are nonnegative. The checker uses the cosine brackets of [l5](../terminal/l5.py), summing the exponential through degree 35 with a bound of twice its next term.

To convert a period-64 nonzero coefficient at r to an absolute Fourier sum on 𝔽ₚ, use [the repetition bound](../terminal/bias.md). For digit zero the multiplier is at most 1+15 min(1,(22/7)dist(99r/64,ℤ)). For j=2,4 put n=64ʲ, a=r/64, H=1+.694(6j−1). The multiplier is bounded by the sum at a and 1−a of

    sin(πa) (( (1+15 min(1,312a/n))/a + H + 15·6.1 )/3.14 + 2 + 8/n).

This applies to the absolute coefficient itself, with no factor for the square spectrum of the original derivation. Repetition multiplies each mode by the absolute normalized geometric sum on a run of length n. Split those modes into the two half-periods and sum the two reciprocal-sine bounds of bias. For the sine upper bound use the lesser angle times 22/7 in the positive Taylor bound through degree five, which is increasing up to 11/7. Include the constant coefficient separately with weight one.

The maximum log cost is computed by keeping, for each order i, all minimizing slopes for the layouts and classes, breaking ties by smaller slope. For the six special columns the checker adds the log norm of that plane plus

    224·682.5 (sₖ(1+½1{Wᵢ at k}) − 1.5·.000022iₖ).

For the second grid omit the first three planes. Maximize the sum under the order limit 60 by convolution of maxima, then restore 224·682.5·1.5·.00132. This covers the other 58 columns including the actual assignment of W cells. The log costs in base two are below 1841 and 1346 respectively, each below 1860. For b=160 each error again pays at most 2⁻²⁴ of the positive bound. This argument uses only 3 layouts, 4 classes and at most 141 ceilings. The number of even order vectors is at most binom(124,64) by stars and bars.

## Odd-column exception and accounting

Before the T₄ comparison [the odd-column argument](odd.py) uses exp(−.000002‖z‖²) on a complement of one or two bundles to test a lower tail. This needs no opening factor. For the direct bits its expansion is a probability mixture of linear phases, by the characteristic function of a centered real Gaussian with covariance .000004 I. The translated phase has modulus one. The complementary factors on W have supremum one. Use b=100 and keep the original independent integral without modifying the exponential. Each absolute error is at most 2^(−2048+100) before the lower-tail multiplier, at most exp(440)<2⁶³⁵. The total including both single errors, their product, field densities, the selection price and the bundle choices is below 2⁻¹⁷⁰.

The original probability of a bad prefix for any of the tests above is bounded by

    4096 [ 9·2⁻¹⁸⁰ + 3·3·4·141·binom(124,64)·2⁻³²⁰
           + 2(64+binom(64,2))·2⁻²⁰⁰ ] < 2⁻¹⁶⁰.

The mixture using all nonzero frequencies also bounds its restriction to either single field factor. No further factor is needed for the choice of sign. Counting energy, range and the odd-column exception separately costs at most three such prefix charges. The [prefix incidence charges](staged.md) are below 2⁻¹⁵⁵. Thus the sum, in units of 2⁻¹³³, is below

    (.463+.300)(1+3·2⁻²⁴) + 2⁻²² + 4·2⁻²⁷ < .764.

This removes a compression rank assumption from the conditional fifth field. It leaves the earlier comparisons, the necessary hypotheses on D₃ and the remaining combinations of outer products, F₃ and d₄=0 to be justified or replaced on the [unrestricted law](../unrestricted.md).
