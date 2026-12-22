# A smaller comparison on the 140 known images

Keep the fixed law, the earlier 140 designations, split-weight convention, actual centered prices, all 191 weights and all 160 residual quotes from selection.md. In particular x_D, D, L20 and Δ82 are unchanged. Only the upper comparison used on the 140 known images changes. The resulting unconditional inequality is

    Pr[H3] ≤ .003877670 + L20 + Δ82 + ∫D.

The unpaid sum must be bounded separately. The **122330 ppb** margin is a sufficient joint cutoff. It is larger by 15671 ppb than the line in selection.md because of the changed analytic comparison.

## A common reserve

Use p,c,h,g,β₀,γ of residualrank/response.md. For each normalized centered deviation v write

    a(v) = p + (5v−4)(1−p) + 5cv
    b(v) = 1 + (269/40)(v−99/100).

Call A an offer at v if A ≥ max(0,a(v),b(v)) and

    (1−v)(A−p) ≥ cv   whenever v ≤ 4/5.

The latter inequality alone implies A ≥ a(v) on its domain since the difference after multiplication by 1−v is (4−5v)[(1−p)(1−v)−cv] ≥ 0.

These conditions persist under averaging v and A with the same nonnegative weights summing to one. For the only nonlinear condition, fix the resulting average x ≤ 4/5 and check the supporting inequality

    (1−x)²(A−p) ≥ c(v−x²).

For v ≤ 4/5 multiply by 1−v and apply the local reciprocal bound. The surplus is at least c(v−x)². For v ≥ 4/5 use A−p ≥ c(25v−16), since the difference at a(v) equals (5v−4)(1−p−4c). The remaining polynomial after dividing by c is

    (1−x)²(25v−16)−v+x²
       = 5(4/5−x)² + (v−4/5)[25(1−x)²−1] ≥ 0.

Average and divide by 1−x. This proves the condition at x.

Thus the aggregate offer at x_D pays for y−D of residualrank/response.md. For x_D ≤ 4/5 use (1−x_D)(y−p) ≤ c x_D + u/g. In the middle branch multiply by five and use y ≤ 1 to get y ≤ a(x_D)+5u/g. Above or at 99/100, b alone pays one. Capping the nonnegative weighted terms at one, and then their sum, preserves y ≤ A+D. The offers also satisfy ImageReserve.Covered, since a is increasing and a(4/5)=p+4c. Thus the same clipped sum controls the multiplier used for shifted tails. GridSupport.lean proves these statements for rational inputs before caps, using u/g as its final argument u. The inequalities are algebraic and extend with the same proof to real inputs.

## The original residual offers suffice

For each residual use the old uncapped quote divided by its weight. The proof in general/README.md gives the baseline L(v) = p+c(v+4v²/3) plus any tangent to H at s in [43/200,99/100] as a lower bound on this quote. Keep the full 7e′ correction. For v ≤ 4/5, use the reserve there at max(v,43/200). For 4/5 ≤ v ≤ 1 use the tangent at 15/16 and residualrank/Response.lean, middle_price, to pay a(v). The tangent to H at 99/100 has value 1.0081273562128125 and slope 6.7253729909625 there. Since L(v) ≥ p−3c/16 > .001, the intercept plus L even exceeds 1.0081273562128126, the threshold used in GridExisting.full. Together with nonnegativity this proves the b-line at every v. At v ≥ 1 the b-line also dominates the a-line. A known zero at v = 0 can use A = p. GridExisting.lean checks the implications and reduction.py checks the tangent and the exact margin.

## The known comparison

For a live known group use

    U(v) = p + c(v+v²+v³+2v⁴) + 2P(v)²,
    P(v) = (v²−1/100)(v+3/10)(v−7/20).

All v are permitted. The first part is nonnegative since

    v+v²+v³+2v⁴ + 2/7 = (7/8)(v+4/7)² + 2(v²+v/4)².

Through 1/2 the reciprocal condition holds from that first part because the excess after multiplying by 1−v and subtracting cv is cv⁴(1−2v). From 1/2 to 4/5 use P(v) ≥ .11v², so 2P(v)² ≥ v⁴/50 and c(2v−1) ≤ (1−v)/50. On the whole lower interval b(v) ≤ 0.

At v ≥ 4/5 the tangent to P at .9 gives P(v) ≥ 647v/250−4503/2500 ≥ 0. Subtraction factors as (v−.9)²(v²+7v/4+89/40). Twice the square of the tangent dominates both 5.013v−3.9815 and b(v) by nonpositive discriminants, and the first line is at least a(v) here. GridPolynomial.polynomial certifies the local inequalities, using ShiftedReserve.tail for the discriminants.

Apply this test separately on each of the 23 whole groups and each half of the eight split groups. The latter have both weight and centered contribution halved, so the normalized deviation is the same as a full weight applied to the deviation of the doubled half energy. Only the within-group digit grid is independent. The original nonzero fiber comparisons in halfrows/README.md and collective/README.md permit the nonnegative polynomial U before expansion. Multiply by the existing density q_f/(q_f−99·1280) and the earlier selection factor 1.000421 only after dropping unrelated restrictions. On structural zeros take p. The grid mean for every placement is at least p before density, checked in reduction.py. If an accidental zero plane on a nonzero comparison is assigned the inactive convention, pay one for the union. Each live half or whole plane has at least 64 uniform reference digits, hence the extra total is below 2^(−190) by the same density and selection. The calculation includes that allowance.

The arithmetic uses the full price grids of collective/mixture.py. Center by the original ceiling independently in each band. On the grid take signed rational moments through degree eight, convolve eight copies for a single image, and convolve the images in each whole group. Apply the coefficients of U only after these convolutions. The placement maximum is taken separately for each of the 31 weights. The looser total called simple in reference.py likewise uses separate maxima. Its 140-image component decreases from at most 1135809 to at most 1120138 ppb. The subtraction from the unrounded total and new ceiling are in reduction.log. No residual Fourier fee or offer was repriced in this calculation.

## Shifted test

For R(v) of selection.md and B = .003877670 + L20 + Δ82, GridSupport.covered, ImageReserve.clipped and ShiftedTail.reserve give

    ∫D ≤ γ S/g · [v(1+(B−p)/c) + 5d′ R(v)].

This uses the new aggregate offer, with one on exceptions. Its integral is at most B, conservatively retaining the retry power. The selected mass is at most one and c ≥ p. In ppb the following are sufficient bounds, conditional on the indicated upper bound on the image sum L20 + Δ82. These rows are no estimate of any unknown actual probability.

| Image sum | R(0) | R(.00001) | R(.00002) | R(.00003) | R(.00004) |
|---:|---:|---:|---:|---:|---:|
|0|9791|7728|5666|3603|1540|
|25000|7790|5719|3648|1577|—|
|50000|5789|3710|1631|—|—|
|75000|3788|1701|—|—|—|
|100000|1787|—|—|—|—|
