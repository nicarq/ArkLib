# Two more slopes in the weak-lift L4 estimate

Use the same experiment, scalar χ, exclusions and two log moments L₀,L₁ of [linearcombo.md](linearcombo.md), with the seven image lists and the ordinary endpoint under the weak lift. With no restriction on F, either sign of the indicated slope is allowed. The V tilt remains at its separate price.

| abs(λ) | L₀ | (L₀+L₁)/2 | Image weight on the second branch |
|---:|---:|---:|---:|
| 1.8 | 14.16 | 15.36 | .06 |
| 2 | 16.55 | 18.85 | .04 |

Run [slopeprice.py](slopeprice.py) after [activity.md](activity.md) and [projectedmean.md](projectedmean.md) with their dependencies. This is a scalar bound. It does not establish a probability for the remaining exterior moment or for a root lift.

## Calculation

Keep the order of integration and bin exclusions of activity.md. The low, image and high weights w,u,h have sum one. Take w=.42 on branch zero and .38 on branch one, with u=0 on branch zero and as in the table on branch one. As in [payphase.md](payphase.md) move part of the raw linear term on the five whole donors to the low side, here with δ=.30 fixed over all bins. Use K and the variance estimate of [renyiphase.md](renyiphase.md) at the given slope. Put

    T=135 on branch one at abs(λ)=2,
    T=K(1.5)/.20 otherwise,
    r=⌈1000 K/T⌉/1000,     v=1−u−r.

In the phase expansion pad the first harmonics to total weight rT using opposite phases as there. The site cap .026 was checked already at total K≤rT. The method applies to either sign and the new w since the resulting variance tilt is below six. Use the old phase tables at the original T. At T=135 use profile() of sixphase.py again with this larger T. All kernels and cancellation probabilities are unchanged. In particular the polynomial tilt trials still require the singleton coefficients to be at most one. The V comparison error for the expanded sum is at most exp(135)·2⁻¹³⁰⁰, which still fits the .071 fee with the same density terms. Use the three classes with weights 22,21,21 as before. For the new table, raised() minimizes over a finite set of supporting slopes with 22u₀≥21u₁ in the count argument of activity.md. One can always discard the extra seven characteristics instead. This is done throughout the range n≤20.

In the high calculation choose the penalties O′,Z′,D′ and fraction f in hundredths using trials in the checker. The five successive ranges have upper endpoints 12,24,48,80,110. As in payphase.md these choices are made at the earlier data before any late Y grid or prospective L2 mask. Their bin dependence disappears on the low side after discarding unused characteristics. Keep the old determinant cost and the activity savings, with two changes in the projection fees.

* Use the earlier Z₁ log cost price from projectedmean.md at the same tilt tz/(1−f) and the same count n.
* In the 67-opening cost replace the coefficient .001446·224 by .29376 using the diagonal inequality there. This is the same weighted sum of opening rates. Leave the 43 screened openings unchanged.

Sum the five positive range bounds before taking v times the logarithm. The external multipliers and trial choices use the true activity, capped from below at 20. In particular a lookup in the next larger trial row selects only the four optimization parameters for each range. The checker enforces both bounds at each n without a union charge.

## Signed comparison and matrix application

Retain the common cutoff |2χ|≤116. By the same first-branch estimate with both low energy coefficients removed, padded to the same T, and with nonnegative high majorant inserted, both one-sided costs for 2χ are below 16.55−1 after omitting the fixed and opening fees. Thus the excluded mass is below 2⁻¹⁴³. This cutoff also implies the cutoff at the other slope. The signed estimate in [clipb.md](clipb.md) applies with B=116 and response weight ≥.94. The cap remains below 2¹⁷⁹ and all corresponding error allowances of linearcombo.md remain valid. Only the new common cutoff need be used when including the 1.5 line of activity.md as well.

In the conditional test of [shellprice.md](../terminal/shellprice.md), with zero additional image score as in [leafplane.md](../terminal/leafplane.md), one may thus use either new line at the stated u. Subtract 7.03 from its averaged price for Δ, giving 8.33 or 11.82. Keep the actual absolute Z,V rates before the image split. As in [outerplane.md](../terminal/outerplane.md), a larger response weight only decreases the price after this split by convexity from zero. For the reinsertion of up to 174 products on the image branch the largest rate is now 2s/.04, with s=.096·54.25/10⁶. The loss bound of leafplane.md is below .00021 at this rate. The combined extra log still lies below .001. Use one fixed line with no fee or several lines with fees satisfying Σ exp(−fee)≤1. This last rule follows by the same positive partition and separate signed estimates as in outerplane.md.
