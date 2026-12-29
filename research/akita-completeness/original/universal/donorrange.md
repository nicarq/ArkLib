# Charging the range of donor occupancies

This supplies the phase totals in [dependentfour](dependentfour.md) for the original fourth-fold estimate with no independence of T from (P₀,D). Use the five prospective L2 masks, with exactly the exclusions of [covtab](../terminal/covtab.md). Run [donorrange.py](donorrange.py) after that check and [renyiphase](renyiphase.md). There are no extra exclusions here.

Let nᵢ count the taps landing on the singleton intervals for site i, G=.993612, and use bᵢ,A,S,K in renyiphase at the periodic slope magnitude, even in the pure or mixed moment, as upper bounds. The first harmonic at these fixed masks has total coefficient across the 1024 columns bounded by

    K_d=2048·2.388 Σᵢ bᵢ G^(310−nᵢ) ≤ K.

The normalized bᵢ-weighted average occupancy is at most m=155 S/A in [38.75,39]. Indeed each of the 155 taps contributes a shifted singleton set. For any bounds l≤nᵢ≤h with 0≤l≤38 and 39≤h≤130 let f(l,h,x) denote the line joining the endpoint values of G^(310−x) on this interval, evaluated at x. It has positive slope and bounds that exponential from above there. The checker verifies K≥2048·2.388 A f(0,130,m), so the ratio K_d/K is at most

    f(l,h,m)/f(0,130,m).

This ratio of affine expressions has its maximum on the stated interval for m at one of its endpoints.

At each position the law of nᵢ is bounded as a measure by the convolution of five counts binom(32,j)binom(96,31−j), divided by 2⁴⁹⁰. This uses a superset of the permitted supports. There are just 64 different positions by periodicity. Thus for each ratio bound rounded up to thousandths one can charge the event of exceeding it by 64 times the two tails outside [l,h]. Use the least applicable price at each threshold. On the good submeasure the ratio is at most one. With d=.935 the resulting estimate is

    E 1_good exp(1400 (K_d/K−d)₊) ≤ exp(.08).

Indeed each interval (j/1000,(j+1)/1000] above d can be charged by the survival bound at j/1000 times its upper exponential value. The unit term outside these charges covers the remaining mass.

At fixed masks reduce the actual first harmonic sum proportionally if necessary to total dK. Its difference from the original is bounded above in the exponent by (K_d−dK)₊. This is a bound pointwise before averaging any undischarged mask or earlier reading. Use the reduced harmonics throughout, padding to the required rT*≥dK with opposite phases at individual sites as in [slopeprice](slopeprice.md). No site mass exceeds .026 of this total, checked with G¹⁸⁰. The probabilities of sites and extra phase choices depend only on the fixed donor tuple and slopes, and the signs are still fair in each cosine expansion.

Reserve δ=K/1400 weight for this extra exponential. Its weighted log price is at most .08δ. More precisely use the following allocations, with w the donor-grid weight, z the coefficient of renyiphase and t₀=6 unless specified otherwise.

* In [freepoint](freepoint.md), integrate the donor masks with their variance, excess, and linear exponential as before normalizing for the phase split. Use Hölder weights wz/t₀,δ,1−wz/t₀−δ on the random covariance, extra exponential and linear term. Thus the log bound on the donor linear part is now 5t‖m‖²/(1−wz/t₀−δ). Here t=.2625 λ²/2 uses the raw slope magnitude. The resulting normalized donor law uses no earlier data.
* In [maskshare](maskshare.md), put the excess with the random covariance on the phases. Integrate this part with Hölder weights wz/(t₀r),δ/r and a/r on the donor law, where a=r−wz/t₀−δ. The third part is the normalized donor linear density there using a instead of U_d. Its integral at power r/a is at most one. Both this density and the other two factors are independent of the bin. The phase bound at fixed donor tuple may be used before these three mask prices.

Only at raw magnitude 2 and periodic magnitude 3.2 take t₀=8 in this second allocation. By the ordered-pair bounds of covtab and the same Jensen argument as in renyiphase, the covariance log price increases by at most (.580−.511)wz. All allocations and positivity tests appear in [dependentfour.py](dependentfour.py).
