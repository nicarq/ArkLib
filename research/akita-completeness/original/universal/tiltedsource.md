# A four-column exponential bound for the actual low planes

The low-energy factor in [fourdraw](fourdraw.md) admits a near-independent bound on the original fresh law. For a set of up to four columns from one of five classes, the strongest line below costs less than **11/8 times** the independent packed-digit value, including unequal slopes on the two column types. The bound uses a common exceptional set. It requires four specified late mask rows and four groups of earlier mask rows per class. It needs no assumption on native rank, independence of earlier products or independence from the residual energy.

For every input the tables also bound a tilted version of the actual four-column statistic, including the original eight classes. There is a separate fifteen-class guarantee at 937 or 992 occupied blocks without any prescribed early activity. **Removing the tilt on the remaining energies is open.** All comparisons below are written arguments with a [numerical checker](tiltedsource.py).

## The actual scores

Use [the fresh submeasure](outputlaw.md) with S the first three passage indicators. Fix the input, ordinary query and passing root proposal before the common setup. Subsequent averaging over the root proposal costs nothing. No passage probability is a denominator. Before L2 admission extend the low digit by [the integer periodic formula](weighted40.md).

Use Vⱼ, Pⱼ and uⱼ of [fourdraw](fourdraw.md), including the charge 224 for 80≤j<272. Write Iⱼ=1 for j<80 and 0 otherwise. At p=171j mod 512 set

    Lⱼ = Dₚ + Dₚ₊₅₁₂,    Yⱼ = Lⱼ − 9632,    Bⱼ = Vⱼ − Lⱼ − 4816 Iⱼ.

Here D is the weighted first-digit energy, with weights 1,2,2,2 repeated. In the 5904-cell energy vector e, Lⱼ=e[3p]+e[3p+1536]. Thus B includes the actual middle and high energies at their [different addresses](../columns.md), as well as the opening, matrix images and binary allowance. Put

    r = 10061/10000,    c = 5·2⁻⁴⁷⁰,    f = .41³⁴,
    xⱼ = max(.41, Pⱼ/uⱼ).

Call a column active for pricing if Pⱼ/uⱼ>.41. Use either of the following normalizations. The second is allowed on the five-class 4+4 line.

| Version | Wⱼ | Tⱼ |
|---|---|---|
| Raw | Yⱼ | Bⱼ |
| Adjusted | γⱼYⱼ + 243 Iⱼ | γⱼBⱼ + 4868 Iⱼ |

Here γⱼ=1−Iⱼ/8. The checker verifies, at the least energy in each bin of the two direct tables including saturation, that every active column satisfies

    xⱼ³⁴ ≤ c r^(9632+Wⱼ+Tⱼ).

For an inactive column the power is exactly f. In the adjusted type-10 case the exponent is 7(Vⱼ−4816)/8+6315. The check rounds that exponent down.

In each class g assign qⱼ=uⱼ/∑ᵢ∈g uᵢ. Let t range over ordered four-tuples of distinct columns of g, weighted by ∏ⱼ∈t qⱼ. Repeats pay zero. Let A(t) be the active columns in t, and k their number. Write Rₖ for the applicable table entry. Set

    d(t) = ∑ⱼ∈A(t) (Tⱼ − Rₖ),    d(t)=0 for k=0.
    D* = max(0, max over g,A of ∑ⱼ∈A (Tⱼ − R|A|)).

In D* take all nonempty subsets of at most four active columns of a class. In the eight-class table Rₖ can vary by column in the sum. On the good event G specified below, with a separate charge for its complement, the actual tilted integral satisfies

    E_fresh [1_S 1_G ∑g ∑t r^(−d(t)) ∏ⱼ∈t qⱼ xⱼ³⁴] ≤ (#classes) a,
    a = f⁴ + ∑ₖ₌₁⁴ binom(4,k) 2^(−hₖ),    h = (156,154,152,149).        (1)

In particular one can replace d(t) by its positive part, or by D*. No cap on B and no residual comparison is assumed in (1). The following bounds also pay for the whole complement of G. In units of 2⁻¹³⁶ they bound

    E_fresh [1_S 1{p₃<1/40} r^(−D*)]

by .015 for five classes and .014 for eight. With fifteen classes include an extra factor 2⁻⁶⁴ on histories with some xⱼ>4, giving .22. In each case the same number bounds the untilted mass of the bad-admission event on D*=0. Indeed on G the singleton caps force xⱼ≤4 on that event in the fifteen-class case. The target for the full fresh bad-admission event is .992·2⁻¹³⁶ by [Stock.fresh_exceptional](../DrawLaw.lean). The tilted bounds do not by themselves give that full-event estimate.

The no-premise line alone gains no extra bad histories on D*=0. There L≤28672 and R₁=21806 would force an active column to have V≤50478 or V≤55294, according to type. The tables give x<.591 in either case, so no class could have mean at least one. The sharper low bounds with source activity are the useful part of this comparison.

## Five classes, pairing both sides

Partition p=0,…,511 at 0,64,192,320,448,512. Use j=3p mod 512. The line is chosen per class before setup.

| Late + early | R₁ | R₂ | R₃ | R₄ |
|---|---:|---:|---:|---:|
| 4+4 | 39830 | 38865 | 38543 | 38409 |
| 4+2 or 2+4 | 39830 | 38865 | 38543 | 37785 |
| 2+2 | 39830 | 38865 | 37613 | 36338 |
| No premise | 21806 | 20840 | 20519 | 20386 |

In L2 row i=24,…,28 the two raw products have indices

    t=floor((1024i+p−15808)/128),    t+4.

They share a mask. Throughout one class t is constant at each i, lies between 68 and 104 and has phase gap 4·256≡1 mod 11 to its partner. Count a late row if each product's X₁ multiplier contains a whole active native packet. At N occupied native blocks each missing pair costs at least 22 distinct inactive blocks. In particular N≥981 gives four late rows, and N≥937 gives two.

For the earlier groups use rows where the same two addresses throughout the class are fixed T₁ multipliers of indices below 65. Rows 16 through 21 always have this geometry. A row with both multipliers nonzero is one group. Two rows having one nonzero multiplier each on opposite sides can also form one group. All groups use disjoint rows. A group contributes one nonzero fixed observation per side. These two observations need only have uniform individual marginals.

Use [threeanchors](threeanchors.md) for each selected late pair with each selected earlier group as its two retained fixed equations. On a common good submeasure each such marginal is dominated by two independent uniform late products times the original joint law of the two fixed observations. At most 5·4·4 choices suffice, for total loss below 2⁻¹⁶⁸. This is **one pair at a time**. The same choices apply to every subset of a class. A single earlier product is uniform by [marginal](marginal.md).

### The joint moment estimate

Fix k=1,…,4 distinct p in the class. Use multipliers gⱼ=1 on all, or gⱼ=γⱼ for the adjusted line. Write Z=∑ gⱼYⱼ. For each i=1,…,192 we need an upper bound on the signed i-th moment of Z on the good rank submeasure with L1 passage, before L2 admission.

Translate every low digit by eight. The scalar test 2(x−8)²−43 on residues 0,…,15 has nonnegative Fourier coefficients by [dyadic](dyadic.md). The translated i-th power for 2Z therefore has nonnegative spectrum, also at odd i. At fixed X₂ take absolute values of the independent L2 mask characteristics, discarding the unselected rows. Arithmetic-geometric mean separately on l late rows and e earlier groups leaves one late characteristic to power l and one group characteristic to power e. Both exponents are even. In an unmatched earlier group the characteristic is a product. Each retained factor is nonnegative after powering.

Now drop passage and use the indicated two-product marginal. On the nonnegative Fourier sum one can replace both late products by independent 32-bit grids at cost ρ⁴⁰⁹⁶, ρ=2³²/(2³²−99). Expand each power by a sum of the corresponding number of independent masks. Fourier inversion gives the translated moment of the auxiliary response. The late mask sum is shared by the two late grids. In the earlier group the mask sums on the two sides are either identical or independent, both with the indicated marginal.

For a valuation bin starting at v in [dyadic](dyadic.md), denote by Hᵢ(v) the moment of the translated sum on one side of k cells, each with weight gⱼ and scalar test as above, on that bin's independent subgroups. Write Jᵢ(v) for the same moment on both sides, with 2k cells. Use

    Aᵢ(v)=Hᵢ(v) for even i,
    Aᵢ(v)=sqrt(Hᵢ₋₁(v) Hᵢ₊₁(v)) for odd i.

For the late valuation in bin v, the upper bound Jᵢ(v) holds with either earlier contribution fixed. The grid images contain the subgroups by [valuation](valuation.md), and the nonnegative spectrum discards arbitrary shifts. For the other bound fix the late products and all mask sums. Separate the two sides by |a+b|ⁱ≤2ⁱ⁻¹(|a|ⁱ+|b|ⁱ). Each term now needs only one earlier observation. Its grid conversion costs ρ²⁰⁴⁸ on this nonnegative test. For an earlier mask sum in bin w the moment on this side costs at most Aᵢ(w), using Cauchy on the neighboring even powers when i is odd. No odd absolute moment is compared by Fourier positivity.

Put Pₘ(v)=2^(−cost(m,v)) from dyadic.py, bounding the entire upper valuation tail of a sum of m masks. At m=0 use unit mass only in the last bin 384, the zero subgroup. By min(a,b+c)≤min(a,b)+min(a,c), a valid upper moment is

    1.001 · 2^(−i) ∑ᵥ Pₗ(v) min(Jᵢ(v),
        2 ∑w Pₑ(w) min(Jᵢ(v), 2ⁱ⁻¹ Aᵢ(w))).

This uses only the two earlier marginal costs. The density bound ρ⁶¹⁴⁴<1.001 covers both comparisons. The checker convolves moments with weights 8 and 7 before dividing by 8ⁱ when using unequal slopes.

### Exponentiating on a common good event

In addition to the common rank tests, require ∑Yⱼ≤Cₖ on every unweighted subset of size k in every class. For 4+4 the caps are 9101,13803,18251,22393. For each grade the checker verifies an even-order Markov bound of 2^(−bₖ) at Cₖ+1 with

    b = (157,161,165,168).

Charge ∑g ∑ₖ binom(|g|,k) 2^(−bₖ) once. On the no-premise line simply take Cₖ=19040k deterministically. A weighted subset with m type-10 columns has Z≤(7Cₖ+Cₖ₋ₘ)/8, using C₀=0. These caps and rank tests define G. No good-event indicator is inserted inside a signed Fourier comparison.

Let t=log r and p_d(x)=∑ᵢ₌₀ᵈ xⁱ/i! with d even. This polynomial is nonnegative everywhere and bounds exp(x) above for x≤0. For a chosen z≥0 and tz<d+1 put

    K = 1 + ((tz)ᵈ/d!)/p_d(tz) · tz/(d+1−tz).

The tail series gives exp(x)≤K p_d(x) on 0≤x≤tz, since the proportion of the degree-d term increases there. For Z>z the polynomial is increasing. Hence for any upper cap C,

    1{Z≤C} r^Z ≤ K p_d(tZ) + (r^min(Z,C)−r^z)₊.

Apply the polynomial on the full rank-good submeasure, dropping the additional caps and passage indicators using nonnegativity. Use the signed upper moments above. All resulting bounds are nonnegative so one can replace t by .0060815 in K and in the coefficient sum. For the remaining layers in (z,C], group the increasing exponential increments in intervals of at most 16 integer levels. Multiply each interval's total increase by the best chosen even-moment bound at the first possible value. For weighted Z the first positive step is 1/8. All these comparisons use integer or rational upper bounds. Floating point only chooses a trial power or prints diagnostics.

For 4+4 the pairs (d,z) are (108,7300),(130,10900),(122,12500),(106,13100). The resulting common bounds Mₖ for E[1_S 1_G r^(∑ Wⱼ)] in either normalization have base-two logarithms below

    8.911, 17.819, 26.728, 35.694.

The adjusted calculation includes r^(243m) before taking the maximum. The raw no-premise line uses Lⱼ≤28672. For each line the check is

    f^(4−k) cᵏ r^(k(9632+Rₖ)) Mₖ ≤ 2^(−hₖ).                       (2)

To prove (1), split each tuple by its actual active subset. The exponential tilt cancels T on this subset. Bound the resulting nonnegative low test by dropping the subset-selection indicator. Apply (2), then sum over the subsets and tuples. Within one class the weight of the distinct tuples is at most one.

## The original eight classes

Use j modulo eight exactly as in fourdraw. The p belonging to one tuple can lie in different T₁ cohorts. Apply the paired estimate only to **one column** and use Hölder across the k active columns at power k. No joint grid for those different cohorts is used. The rows for individual columns are chosen once on the five parts above.

| Late + early | R₁ | R₂ | R₃ | R₄ |
|---|---:|---:|---:|---:|
| 4+4 | 39453 | 37526 | 36046 | 34746 |
| 4+2 or 2+4 | 39453 | 37526 | 35988 | 34495 |
| 2+2 | 39453 | 37526 | 35308 | 33752 |
| 4+0 | 39453 | 33431 | 30226 | 28647 |
| 0+4 | 38322 | 32377 | 29183 | 27607 |
| 2+0 | 36421 | 28172 | 25411 | 24057 |
| No premise | 21806 | 20840 | 20519 | 20386 |

Here G includes the paired rank tests and a one-column cap at cost 2⁻¹⁵³ each, or the deterministic limit. Integrate the even-moment layers from zero to that cap with multiplier k in the exponent. This gives Mₖ,ⱼ for the k-fold power on column j. The checker verifies (2) individually with Mₖ,ⱼ and Rₖ,ⱼ. Multiplying the k bounds to power 1/k suffices for (1). For 0+4 only the earlier term of the proof is needed.

## Fifteen classes without requiring early T₁ activity

Split each of the five p intervals further by floor(p/16) mod 3. Apply one of these grades to each class. Choose the grade separately on the two sides p and p+512 and use the smaller budget at each k. The 992 and 937 statements do not use any t<65 multiplier.

| Sources | R₁ | R₂ | R₃ | R₄ |
|---|---:|---:|---:|---:|
| Four late, two earlier fixed | 38208 | 37473 | 37232 | 37138 |
| Four late, m=20, valid at N≥992 | 38208 | 37473 | 37232 | 37132 |
| Four late | 38208 | 37473 | 36081 | 34927 |
| Three late, m=20 | 38208 | 37473 | 36594 | 35542 |
| Two late, m=22 | 38208 | 37473 | 36066 | 34912 |
| Two late, m=20 | 38208 | 37473 | 35821 | 34681 |
| Two late | 33478 | 28116 | 25374 | 24030 |
| No premise | 21806 | 20840 | 20519 | 20386 |
| Common at N≥937 | 38208 | 37473 | 36066 | 34912 |

For four late rows, choose two disjoint pairs of T₁ indices from the same side's cohort. They need whole active packets. Use |abcd|≤(a²b²+c²d²)/2 on their four characteristics. If using an extra observation, require both pairs to have phase distance at most three and use threeanchors. Otherwise [dualpair](dualpair.md) suffices for any of the distinct phases in the cohort. Two earlier fixed rows means two nonzero T₁ rows of indices below 65 in this cohort. Use the mean of their squared characteristics to retain only one fixed observation at a time. The three or two late versions use the arithmetic-geometric mean of single rows to the third or second power.

In the m versions keep two of the four L2 mask rows reading low L1 digits as in [blocklow](blocklow.md). In each such row require m L1 masks where the w≤3 consecutive slots for this class come from one active native packet, possibly a different packet for each mask. This is the [spacedlow](spacedlow.md) geometry. Take the arithmetic mean of the two squared L2 characteristics. For the L1 masks use the mean of the m-th powers, retaining only one fixed native equation per term. The retained late pair and this fixed equation admit the comparison above. A single late product with a fixed native observation uses blocklow. At most 30·2·2·22 pair-observation lists are used in any selection. Their joint exclusion and the single-product tests cost less than 2⁻¹⁶⁴.

For one side and k chosen columns, use even moments of ∑(2D−9632). At a frequency tuple put j=max(0,416−min valuation), as in blocklow. The four-late calculation costs P₂(j)² before density. With two earlier fixed rows use P₂(j)³. For three late use sqrt(P₂(j)P₄(j)) by Cauchy, for two use P₂(j). The m versions multiply the corresponding factor by

    min(1, 2⁴⁸ max(lazy(m/2),Pₘ(256)) + Pₘ(128)P₂(j−256) + P₂(j−128)).

Indeed drop L1 passage on the even L2 powers. After expanding the earlier power, the pullback of order 16 or 8 uses one highest-order lane in one column, with at most 48 top digits in that lane over all three columns. The other cases give the last two terms by the divisibility tests of blocklow. The direct factors at fixed setup precede all L1 masks, exactly as required for this step. The density with both late grids and one earlier grid is below 1.001.

Use the same bins as dyadic, now for j. The mass of the translated Fourier coefficients on j up to the end of a bin is at most the moment on that bin's subgroups. This follows by averaging over the annihilator, then shrinking it to the specified subgroups. Bound each bin by this cumulative mass times its price at the left endpoint. The checker sums these upper bounds. The even-order Markov estimates give side caps with failure 2^(−bₖ) per side and subset. If ∑Y exceeds a level then one side's sum of 2D−9632 exceeds it. Use twice the single-side bound in the exponential layers. G charges the two side exclusions and all these caps. Cap R₁ also by 62150−9632 minus the singleton side cap, so that on G a violation xⱼ>4 forces positive singleton excess.

For the occupancy count each cohort has at least five candidate late products. If h of the 44 late products lack whole active packets, write a=1 if row 65 is among them and a=0 otherwise. Their disjoint packet sets consume at least 22h−11a inactive native blocks. Row 65 belongs to a six-product cohort, so each cohort has at least 5−h+a survivors. For each of the four low L1 rows there are 48−4w≥36 candidate packets. These four packet lists are disjoint. Each lost late row can remove at most one candidate from any list. Thus at least two low rows have

    36−h−floor((1024−N−22h+11a)/3)

or more active candidates. With N≥992 at most one late product is lost and each cohort still has two disjoint pairs with phase distance at most three, checked by enumeration. With N≥937 every side has four late, three late with m≥20, or two late with m≥22. If the two sides require different grades, take the maximum of their moment costs **after** integrating each side's tail. Indeed for the two sums A and B of 2D−9632 the exponential r^((A+B)/2) is at most (r^A+r^B)/2 by convexity. On G give each side its own cap and stop its own tail at that cap. Its single-side bound uses multiplier one in the layers, covered by the checker with multiplier two. The common R entries are the minima of the applicable rows.

## Converting to bad-admission mass

By the [rotation bound](../l3/rotation.md), p₃<1/40 implies ∑Pⱼ>499.2=∑uⱼ. Some class therefore has weighted mean of x at least one. For the eight classes use the .17 lower bound of fourdraw. For the other two partitions the following variant gives .326 for five, and .015 for fifteen when every x≤4.

Use the original weights on a remaining set of mass at least wₖ=1−(4−k)δ, with current mean at least m∈[0,1]. Write F₀=1. For k draws the ordered, distinct weighted sum of products of x³⁴ is at least Fₖ m^(34k). For five classes the individual weights lie in [.006,.024]. Use δ=.024 and t=1.19. For fifteen take k≤3 for general m and k=4 only for m=1. The interval is [.014,.077]. Use δ=.077 and t=1.20.

For m>0 put h=δ/(wₖ−δ). If all x<t m, removing any location leaves mean at least m(1−h(t−1)). By convexity on the first draw one can take

    Fₖ = wₖ Fₖ₋₁ (1−h(t−1))^(34(k−1)).

Otherwise take a location with y=x/m≥t. The remaining mean is at least m·max(.41,1−h(y−1)). The product y max(.41,1−h(y−1))^(k−1) is at least 1.17 for five, 1.14 for fifteen. Check the endpoints up to the floor transition by log concavity, then use monotonicity. In the fifteen-class k=4 case the starting m is one so stop at y=4. The minimum individual weight times this lower bound to power 34 exceeds one, proving the same recurrence. The case m=0 is immediate at positive k. The script checks the endpoints, weight intervals and F₄.

On the bad event multiply this sample lower bound by r^(−D*) and use (1). Charge G's complement by mass alone. For fifteen classes and some xⱼ>4 the singleton excess is covered by D*. By (2) for k=1,

    E[1_S 1_G 1{some xⱼ>4} r^(−D*) 2⁻⁶⁴]
        ≤ 512 · 2^(−156−68−64) / f³.

The rounded total charges in units of 2⁻¹³⁶ are below .014120, .013780, .212276 for five, eight and fifteen respectively. These are alternative estimates. The choice can be made before setup using the fixed input and passing root proposal.

## Reference size and remaining loss

For scale, use the independent packed planes of [orderprice](orderprice.md) with the high and binary charge fixed at 1024. No such high cap or independence is used above. Let n=9+I, γ=1−I/8,

    Aγ(a) = ∑_{d=−8}⁷ r^(aγd²)/16,    Hγ = Aγ(1)³² Aγ(2)⁹⁶.
    Uₙ = E_ref r^W = Hγ² r^(−9632γ+243 I),
    Jₙ = E_ref r^T = Hγ^(n−2) r^(γ(1024−4816 I)+4868 I).

For 1≤k≤4 the adjusted 4+4 estimate gives Mₖ < (11/8) min(U₉,U₁₀)ᵏ. In particular this also bounds the loss relative to a mixed column set. The two reference log₂ values for Jₙ/r^38409 are approximately −1.3900 and −.7759.

Let z be the sum of the five-class rank and cap charges before the sample lower bound. Put room=.326(.992·2⁻¹³⁶−z). For a class g let a bar denote the mixture at its actual q weights. Ignoring collisions for the upper comparison, the checker gives

    ∑g (f + c r^9632 mean_g(Uₙ Jₙ))⁴ < room / 15800,
    ∑g ∑ₖ binom(4,k) f^(4−k) (c r^9632 mean_g(Jₙ))ᵏ Mₖ < room / 12000.

The second sum uses k=0,…,4 and M₀=1. These give about **13.96 bits** with fully independent digits and **13.57 bits** after using the proved low bounds but leaving residuals at their reference values. For the actual law the residual integral is weighted by the low exponential. For a size-k set it is the integral of r^(∑T) against the submeasure 1_S 1_G r^(∑W) dP / Mₖ of mass at most one. Comparison of this integral with ∏Jₙ has not been proved.

Even under independent planes the raw constant singleton test fails somewhere with probability between .000707 and .000708 for R₁=39830, .003453 and .003454 for 39453, and .273634 and .273635 for 38208. These are lower bounds for failure of the respective full constant profiles in that model. The checker uses the exact packed-plane count recurrence and independence of the 432 and 80 respective columns. Charging all constant-profile failures by their probability would lose the required scale even in this model.

## Replay

Run `python3 -B tiltedsource.py` after the direct rotation, threeanchors, dyadic, blocklow, spacedlow and orderprice checks. From elsewhere put this directory on PYTHONPATH. The optional argument is the v1 [setscharge](setscharge.md) JSONL with its companion files. The [lowcharge](lowcharge.md) driver diagnostic certifies the occupied count and earlier activity for these particular records.

The table counts records violating each **raw** limit on the worst class top-k average, then records passing all four. The two N=1024 five-class rows show both normalizations.

| N | Classes and grade | k=1 | k=2 | k=3 | k=4 | Pass |
|---:|---|---:|---:|---:|---:|---:|
| 0 | Eight, no premise | 0 | 0 | 0 | 0 | 14/14 |
| 1024 | Five, 4+4 | 0 | 0 | 0 | 0 | 128/128 |
| 1024 | Five, 4+4 adjusted | 0 | 0 | 0 | 0 | 128/128 |
| 1024 | Eight, 4+4 | 0 | 5 | 128 | 128 | 0/128 |
| 1024 | Fifteen, N≥992 | 5 | 4 | 0 | 0 | 121/128 |
| 1024 | Fifteen, N≥937 | 5 | 4 | 128 | 128 | 0/128 |

For five classes on the 128 occupied records, the raw worst-class averages have nearest-rank medians 37345, 37021, 36830⅓, 36698. The 95th percentiles are 38142, 37451½, 37210, 37027. Maxima are 38402, 37695, 37385⅔, 37148. Among all 142 records only two column occurrences have P/u>.41. Restricting the cuts to active subsets makes every applicable line pass every record. The records influenced the tests. They do not estimate the remaining fresh-law tail.
