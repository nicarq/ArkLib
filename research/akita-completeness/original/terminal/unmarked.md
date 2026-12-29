# Removing all marked and unshifted matrix tests at L4

In both the rare and moderate rows of [unrestricted.md](../unrestricted.md), delete **all** the marked trace-square and compression tests of [actualprice.md](actualprice.md). Delete also **every** test on the unshifted matrix, including in the tail above 26,500,000. Keep only the two shifted profiles of unmarked tests on the actual matrix, before the prospective tuple. This applies to every fixed request and ordinary query with the same weak lift, earlier comparisons and exclusions, 126 substitutions and p₃≥1/40 as in that note. Both alternatives of [lastcolumn.md](lastcolumn.md) are covered. On this measure the joint masses for p₄<1/200 and 1/200≤p₄<1/40 are bounded by exp(−90.35) and exp(−75.50) respectively. These suffice for the two single comparisons. We do not claim the optional doubling allowance of actualprice.md. Neither the weak lift nor failure of the unmarked tests is priced here.

Use the original grade-eight detector schedules of profiles 0 and 1, including the two opening regions and the central, negative and auxiliary parts. Take D=I, T=540+90h and the same argument and right side of the unmarked compression in actualprice.md. Its step j₀ and raw rate t₀ do not change. In particular the two tests may use a single contrast coefficient for each applicable unmarked entry, with no marked-row parameter. Their use on the entire earlier record is justified below even when a particular prospective mask fails the old grade-eight membership test. The only pricing-step change within grade eight is j=95 in place of 96 on the first ordinary central interval of the first profile.

For an algebraic distinction, let V be supported on row 7, with block 15(H−I/64) where H projects to the third odd conjugate pair. The block has zero diagonal and tr V²<540. Its compression on the first harmonic is nonpositive. On marking that row at γ=.47 the square trace exceeds 1500, above the corresponding grade-seven limit. Altering vQ on the first six rows cannot reduce that block. This distinguishes matrix restrictions only and makes no assertion that a particular earlier history has this residual.

After the earlier checks for actualprice.md including [imagehash.md](../universal/imagehash.md) run [unmarked.py](unmarked.py). It includes [primarychoice.py](primarychoice.py). These are arithmetic checks of the written estimate.

[The common detector](singleopening.md) also drops the second opening schedule while retaining both prices.

## The primary cells can depend on the masks

Keep the same 126 products of [outerbands.md](../universal/outerbands.md) in the same order of affine observations as in [fixedpair.md](../universal/fixedpair.md). In each of the 31 consecutive blocks of 16 columns outside M=[208,224), choose one primary row from 6,7,8,10,11. Its cells must be among the 126. For a block starting at j and chosen row r the cell offset is i=512r+j−3312. Require ⌊i/80⌋ in 0,…,11 or 14,15 or 23,…,29 and i mod 80 ≥32. The condition holds for the whole block, giving two whole products. Thus exactly 62 products are primary.

For **any** ordered pair of distinct rows in this set one can give the first exactly 48 columns and the second at most 144, with all five receiving at least 48 each. The function choices() starts with five zero counts. At each block it adds one on every possible assigned row in separate branches and keeps the resulting count vectors. It checks the assertion on this exact set. Use a fixed first qualifying assignment for each ordered pair. With fewer than two specified rows complete the pair by fixed tie breaking.

For each pricing step j=40,…,95 use the following tests on the five independent prospective masks. The d in this section denotes the minimum signed distance in [signedlag.md](signedlag.md) of the particular mask. At d≥7 take the weighted one-donor grid tests of [mixedcost.md](mixedcost.md) at step j, in order of rates 35,40,44. They depend on this mask alone. Use the same step at all three tests. Let A(j,r) denote charge(j,r) in [weightedgrid.py](weightedgrid.py).

* A pass at 35 is ordinary. For d≥7 passing first at 40 or 44, mark the row with r=35 or 40, respectively. Use the grid price at the passing rate. If all three fail use r=44 and the low estimate at d=7.
* For d≤6 mark the row with r=rarity[d] of [signedlag.py](signedlag.py) and use the low estimate at d. There is no extra restriction on the mask in row 9.

Each specified label on one row has prospective probability ≤exp(−r), by failure of its preceding test or the distance bound. Distinct rows give products of these bounds at a fixed step. On the original reached law with p₃≥1/40, exclude three or more marks at any step and exclude two or more rows with d≤4. The additional mass is at most

    40·10 [56(exp(−35)+exp(−46.06))³ + exp(−2·57.28)] < 2⁻¹³⁴.

This uses first-success domination before applying any comparison. In particular no independence is required after acceptance. Assign exactly 48 columns to the more expensive marked row and at most 144 to the other, using the per-column excess below. This is a choice in the analysis at fixed prospective masks and pricing step. No change is made to any sampling or passage decision.

The detector and pricing entries are determined by the earlier response, opening region and profile as in actualprice.md. For fixed j the assignment uses no setup or image value. In the projection exclusion of [shellprice.md](shellprice.md) one can therefore fix the masks first and use its 62-product marginal on that assignment. Allow 56 copies of 2⁻¹⁶⁰ on the original law, in addition to all usual exclusions. Retain the resulting bounds of [adaptplane.md](adaptplane.md) on the shifted response z′ through their uses, 710 coordinatewise and 224·625 in weighted absolute sum per column.

## Three positive integrals

Put s=.9j·10⁻⁶ and φ=s/1024. Use the coherent tangent, linear remainder bound and positive rounding polynomial of [coherent.md](coherent.md) with these 62 primary products. At a primary column use raw and low weight w=.9 if its row has d≥5, and w=.8 otherwise. Use rounding weight 1−w. This works before any comparison by a single Hölder inequality on three factors with weights .8,.1,.1.

* In the first factor use raw and low on every primary column.
* In the second use raw and low where w=.9 and rounding where w=.8.
* In the third use rounding everywhere.

Each raw and low use divides that part of the exponent by w. Each rounding use divides the rounding part by 1−w. Retain the same first B₂ equality indicator and the exponential of the same 40 T₃ energies at their prescribed tilt in all three factors. All column roles are fixed at this point. At fixed binary readings any dependence of the coherent shift on other data is allowed exactly as before. The shifts use the means of the primary products and the actual remaining products.

Use Gaussian clipping in each factor with raw columns, replacing the rounding exponentials on the other columns by the positive polynomials on passage before dropping passage. The largest raw Gaussian rate is (271/270)φ/.8. With the cap 710 the usual union bound over 496·128 variables costs at most 1000/999 per such integral, hence at most the same after the powers. The two low steps j and 9j/8 are below 110 and the Gaussian digit tilts stay within .065. For rounding use B=224·625·31/2 and y=2φ/(1−w). The coefficient bound in [hashlaw.md](../universal/hashlaw.md) is largest at w=.9.

Apply the second B₂ correction before the primary integrals, then [imagehash.md](../universal/imagehash.md) to each, including the mixed integral. At fixed Gaussian arguments its envelope at each counted column uses either the linear estimate or the quadratic estimate, with maximum

    max(2¹¹·.28⁶⁴, 2²¹·.28⁶²) < 2⁻⁹².

The setup address for the first B₂ character stays congruent to j−240 modulo 512 at column j, while those for T₃ are congruent to j. The same triangular order therefore works, as checked in choices(). For a zero B₂ dual the five T₃ row counts are all at least 48. Only masks on the counted rows enter the character shifts. Other mask values can affect the assignment and the choice of integrand. Accordingly hashing() allows all 5³¹ assignments, all 2⁵ choices of rows using .8, all three factors and 256 entries, besides the original 2¹²⁹ per counted row. This sums the original-key envelope estimates at fixed shifts. The additional simultaneous exception is below 2⁻²⁸⁰ for relative loss 2⁻¹²⁸. Keep its indicator through the comparison, then drop it. The powers restore a single copy of the density and output moments. This estimates only the indicated positive integrals, without a claim on arbitrary conditioning of the binary fields.

## One common raw price

On the resulting primary grid the column factors separate. For a column of weight w the raw and low contribution has total power w and the rounding bound has total power 1−w. Take K=855 at w=.9 by actualprice.md and K=3350 at w=.8 by signedlag.md. The old first moment bound is unchanged since (1−w)y=2φ. With

    l=(271/270)φ,   v=l·(85/4)·3234/w,
    c=K(1−w)(exp(yB)−1−yB)/B²,

the raw and determinant coefficients of that column are respectively

    l/(1−2v)+c,     l(1+v/(1−2v))+c.

Use the separate maxima over the two choices on **every** column. Both replaced quantities multiply nonnegative terms. Use this common raw coefficient also when extracting the coherent quadratic and the low correction on M as in actualprice.md. The rounding of the exterior raw rate is unchanged. The checker verifies t≤t₀. The projection on M no longer needs any signed distance test there because [lowerdigit.md](lowerdigit.md) uses the two low rows and the additional opening with the same Y grid as before.

After averaging the other 64 products, every assignment has the same C* at t₀. Indeed the additional counts per column are the original counts minus one outside M, with no change on M. The [spectrumcap.md](spectrumcap.md) bounds hold simultaneously for all sets used there. The corrected quadratic uses these counts and all 126 means. The earlier scalar comparisons and the 174 remaining readings are also identical. Thus at the stage of averaging the masks the assignment has disappeared except for the low prices. There is no assertion that conditioning a setup leaf on the chosen assignment leaves the prospective masks independent. The positive comparisons have been done at fixed masks with common final exterior data.

Let g=.9 log L(j) be the common grid cost for one column as computed in [pairedshape.py](pairedshape.py). Charge g+.9A(j,35)/512 throughout. On a marked row the per-column excess is the positive part of its price minus this charge. Use g+.9A(j,r′)/512 for a grid pass at r′, or w loglow(.9j/w,d) for the low estimate. In these differences use the identical numerical upper price for log L on both sides. Sorting the excesses in descending order gives the residual fee F at most 48 times the largest plus 144 times the second, counting absent terms as zero. Use this upper value for F.

## Paying the labels in the low integral

Use the mask powers of actualprice.md with α=.99. Write p′=αp for its low power. At every entry .0009j≤p′≤.11. Put E=Σ(r−7) over the marked rows. In the factor of weight .01 that previously carried only the indicators put exp(E). In the low factor of weight p′ put the additional exponential with exponent

    max(0,F−.01E)/p′.

The ordinary factor of weight α(1−p) can drop all label restrictions. This dominates the original exponent pointwise. The split is made on the sum over the mask law, so there is no separate ordinary integral or repeated scalar price per label. For the factor of weight .01 the unmarked part is at most one, and each ordered choice of n marked labels contributes at most exp(−7n).

Carry the labels through the low marginal comparison and the column estimate of lowerdigit.md. All five labels depend only on the last six prospective rows. The support estimate on the first six is uniform in the other supports. After the mesh and radial linearization the marked rows see only first-harmonic fields since Q acts on the first six. This includes every mesh vector, either sign and every shortening of its field. The labels use the fixed step of the entry even when earlier restrictions are subsequently dropped.

Write b for the Euclidean norm of the field on one marked row. The unconditioned moment at norm 50 is at most exp(133.2) in every direction. Indeed its coordinate arguments have amplitude 50/8. Enlarge the support sum to all 31-subsets with denominator 2⁹⁸, keeping fair signs. Use the degree-31 elementary symmetric sum of the coshes at the enlarged radius of [spectrumcap.md](spectrumcap.md), by the enclosing regular polygon there. This is fields(128,25/4) at its last radius. For 0≤b≤50, Hölder between this moment and the label probability gives an upper log cost

    −r + b h,       h=min((133.2+r)/50,31/8).

The second option uses the deterministic maximum of 31 signed terms. At any simple activity proxy z≥.2325 this costs at most

    z b²/2 − G(r),       G(r)=r−h²/.465.

For b≥50 the deterministic bound −r+31b/8 suffices since 31b/8≤.2325b²/2 there. All activity fees can remain in the unmarked calculation. Thus one gets the saving G(r) per marked row in the low integral at every field, including the terms from the support estimate of lowerdigit.md.

For each multiset of one or two marked labels use at most 5ⁿ assignments to distinct rows. Exclude the impossible retained case of two distances at most four. The function penalties() bounds the increases above the unmarked factors, before their powers, by summing for the two factors respectively

    5ⁿ exp(−7n),
    5ⁿ exp(max(0,F−.01E)/(.0009j) − Σ G(r)).

These sums are below .05 and .02 at every step. The same bounds apply after the positive radial integrals. The low estimate is used with the pure scalar weight exactly as in actualprice.md, preserving its p′ power and all comparisons through M. Hence the total additional log charge is at most .01·.05+.11·.02.

## Removing the unshifted profile

Use the two shifted estimates up to E=26,500,000 as before, where E now denotes physical X₄ energy. Above that threshold keep the detector and prices of profile 1 for both events. We give the change of exponent explicitly since the bound does not rely on an implication of [shellcross.md](shellcross.md) above its range.

Use μ=.176, d=μ/64, the logical low residues r and high digits h of the passing L3 response and the projection Π in coherent.md. Let W be the physical T₃ energy. Let r′ restrict the low residues to the 496 primary columns. Since Π is an orthogonal projection and all other energies are nonnegative,

    E − μ‖Πh‖² − μ W − μ‖r′‖² ≥ (1−μ) E > (1−μ)26,500,000.

Use Markov at the original step s for this expression. The coherent tangent applies exactly as before. The projection exclusion already paid gives ‖Πz°‖ ≤ (528+14)√N for N=512·224 by passage alone. This suffices for both 710 and 224·625, since Πz° is common to all columns and the coordinate factor of [shellprice.md](shellprice.md) is √224/8. Retain this weaker restriction on the shift through the donor comparison and drop it there.

Compared with the profile-1 estimate, keep the opening and suffix rates unchanged. Reduce all T₃ rates from their assignments for (1−d/4)s to those for (1−μ)s by common scaling. This stays within the rate bounds of imagehash.md and [allseed.md](../universal/allseed.md) and the other uses of [noM.md](noM.md). The absolute tilt assignments sum back to the specified rate on each product. Before numerical upper rounding, the derivative of the independent log moment is at least its mean 115248 at nonnegative rates. Equivalently one can keep the original upper prices for the centered moments. The additional log saving is therefore at least s(μ−d/4)·96·115248. No density or earlier Fourier error needs to decrease.

On primary columns the changed low coefficient is (1025−1024μ)φ. In each raw and low factor, for fixed clipped Gaussian argument take the normalized tilted digit law. Concavity of the power (1025−1024μ)/1025 bounds the new low moment by the corresponding power of the old upper price on this law. Keep the full old label fees. The common grid term alone is at least 1025φ·224·85.5 per column after restoring the raw and low power, by Jensen on the uniform residue grid. Thus one saves at least sμ·496·224·85.5. The hash calculation still holds at the smaller low exponent since the absolute series bound only decreases and the low exponential is at least one. No term on M changes.

The new threshold in place of (1−d/4)·25,033,103 consequently gives an additional saving of at least s times

    (1−μ)26,500,000 − (1−d/4)25,033,103
      + (μ−d/4)·96·115248 + μ·496·224·85.5 > 431624.

The checker multiplies each profile-1 summand by exp(−431624s) at its own step to price this part. It uses 55 pricing tuples, counting profile 1 again at the reduced rates, and 24 original detector tuples. It keeps the .001 allowance, adds the high-energy price to both bounds and adds the new exclusions once on the reached measure. The remaining unmarked trace-square and compression estimates and the earlier lift and admission restrictions are still necessary for this argument.
