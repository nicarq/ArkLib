# Holding all L2 masks through the donor grid

Use the same weak-lift experiment, earlier exclusions, two log moments L₀,L₁ and scalar χ as in [linearcombo.md](linearcombo.md). At any fixed input and ordinary query and each returned root proposal meeting the lift, either sign is allowed in the following table. The image weight is zero on the first branch and .04 on the second. The separate V price of [allseed.md](allseed.md) is unchanged.

| abs(λ) | L₀ | (L₀+L₁)/2 |
|---:|---:|---:|
| 1.5 | 10.43 | 11.95 |
| 1.8 | 12.25 | 13.79 |
| 2.0 | 13.63 | 15.20 |
| 2.2 | 15.38 | 17.47 |
| 2.3 | 16.88 | 19.29 |

These are scalar estimates. They do not include any matrix condition or its complement. Run [maskshare.py](maskshare.py) after the checks of [activity.md](activity.md), [slopeprice.md](slopeprice.md), [skewphase.md](skewphase.md) and [sharedpoint.md](sharedpoint.md).

## The first separation

Use the positive comparison of linearcombo.md after the L2 opening and image steps. Extend all 45 late T₁ products to the digit grid. Use the same .013 charge including L2 stopping. Let u=0,.04 on the two branches. Put w=.80,.77 respectively, h=1−u−w, s=.096·54.25/10⁶, κ=.2625. Use n and the Z₁ bins of activity.md. In the conditional integral over the five full grid rows b=24,…,28 keep **all** L2 masks and remaining data fixed. This includes the other ten late 64-cell blocks. The bin and the penalties depending on its range are already known.

Write c for the concatenated masks. Replace just these five rows by their logical means in the map A from masks to response in the weighted output metric. Write x for the centered letters of the five rows, Lx for their contribution at the given masks. Thus the raw vector is Ac+Lx. Similarly write ℓ=ℓ₀+⟨a,x⟩ for the raw part of χ, with ℓ₀ using the same means. Hölder over x separates the low score of [renyiphase.md](renyiphase.md) including λX at denominator w, and the high score plus λ⟨a,x⟩ at denominator h. This uses the outer response denominator 1−u, so charges below already include the external weights w and h. Keep λℓ₀ outside both conditional integrals.

The low side gives the variance exponent wL(d₀) on the five donor masks, the harmonic error in cov(w,abs(λ)) and the first harmonic sum at its original scale. This is precisely the conditional donor calculation before donor mask normalization in renyiphase.md. The full donor-mask good indicator may be retained throughout.

## High score at the fixed masks

For b chosen below use the reduced high-digit majorant of linearcombo.md,

    s H* = s (224·1024 hconst(b)+‖Ac+Lx‖²)/b.

This majorant also holds on the positive extension used there. By [e4.md](../terminal/e4.md) as in [outerplane.md](../terminal/outerplane.md), and by the mean projection estimate of [payphase.md](payphase.md),

    tr(LL*)=12152·5120,   ‖LL*‖≤5·4·31²=19220,
    σ²‖a‖²≤5·31g,         σ²=85/4,    g=σ²·16·128 B/1024,

where B=.000001759. For the linear bound each row uses the proxy of L(mean) on 1024 cells against a mask of squared norm 31. The five grids are independent. In the high integral any unneeded indicator depending on x can now be discarded.

Use θ=.03 and y=2σ²s·19220/(hθ). The log charge including weight h is at most

    s·224·1024 hconst(b)/b + s(σ²·12152·5120+‖Ac‖²)/(b−y)
        + λ²·5·31g/(2h(1−θ)).

Linearize the positive square with a Gaussian. For each resulting linear field, including the tilt on a, the centered letters x are dominated in exponential moment by independent Gaussians of variance σ². The determinant increment is now 2σ²s LL*/(hb), with norm ≤θy/b. By −log(1−z)≤z/(1−θy/b) this gives at most sσ² tr(LL*)/(b−y) after the external weight. The remaining translated exponent is the maximum over d of

    s‖Ac+Ld‖²/b + λ⟨a,d⟩ − h‖d‖²/(2σ²).

Split just the last penalty in fractions θ and 1−θ. Maximizing separately, the first part with the square costs at most s‖Ac‖²/(b−y) by the operator bound. The second with the linear term gives the last displayed charge. This proves the estimate with no enlargement of the determinant trace.

## A single mask Gaussian

For the source with the five means let Z,O,D denote rows 0:12,12:16,16:30. At bin k use the previous Λ_Z,Λ_O of activity.md and put

    d=max(0,60−n),      Λ_D=990000000−5760000 d,
    E=151400000+H_k−458752(65−n)−687165 d.

Here E bounds total physical energy. Indeed D starts in T₁ product 4 and the five full rows occupy products 68 through 108 including only a half at either end. The remaining parts use at most 66 products below index 109. Use the same individual product bounds of [suffixcap.md](suffixcap.md), counting a partial product at full price. The suffix includes the deterministic allowance for all of product 109. Each of the 5120 mean cells has energy 56 and squared evaluation at most 64·56 by conjugacy. Thus before activity savings the D caps are bounded by

    66·687165+128·14336+264·14336+384·224+5120·56 < 51600000,
    66·2·128·22500+572669118+5120·2·64·56 < 990000000.

The operator assertion uses the maximum-frequency and quartet rule of suffixcap.md. The d absent products are all outside the five rows. All these conditions use only the previous tests. Where a test covered a full product split between a held and a free half, use its implication on the held half before releasing the other.

For each slope and activity take the phase total T and trial penalties of the checker. Put r=⌈1000 K(abs(λ))/T⌉/1000, v=1−u−r. Split the remaining measure with weights r times the class proportions and v, relative to 1−u. Each phase holds its first harmonics, using the padded total as in slopeprice.md. The covariance charge wL(d₀) can be placed on the phase side alone. In the notation z of payphase.md reserve weight wz/6 there for the random covariance contribution and use the tilt-six bound. Its weighted price is the same as in cov(w,abs(λ)). This leaves

    U_d=r−wz/6>0

for the linear term on each donor mask. More explicitly the phase integral includes exp(wL(d₀)/r) times a normalized donor linear exponential at power U_d/r. Apply Hölder on the donor masks with weights wz/(6r),U_d/r. The normalized exponential has mass at most one at power r/U_d. For each activity and slope use the same linear rate on these masks in every bin, so the normalized donor law is independent of all earlier variables. The rate is given below. A zero-mass normalization makes the bound immediate.

Write t=κλ²/2 and Q_b=‖L(mean X₂[b])‖² using the substituted means. On a row with unused phase weight U and trial penalty P, put fraction ρ=v/(v+U(1+P)) of the linear term on the high side and the remainder on the unused phases via the normalized density of payphase.md. Assign the full compensator to high. On the five donor masks use U=U_d and take P in this definition of ρ from D′ of the **first** bin range, regardless of the actual bin. Use the actual D′ in the high estimate. All other unused characteristics are discarded at the fixed earlier variables before integrating the phase grids, so their ρ may vary with the bin. Use U=42r/64 on Z, r on rows 12,13, zero on row 14, 43r/64 on row 15, and zero on D outside the five donors except that for n=20 use r on rows 16:23. Extra unused weight may be left idle. Apply the phase proof of skewphase.md.

On the high side integrate all masks simultaneously after dropping their unnecessary indicators. At each bin use positive trial penalties O′,Z′,D′ as in maskshare.py and set

    (p,q,e)=2κs (Λ_Z,Λ_O,Λ_D)/v,
    b=max(51500,⌈ y+p(1+1/Z′)+q(1+1/O′)+e(1+1/D′) ⌉).

Let P denote the matrix acting by these penalties on the corresponding mask blocks. Then

    (b−y) I ≥ (2κs/v) A(I+P⁻¹)A*.

To verify the translation cost let m be the concatenated coefficient of the linear form with each row shrunk by its ρ. Linearizing and applying the mask proxy gives the ordinary log price κλ²‖m‖²/(2v²) and the translated term

    (sκ²λ²/v³) (Am)* [(b−y)I−(2κs/v)AA*]⁻¹ (Am).

This is at most t m*P m/v² by the preceding matrix inequality, equivalently by taking the maximum of a linear form minus its quadratic penalty. Thus the rate on Q_b inside high is

    t[(1+P_b)ρ²/v²+(1−ρ)²/(vU)].

At U=0 omit the second term. On a non-donor this is t(1+P_b)/(v(v+U(1+P_b))). The matrix determinant uses tr AA*≤224 E and the chord φ of activity.md. Including external weight v and the two nonconstant-in-bin donor grid terms, the log price is bounded by

    M(k)=s [224·1024 hconst(b)/b
             +(σ²·12152·5120+58.8 E φ((p+q+e)/(b−y)))/(b−y)].

The donor linear projection charge uses 5‖L(M₀)‖² times the donor rate inside v. The other ten late blocks are at rate td, the D rate with U=0. In the high estimate use suffix(13td/16), grid(10td/16) and grid(rem) with rem as in cost(), in the order of [rawlinear.md](rawlinear.md). The suffix can be integrated before any other Y positions after the full donor price since it is independent of Y in this comparison. The other ten blocks are integrated before the point and T₀ steps, and the early grid after those steps. The doubled early log is below 60 as required for V.

## Two weights on earlier observations

Keep one point weight and one mask weight common to all bins, before the split into phase and high.

* For the point take A=(n−1)to0, C=2to+to15 as in freepoint.md, allowing the rates to vary by range. Move a **total rate** 67x with x=.76(n−1)/64 into each phase, spread equally on the same n−1 fixed openings or zero fillers used for A. In the high integral subtract total rate 67rx/v on these openings. It never exceeds A. Thus use opening_cost(x) inside the phases, opening_cost((A+C)/67−rx/v) inside high and .25to for the screened openings. This is the same Jensen calculation as in [freepoint.md](freepoint.md).
* For B=‖m+W‖² as defined in sharedpoint.md use exp(HB) in each phase with H=.45λ². Include rC(H) using that note's C. Insert exp(−rHB/v) inside high. Both weights remain unchanged through the necessary phase comparisons by sharedpoint.md. In particular the transfers leave the rates on the seven early characteristics untouched.

For a range of bins take fraction f inside v for M(k), using the same mass bound as linearcombo.md. Thus use

    vf log Σ_k exp(M(k)/(vf)+min(0,1.694−k)).

The remaining Z₁ projection price has external weight v′=v(1−f) and internal rate t′=tz/(1−f), with tz the Z rate. Denote by g the omitted fraction of projectedmean.md for this price. Assign the negative compensation entirely to the included term. Set

    K=t′/(1−g−.0162t′),   d=rH/(v′(1−g)),   z=1+2T_W d,
    N=.345+T_W,           E′=.286.

Using Young with parameter p on the included term as in sharedpoint.md gives its internal charge

    K(.17+E′/(1−p)) + C(K/p−d).

The checker requires K≥d and 2T_W K<z. Since

    C(K/p−d)=K N/[z²(p−2T_W K/z)]−Nd/z,

the minimum over 2T_W K/z<p<1 is

    K[.17+(√E′+√N/z)²/(1−2T_W K/z)]−Nd/z.

This proves response() with the omitted cost unchanged. The trial ranges and fractions only affect high after the departure of the discarded characteristics. Add all five positive range bounds before taking the log and multiplying by v. Use the .05 allowance inside high, .071 inside each phase and all other common charges as in linearcombo.md. The V weights still sum to the original denominator 1−u together with their allocation in the image step.

## Signed comparison

As in the cutoff proof of linearcombo.md drop the low energy terms for a marginal scalar bound, retaining the padded harmonic and covariance envelopes. The high majorant is nonnegative and can be inserted on passage. No signed comparison is needed for this marginal after the late defect exclusion. Use the first branch without the fixed and opening costs, saving at least one nat. Thus the two-sided exclusion at |λχ|>116 costs at most 2 exp(−100.12)<2⁻¹⁴³ per slope. One may use just the largest slope for all five. The original capped cost at denominator 1−u≥.96 fits 2¹⁷⁹. Allseed's signed arguments therefore apply with the rounding checks of slopeprice.md for image weight .04. No compensator or relocated density is used in a signed term.
