# One square test in the L4 estimate

For the two L4 fields in [unrestricted.md](../unrestricted.md), delete **the entire rare square condition** of [singleopening.md](singleopening.md). Keep both compressions and the moderate square. The argument of the rare compression below agrees with the old one wherever the latter was defined. On larger squares the moderate square makes a Schur complement on the rare plane well-defined without testing any other spectral quantity. Neither the three remaining matrix tests nor the weak lift is priced. This is a reduction of the conditional bounds, leaving both fields open.

Use an arbitrary fixed request and ordinary query, either fixed-input alternative of [lastcolumn.md](lastcolumn.md), on the same earlier law, weak lift, 126 substitutions, exclusions and p₃≥1/40 as in singleopening.md. There is no change to proposals, stopping or acceptance. The two joint bounds of that note, exp(−90.35) and exp(−75.50), still hold, including the extra charges below. After the checks there, run [rarecolumns.py](rarecolumns.py) and [onetrace.py](onetrace.py), which uses [rareprice.py](rareprice.py).

## The sole change to the matrix tests

Use the two unmarked detectors of singleopening.md. In this note subscripts 0,1 mean the rare and moderate profiles, and t₀,t₁ are their respective detector rates at the same earlier record. Write U,Q for the projections at signed χ as in [roleprice.md](roleprice.md), P=U+Q, H=I−P. Use α=.99. Let Yᵢ be the corrected Gram of [outerplane.md](outerplane.md) at tᵢ using μ₀=.454 and μ₁=.176 respectively, before any diagonal subtraction and scaled by 1/(α·10⁶). This uses the exact negative projection, including on the diagonal. Let qᵢ=qᵢ(χ) be the plane coefficients and choose contrast coefficients vᵢ∈[0,d₀] as before. The two residuals are

    Rᵢ=off(Yᵢ−qᵢU−vᵢQ),      off(X)=X−diag X.

All diagonal conventions in the scalar trace price of [periodicrow.md](periodicrow.md) stay intact. In particular the physical diagonal is still taken before the negative projection in that upper price. Both tests on profile 1 are unchanged. The angles, coefficients and tests are determined before the prospective tuple. A common earlier record provides both profiles, independent of the opening region.

Use complex coordinates for the signed shift through 64, as in [rarecolumns.md](rarecolumns.md). Unless otherwise specified traces and Frobenius norms in this note are complex, so that U has rank one, Q has rank two and the moderate square test is ‖R₁‖_F≤A with A=√(270+45h). Here h is the tail indicator, the same on both profiles. Write a=‖R₀‖_F. Keep the G of the rare detector in [actualprice.md](actualprice.md), at s₀=.525t₀ on negative entries and .566t₀ elsewhere.

* If a≤A use its original compression without change.
* For a>A let q=q₀ and v=d₀. Take r=.0066, D=10.65 and z of rarecolumns.md at (A,q,v). Set

      Z=z+rD+v/192,      f=((1+r)A+Z)/.999,
      c=G/(1+G/f),      c_q=(G+1.9)/(1+(G+1.9)/f).

  Use the compression at argument 1/f with the same right side G U+(G+1.9)Q, in Schur complement form

      P R₀ P + P R₀ H (fI−H R₀ H)⁻¹ H R₀ P ≤ c U+c_q Q,

  with the inverse on H. The moderate square guarantees positivity there as proved next. This test is equivalent to R₀≤fH+cU+c_q Q. Since c,c_q<f it implies a positive full inverse. Block inversion then gives the stated resolvent compression, using monotonicity of the inverse of a positive operator. Conversely that compression with a positive inverse gives the displayed test.

There is no upper cutoff on a. No other test is used to decide the branch. On the old domain including its boundary, every old witness still suffices.

## Comparing the raw Grams

Let Y′ use the moderate μ₁ with the rare column weights. Put L=Y′−Y₁ and N=Y′−Y₀. Then

    0≤L≤rY₁,     N≥0 of rank at most one,     Y₀≥bY′,    b=.656.

Indeed comparison() checks t₁≤t₀ and (1−.275t₁)/(1−.275t₀)≤1+r on every overlap of detector intervals. The maximum multiplier in the column penalties is 2·21.25·6468/10⁶≤.275. In output coordinates the corrected form with μ is the inverse of

    I−W+μΠ/(1−μ),

where W has entries 2tᵢ·21.25·3234 nⱼ/10⁶ and Π is the projection of [coherent.md](coherent.md). This follows by the rank update of outerplane.md. Thus comparison of the inverse inputs proves the L bounds. At the same rare weights with m=avg(ℓ−1)≤.027 the ratio of the two corrected forms is at least

    (1−μ₀)(1+μ₁m)/((1−μ₁)(1+μ₀m)) ≥ b.

Indeed after factoring out the positive weight matrix they differ only on one line with squared evaluation norm 1+m. The same formula proves the rank bound and Y₀≥1.9N since b/(1−b)>1.9.

Use D₂=24.6 and Dⱼ from rarecolumns.md for the row diagonals. In particular N has diagonal at most z by that calculation. The plane coefficients satisfy q₀<q₁≤1.366q₀ and bq₁≥.884q₀ by the two quadratic checks in constants(). For any 0≤w≤v₀ define

    R=off(Y₀−q₀U−wQ),
    g=(1+r)q₁−q₀,      k=(1+r)v₁−w,     L′=rY₁−L,
    B=gU+kQ−N−L′.

Then R=(1+r)R₁+off(B). In particular −diag B≤Z I since 0≤L′≤rY₁ and diag Q≤I/192. On H this gives HRH≤((1+r)A+Z)H, as needed. In the pricing argument any common upper bounds q≥q₀, v≥d₀ can replace the actual q₀,d₀ in the formulas for z,Z,f,c,c_q. Both Schur coefficients increase in f. This change is only an upper estimate after the actual detector test.

## Moving part of the contrast inside the residual

It remains to price the branch a>A. The following work is only on the ordinary factor of [actualprice.md](actualprice.md). Use its low power p, u=1−p, T=t/u at pricing rate t. Write l for its low contrast rate, equal to 1.4 in the negative part and zero elsewhere. On a coefficient chord take the usual upper contrast endpoints dᵢ, with mean d̄≥v₀. Use actual endpoints νᵢ=v₀dᵢ/d̄, zero when d̄=0. Take v bounding every dᵢ and d₀ on the chord. The mean is over the current convex interpolation, including any interpolation between the auxiliary vertices. At a fixed endpoint put d=dᵢ−pl/t≥0. This is u times the upper contrast passed to single().

For an ordinary trial take σ=.2625 in the simple or detached bound, .283 in the angular one, S=2σT. Use only trials with Sf≤.987. Write

    G_u=c/(1−Sc),    G_q=c_q/(1−Sc_q),    k_q=1+S G_q.

Take the following deterministic capacity d* for this endpoint and trial. Start with min(d,f−c_q). For the detached bound with contrast clip Yq take also the minimum with

    ((1−Sc_q)/.525−2/Yq)/T.

All these capacities are nonnegative. Use

    δ=min(d*,νᵢ,max(0,v₀−(1+r)v₁)),      w=v₀−δ.

In particular, writing m=v−d*, one has

    −m≤k≤(1+r)v,     w−b v₁ ≤ max(.351v,m).

For the lower bound on k, if the last choice determines δ then k≥0. If the capacity determines it, w≤m. If νᵢ determines it, w≤max(0,d̄−dᵢ)≤m. The same cases prove the second inequality using 1−b/(1+r)≤.351. If k>0 then δ=0.

The positive contrast δQ has now been moved to the residual R=R₀+δ off(Q). Its missing diagonal is constant in the first six rows and contributes exactly (4·31/128)δ to the mask quadratic. Thus the diagonal saving on this endpoint is (4·31/128)T(νᵢ−δ) before the outer power αu. The ordinary positive contrast left is T max(0,νᵢ−δ−pl/t), with the low factor unchanged. The choice of δ can be made separately in each upper estimate after interpolation because it only decomposes this endpoint's ordinary integrand.

By the Schur inequality,

    R ≤ fH+cU+(c_q+δ)Q ≤ fI,
    M=R(I−SR)⁻¹ ≤ f/(1−Sf) H+G_u U+(c_q+δ)/(1−S(c_q+δ)) Q.

The second inequality uses the order of inverses. This is a full operator upper bound, so the angular estimate of [velocity.md](velocity.md) uses **zero** cross coefficient K. Indeed its gradient mB b+η has no Q component, and its part orthogonal to U has no cross term with U in this majorant. In the rank update of roleprice.md the auxiliary vector on Q then has a nonpositive coefficient whenever the determinant exists. The angular polynomial can still use f/(1−Sf) on the quadratic term in η. The simple and detached U prices use G_u as well. The inputs to [balancecurve.py](balancecurve.py) account for its use of t and R/u by dividing these coefficients by u.

In the simple and angular contrast determinant let K=1/(σ k_q). In the detached case let K=1/p₁−1/σ+1/(σ k_q) for the smaller first-six variance p₁ of roleprice.md. The shifted residual changes this denominator to K′=K−2Tδ>0. Indeed the Q covariance before that variance change is bounded by σ/(1−S(c_q+δ)). At contrast y the added price above the shifted residual determinant is bounded by

    a₁ Yq −2 log(1−2(Ty−a₁)/K′),

where a₁=0 without a clip, omitting its first term. In the detached trial minimize over 0≤a₁≤Ty. At y=d−δ use precisely the old upper minimizer max(0,Td−K/2+2/Yq). It is feasible by the capacity choice, since K≥(1−Sc_q)/σ. The new price equals the old one at d plus 2 log(1−2Tδ/K)≤−.90Tδ. The same identity holds without a clip. At smaller y the minimized price has slope at least .90T since 4/K′≥4p₁≥.90 and Yq>1. Consequently at the actual nonnegative contrast left above, after the diagonal saving, the old price at d minus .90Td suffices. This is exactly the contrast convention of actualprice.md. All extensions of a positive endpoint price to smaller coefficients keep the same finite Gaussian integral bounds.

## A determinant estimate using the other profile

We give explicit estimates for R's determinant and for the additional mask-row costs. These replace the use of the rare square. Let

    S′=S(1+r)/(1−SZ),       h(x)=−log(1−x)−x,
    Φ_s(X)=tr h(sX).

We have S′A<1 by Sf<1. Convexity gives

    Φ_S(R)−Φ_{S′}(R₁) ≤ S tr M(SR−S′R₁)
                        ≤ SS′ tr(M B)/(1+r).

For the first inequality apply the supporting plane at SR. The derivative there is SM, and convexity of the negative log determinant follows from its nonnegative second derivative along lines. For the second write R=(1+r)R₁+B−diag B. The discarded part has trace proportional to tr M(−SZ R−diag B)≤0 since diag M≥0 and tr M=S tr(MR). Both statements follow from M=R+S R²(I−SR)⁻¹ and diag R=0. Thus there is no dimension factor multiplying Z.

Use the following scalar quantities, writing J for an upper bound on ‖R‖_F established just below.

    l₀=D+max(q,v),    g₀=((1+r)1.366−1)q,    v₊=(1+r)v,
    Y=√[(8D₂)²+(A+√((1.366q)²+2v²))²],
    B₀=c g₀+2 max(c_q v₊,m(D+v)),
    B_S=G_u g₀+2 max(G_q v₊,m(D+v)/(1+S(D+v))),
    N_S=(√(1+Sl₀)−1)²/(1.9S²).

Then tr(M B)≤B_S+N_S+rYJ.

* The U term costs at most G_u g₀. For k>0 the Q upper bound has δ=0. For k≤0 use R≥−DI−qU−vQ and inverse monotonicity to get the lower compression −(D+v)/(1+S(D+v)) on Q. These give B_S.
* For N=nxx* with x unit, R≥1.9N−l₀I. The cost −tr(MN) is at most n(l₀−1.9n)/(1+S(l₀−1.9n)) by the same inverse order. The denominator is positive since R< I/S. Maximizing this expression gives N_S.
* The two terms under the outer square root for Y bound the squared diagonal and off-diagonal Frobenius norms of Y₁, respectively. For the latter use R₁+off(q₁U+v₁Q). Since 0≤L′≤rY₁ and the negative part of M has Frobenius norm at most that of R, the cost −tr(M L′) is at most rY‖R‖_F.

To establish J, let S tend to zero in the determinant comparison at this fixed R. The compressed bounds tend to c,c_q on U and on Q when k>0. The negative Q estimate also has the stated limit. The resulting bound on ‖R‖_F² is at most

    (1+r)²A²+2(1+r)(B₀+l₀²/7.6+rY‖R‖_F).

Here we relaxed a nonnegative upper bound by the factor 1+r. Take J to be the positive root of this quadratic inequality in ‖R‖_F. There is no new assumption on this norm.

Let ψ be the Frobenius norm of the negative part of R₁. By the positive log series on nonnegative eigenvalues and h(−x)≤x²/2 for x≥0,

    Φ_S(R) ≤ h(S′√(A²−ψ²))+(S′ψ)²/2
              +SS′(B_S+N_S+rYJ)/(1+r).

The first line decreases in ψ by the series starting at degree three after combining the quadratic terms. The log determinant price in real coordinates is exactly Φ_S(R) by eigenvalue pairing and zero trace. For a detached price one may use this same determinant before the Q update even when the variances of the first six rows are decreased. For a row held to a common variance, the Schur complement gives a negative log determinant in that variance with nonnegative initial derivative, since the effective block has the original zero trace plus a positive semidefinite correction. Convexity proves monotonicity.

## Counting the shifted rows

Use the proof of [countlift.md](countlift.md) at each row. It only needs a lower eigenvalue bound −rⱼ on that row's block of 2TR for the choice of the shift, and a separate bound on the sum of block squares in the determinant. For this part let aⱼ and eⱼ denote the row block norms of U,Q. They have maxima .205 or less and 1/3, and sums of squares at most .205 and 2/3, by the row amplitude formula and the three-period contrast. Write ψⱼ for the norm of the j-th principal block of the negative part of R₁, so Σψⱼ²≤ψ². Take

    E=max(.351v,m),
    rⱼ=2T [ b ψⱼ+(1−b+r)Dⱼ+.116 q aⱼ+E eⱼ
                 +1{j<6} b v/192 ].

Indeed bY₁≤Y₀≤(1+r)Y₁ and 0≤q₀−bq₁≤.116q. In R−bR₁ bound the diagonal subtraction from Y₀−bY₁ by (1−b+r)Dⱼ, and the possible adverse diagonal of the contrast by b v/192 on the first six rows. For the projections use the bounds on q₀−bq₁ and w−bv₁. Each rⱼ≤6.25 is checked, and the triangle inequality gives

    Σ rⱼ² ≤ X=(2T)² [ b ψ+(1−b+r)D₂+.053 q+.817 E+.009 v ]².

Put W=2Tf, Z₁=12·.18+1.35X. As in [maskpower.md](maskpower.md) use

    ρ=σ·.00104 max_{d=0,6.25} ((W+d)/(1+.283d))² /(1−σW).

The two endpoints bound the entire interval by monotonicity of the linear fraction. This is below .30 in every used trial. In the determinant step of countlift.md the sum of the real block square traces is at most 2(2TJ)² by the Frobenius bound. Thus the extra log cost above Φ_S is at most

    12·.020+.048X+.63²(12W+√(12Z₁))/246
       +σ[128·.00065 Z₁+2·.00104 (2TJ)²/(1−σW)]/(2(1−ρ)).

Use the old activity and diagonal costs separately. Split ψ∈[0,A] into 32 equal intervals, taking the determinant at the lower endpoint and the count at the upper endpoint. The checker takes the maximum of the sums before making any trial choice. The rare price on a chord is the larger of the previous bound and this extended bound at each endpoint. This is a pointwise bound with no sum over squares or spectral intervals. The original price uses its own arguments and velocities on the old branch.

## Assembly on the original measure

Use [rarecolumns.md](rarecolumns.md) for both its bounded-event exclusions and its rare-only adjustment of the linear term on pricing steps j≥55. Keep all the comparisons of [unmarked.md](unmarked.md), including its ordinary and low powers, the assignment of the primary products, the charge for the labels and the reduced-rate estimate above 26500000. The extra use of the moderate matrix on the rare branch is before the prospective tuple on that same earlier record. Like the rare test it is retained only through the ordinary upper bound. Neither the low marginal through M nor the later signed scalar comparison is conditioned on passing these tests.

Keep the singleopening.md schedules except for the following pricing details.

* In the first two rare central pricing intervals use the boundary 4.5 instead of 4 on both opening regions. This does not change the detector, which has step 100 on both. The printed schedule still labels these two terms by 0 and 4. Keep the slopes and low rates of the respective entries, using their new full widths for the common low factor. Within the first take chords at 0,1,3,4,4.5, incorporating [−7,0] in the first chord as before. Within the next take 4.5,6.5,8.5,9.5. Each chord uses crange() and the shape and plane estimates of [roleprice.md](roleprice.md), including its signed convention. Use the maximum after the common slope subtraction. There is just one integral per full interval, with a mesh for its full width.
* On the rare negative part take half-unit chords through 20 and quarter-unit chords above. Use the same signed pricing slopes. On the original path additionally clip the squared Q projection at (110+21.86−3.3ω)/1.96, charged before any replacements. Exactly as in screens() of [roleprice.py](roleprice.py), for the pair (p,z) at index seven starting from zero in [plainprice.py](plainprice.py), the additional mass is at most 8·40 exp(z/2−2 log(1−2p·1.96)−110). This uses the pure scalar price for each of the eight signs and the independent prospective first six mask rows, then first-success domination on p₃≥1/40. Take the upper clip from the left endpoint of each chord in its price. The moderate calculation retains its old clip.

The checker uses the largest plane and contrast bounds on each chord when pricing the determinant and the count. On auxiliary intervals it uses the largest over all three vertex formulas of roleprice.md, bounded using the right endpoint for the two increasing formulas. These larger bounds do not change the actual q₀,d₀ in the detector. The chord, trial and ψ choices change no tilt tuple. The 55 pricing and 22 detector tuples still suffice. The relative bounds printed by onetrace.py, including all earlier charges of singleopening.md and both extra charges here, are below .668·2⁻¹³⁰ and .459·2⁻¹⁰⁸. The printed decimal values are for orientation. The tests against the two exponential bounds and against the powers of two use rational upper bounds.

## A distinction at the level of matrices

At χ=0 take v₁=0 and let R₁ have just a row-seven block proportional to the projection onto the third odd pair minus I/64, scaled to complex Frobenius norm √270. It has zero diagonal. Take Y₁=Y′=3I+q₁U+R₁ and Y₀=Y₁−6.5U. These are positive and satisfy the rank and ratio inequalities above. The positive eigenvalue of R₁ is less than √270, and the U,Q compression is nonpositive. With v₀=0, R₀=R₁−1.15 off(U) passes the extended compression. In fact the third harmonic is orthogonal to P and the positive diagonal added is at most 1.15/64. For any choice of v₀ the projection of R₀ on the Frobenius direction of R₁ is unchanged, and the remainder is nonzero already on the last six rows. Thus no v₀ gives the old square. This distinguishes the matrix requirements only and does not assert that a particular earlier history realizes the example.
