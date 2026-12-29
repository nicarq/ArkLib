# A lower paired trace price and a centered linear statistic

Use the unchanged honest stock experiment, pairedtrace.md and the weak root lift in suffix.md. No activity or rank hypothesis on the 65 early F readings is needed. Use the seven T₂ comparisons of together.md. With the additional good indicators specified below, write l,m for the two lower logical digits of the actual L2 response, as in cohort.md. For fixed real gᵢ, |gᵢ|≤.000104 wᵢ and Σ|gᵢ|≤.014163, put

    X = Σ_{k<1024,i<128} gᵢ[(255/256)(lₖᵢ+1/2)+(15/16)(mₖᵢ+1/2)].

Here wᵢ is 1 for 4|i and 2 otherwise. This includes the vector from [linear4.md](../terminal/linear4.md), checked by weights() in [linearphase.py](linearphase.py). It is the low and middle contribution to χ after separating the raw linear form Σgᵢ zₖᵢ/256. Neither that raw term nor the full eigenvalue is bounded by this result. One may use two different fixed coefficient vectors meeting the same bounds, one per plane, or smaller absolute factors. Fix them before setup and L2 proposal masks. Both signs are allowed.

Let Lⱼ be an upper log moment of .096(aⱼ−1090)+λX on the good reached submeasure, j=0,1 with the 62 split readings of pairedtrace.md. Then

| Premise | λ | Upper bound on (L₀+L₁)/2 |
|---|---:|---:|
| weak lift | 0 | 8.48 |
| weak lift | .20 | 9.99 |
| weak lift | .40 | 12.82 |
| damaged.md | 0 | 11.38 |
| damaged.md | .18 | 13.22 |

These bounds use the same prior exclusions as halfpair.md. In addition use the complete.md comparison on 45 products (its version in damaged.md on the last two lines), and on the weak-lift lines the L1 mask test and root substitution of [lowgrid.md](../terminal/lowgrid.md), with their own earlier exclusions. They can all be imposed on the original paths before any integration. No claim on the remaining matrix-shape or opening tests follows. Run linearphase.py with the supporting checks of halfpair.md, cohort.md, [column4.md](../terminal/column4.md) and [phasegrid.md](../terminal/phasegrid.md). Interpolation is available between table entries by Hölder.

## Averaging at fixed masks

Take the L2 opening comparison first as in extprice.md. Apply outer Hölder with weights u and a=1−u to the centered T₂ term and the response term. The second image price is u·images(2s/u,7) of halfpair.py, s=.096·54.25/10⁶. There is no image factor in the first branch. After dropping its unneeded indicators, the response term is taken on the earlier law. Use the fresh L2 proposal with factor 1.01, keeping the implications of passage. Denote rows 0 through 15 by C and rows 16 through 29 by D, and write c,d for the two independent mask tuples. Use complete.md after the fresh-proposal domination. Its simultaneous comparison releases **all 45** late Y=T₁ products, indices [65,110), with all other X₂ cells unchanged. Extend these products to the independent centered radix-16 grid. The combined density with 1.01 is at most exp(.013). We charge .013 once, rounding upwards since the response power a≤1. Earlier observations and any substituted auxiliary fields are integrated on their upper measure, without normalization by a success probability.

At fixed c and all remaining X₂ entries, separate the response by Hölder over **both** the D masks and the 45 grid products, with powers w/a,h/a, w+h=a. The first expectation contains the two low energies centered at 1024·9632 and λX, divided by w, the second the high bound sH*/h of schurtrace.md. Only the latter needs the D norm indicators. The pointwise high implication is used on passage and the low digit formulas are extended by residues to all proposals as in cohort.md. The C data are fixed independently of this Y grid. This uses the full comparison with unchanged remaining observations, not merely a marginal on Y.

For the low expectation, at fixed prospective masks use as donors only X₂ rows 24 through 28. Each is made entirely of independent digits of Y, including the partial products at the boundaries. Retain the other Y positions for now. Thus over all k the grid columns are independent with fixed translations. The direct bound for damaged.md also uses the additional Y positions of row 29 at k<192 and row 23 at k≥576 as donors, giving 640 columns with six donors and 384 with five. All these addresses follow from the formula in halfpair.md. Write x=31 times the number of donors. For the weak-lift estimate x=155 throughout, so each donor mask is common across all 1024 columns. Split the low and middle costs by Hölder with p=.09 on the low part and 1−p on the middle, conditionally on the masks and translations.

Write f_b(j)=j²−21.5+b(j+1/2), B=λ·.000104/s. After factoring s wᵢ out of the score at each plane, the bᵢ have |bᵢ|≤B and, for positive B, Σ wᵢ|bᵢ|/(224 B)≤f=.014163/(224·.000104). Here bᵢ is just the linear coefficient of that plane after factoring. For the low plane put t=s/(wp). Conditional on parity, all low digits in a column are independent and uniform within their parity classes, with independent fair parities within each aligned 32-position interval, by column4.md using any one donor. Hölder over the four intervals gives an upper log per column

    lower(t,B) = Σ_{d=1,2} (n_d/4) log max_{b=±B}
        [((mean_even exp(dt f_b))⁴+(mean_odd exp(dt f_b))⁴)/2],

where n₁=32,n₂=96. The maximum at the endpoints suffices by convexity. This holds for arbitrary translations.

## Middle digit

Use t=s/(w(1−p)). By convexity, a per-column moment at fixed masks is bounded by the wᵢ/224 weighted average of scalar expectations of exp(224t f_{bᵢ}(mᵢ)). Before taking Fourier coefficients, bound each scalar exponential by linear interpolation between b=0 and the appropriate endpoint ±B with weights 1−αᵢ,αᵢ, where αᵢ=|bᵢ|/B or zero for B=0. This step avoids assuming convexity of Fourier magnitudes.

On ℤ/256 the scalar function has middle digit j on the 16 consecutive positions from 16j−8 to 16j+7. Thus at frequency ν its Fourier magnitude is the normalized 16-point magnitude of the sequence exp(224t f_b(j)) at ν mod 16 times the normalized modulus of the 16 consecutive unit phases of frequency ν/256. It vanishes on nonzero multiples of 16. The checker uses upper roundings for the exponential, adding the full mean rounding error before using the nonconstant 16-point magnitudes. The shift in labeling the digit sequence only affects phase.

At position i let nᵢ count the x donor taps meeting singleton packing positions under the signed convolution. The sum Σwᵢ nᵢ is 56x since every shift gives 56. At h'=dist(ν,128ℤ) from 1 to 7 the absolute donor characteristic is bounded by G^((2x−nᵢ)h'²), G=.993612. At h'≥8 use .64^x. These are the one-site bounds of cohort.md with **single** masks, using one tap at each occupied site and the paired characteristic inequalities before packing. They hold at every fixed support and signs.

Separate the four h'=1 frequencies, keeping their phases in the weak-lift estimate. For other frequencies take absolute values, including the constant term less one. For each group compute the sum of these magnitude bounds at n=0 and n=x. At b=0 call the results b₀,b₁, and at the maximum over 0,±B call them c₀,c₁. The convex chord in n, then averaging the interpolation, bounds the corresponding weighted total by

    max_{z=0,1/4} [(3/4−f+z)b₀+(1/4−z)b₁+(f−z)c₀+z c₁].

Indeed one can increase αᵢ to have mean f since cⱼ≥bⱼ. With mean nᵢ/x=1/4, the mean of αᵢ nᵢ/x lies between 0 and 1/4. This proves middle(t,B,x,phase) with phase true on the four distinguished frequencies, false on the rest. In the direct bound take both groups in absolute value. Use log y≤y−1 on each positive column estimate.

For the weak-lift bound multiply by w(1−p) and sum over all columns. Including the low contribution this leaves a deterministic cost b plus a real sum V of signed phases. Write b,K for the two outputs of phase_terms. Conditional on the five donor masks, V is a combination of averages of the form

    (1/1024) Σₖ cos(θ + 2π ν z'ₖᵢ/256),

with nonnegative coefficients summing to ≤K. Here z' uses all non-donor terms. The coefficient and phase θ use only the donor masks and fixed score vector. In particular they are common across k. The bound just proved is on the donor-grid integral, at most exp((b+V)/w). There is no assertion that the realized digits are independent of the high estimate.

## Separating the phase and high prices

Let Z denote all earlier variables including non-donor grid positions. Write F(Z,c)=E_d exp(V/r), for a weight 0<r≤w. By concavity,

    (E_d exp(V/w))^(w/a) ≤ F(Z,c)^(r/a).

The high comparison G(Z,c) is the expectation over d and donor grids of the high exponential with the indicated D tests. Apply Hölder over Z,c to separate F^(r/a) from G^(h/a) at weights r/a and v/a, v=a−r. Thus after the outer power a, pay r log E F, in addition to b. For the direct estimate use r=0, no phase charge and the full deterministic low and middle bound.

In the high factor, at fixed grid first integrate d on the D norm indicators as in schurtrace.md. The resulting bound is uniform in the grid because A_C c is fixed. Integrate remaining grid positions at this bound. Before integrating c the power is h/v, so the second resolvent parameter uses denominator v. The high log cost is therefore

    v log Σₖ pₖ exp(M(eₖ)/v),

with M given by generaltrace.high(eₖ,w−r,h,1252000000), using the same D energy 80.3 million. The C bins and their earlier restrictions may be kept in this factor. Their probability bounds apply because the C rows contain no late Y position. After dropping the unnecessary earlier indicators their prefix is unchanged by complete.md. The root proposal and L1 law are those of generaltrace.md. In particular no uncharged late rank test is used to obtain bin masses. The program uses log p₁≤0 and log pₖ≤1.694−k for k>1, and the same 100-bin terminal cap. Add the deterministic center, opening and image costs as in halfpair.md.

## The phase integral on the weak lift

Fix the donor masks. Jensen reduces E F to one of the displayed cosine averages at coefficient K/r, increasing a missing weight by adding a zero term. Split by i₀=floor(k/16) mod 3 and use Hölder with weights 22/64,21/64,21/64 on the averages. Further use Jensen over uniform subsets of exactly 336 positions within each class. Each subset in the largest class need not contain 208 extra Y positions: there are 22 blocks in class zero, of which 14 carry the extra positions. Deleting at most one block's worth leaves at least 13·16=208. The other two classes already have 336 positions each and at least 208 such positions.

In a given class retain the Z₁ masks on rows r'∈[0,12) other than 6 with r'+i₀ divisible by three. Thus n=3,4,4 respectively. These involve only low Z₁ planes outside the forbidden columns of lowgrid.md. Also retain masks 23 and 29. Apply the exponential expansion and sign averaging of phasegrid.md with **no linear sign tilt**, hence use the tangent |cos x|≤3/4+(1/4)cos(2x). Discard all other absolute characteristics. When treating mask 23 or 29 there may be offsets from its cells outside the extra Y positions. Expand the product of nonnegative tangent factors into choices of cosine and orientation first. Integrate the independent extra Y digits at k≥576 or k<192 respectively before taking absolute values of these terms. All offsets have modulus one in the expansion and vanish from the upper bound. This uses the unchanged exterior in complete.md and the extension of all late products to a single grid. No independence between the offsets and the Z₁ grid is needed. Keep the nonnegative tangent factors for the chosen Z₁ rows intact. Now discard the earlier observations no longer seen and apply lowgrid.md to those Z₁ entries, costing at most exp(.07). This is a marginal use, retaining no other response planes. The chosen Z₁ letters are distinct over the positions in question.

Specifically, use the statistic T and restricted sums Tᵣ of phasegrid.md, counting 1 at multiplicities one and three, 4 at multiplicity two with equal signs and zero otherwise. The frequency in the cosines after the tangent is doubled, so all four aliases reduce to the same absolute bounds as frequency one. At a chosen mask site the uniform scalar characteristic check with A=.9747 gives z=3/4+A^Tᵣ/4 on singletons and y=3/4+A^(2Tᵣ)/4 elsewhere. If both members of a pair are chosen, one logical letter has twice the frequency, giving the required doubled exponent for each chosen site. Supports are averaged by the inclusion bound of l3/shape.md, giving

    y³¹(1+.246(z/y−1))³² ≤ ((1−.257)y+.257z)³¹ = H(Tᵣ),

by the same chord on [0,1/3] checked in checkphase(). The n grid rows pay H(T)^n. The two extra rows use disjoint position sets, hence pay at most H(T₂₃+T₂₉) by log-convexity and H(0)=1. Drop any excess positions, retaining exactly 208.

Write H(T)^n=Σ pⱼ A^(jT), H(T)=Σ qᵢ A^(iT). For t=K/(336r) let

    J(y)=1+t y+t²(1+y⁴)/4+t³ y/6+exp(t)−1−t−t²/2−t³/6.

This is the termwise upper sum over the multiplicities and signs at one position. Thus the price for each class, excluding the already mentioned density, is

    Σⱼ pⱼ J(Aʲ)^128 Σᵢ qᵢ J(A^(i+j))^208.

This is phaseprice before taking its log. All its coefficients are nonnegative. In particular it also dominates the dropped zero term. Use class weights as above, giving the combination (22 ph₃+42 ph₄)/64 in pair(). The numerical assertion checks each row of the table independently. This price covers only the stated linear term, with no factor of 4.896 implicit.
