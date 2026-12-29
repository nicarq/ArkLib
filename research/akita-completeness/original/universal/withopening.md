# Fourth-fold retries without a joint prefix and opening test

Use [closerfour](closerfour.md) on the original law for each fixed request, ordinary query and returned root proposal. Replace its condition that T be onto independently of the **joint** reading (P,D) by the two separate conditions of [nofar](nofar.md).

* T is onto on big slots [640,2560).
* T is independent of (P₀,D).

Here P is the first 640 big setup slots, P₀ the first 256, and D the formal root opening product. Keep the local extension on P₀ of [dshift](dshift.md), the rare compression, disjunction of squares and remaining hypotheses of closerfour. These suffice for the same two inequalities on C=A′∩{p₃≥1/40} with A′ the retained event of that note.

    P(C ∩ {p₄<1/200}) < 2⁻¹³⁰,
    E[1_{C ∩ {p₄≥1/200}} (1−p₄)⁴⁰⁹⁶] < 2⁻¹³⁷.

This removes joint independence for the high bands and D, with no new hypothesis or exclusion. It leaves the second condition above, and gives no price for missing the retained event. Run [withopening.py](withopening.py) after the checks in closerfour.

For strictness start with the example of dshift with unit columns 640+b, Boolean position 268 and h=0. The only openings occur on rows 700,…,704. All contributing chunks of D are in big slots 962,…,969. For each such i put a second unit at column i−706 in native row i−640, again using the coefficient 128 to the power of the column residue modulo five. The new units are outside the selected position of [openingEarly](../StockSource.lean) and all columns are distinct. Every column has at most one unit, so the root response has the same magnitude bound as in dshift. P₀ occurs in none of T,D,A. The exterior T map is onto and the affected T readings are masked by eight independent high slots, so T is independent of (P₀,D). Yet D is nonconstant and determined by T and P, which excludes independence of T from (P,D) since D is independent of P.

## A linear constraint on six high bands

The only use of joint independence in closerfour is the V weight on the earlier scalar prior. Write U=P₀ and H=P outside P₀. On the original setup marginal T,U,H are mutually independent and uniform. By taking a fixed linear section of the observations one can write

    D=L(T,U)+BH+R,

with R uniform on a subspace and independent of the three observations. We need only that rank B≤511. Condition on U,T,D. The mean of a function of U,H is a conditional average of its means given U,BH, since given these last two variables H is independent of T,R and hence of D. Thus its squared mean modulus integrated over U,T,D is at most the squared mean modulus given U,BH integrated over U,BH. If using only a subset of the bands of H, the other bands may also be given before applying this inequality, with B restricted to the selected bands.

Use V and x of [tilt9](tilt9.md). Assume at least one of the seven rows 16,…,22 of X₂ is structurally active. For every fixed nontrivial additive character χ of the eight V outputs we prove

    E |E[χ(V) | U,T,D]|² < 2⁻⁸⁰⁰⁰.

This estimate uses no independence of T from (U,D). It concerns the unrestricted original setup, with no selection.

For fixed U form the matrix of the seven packed rows, with 1024 ordinary cells per row, as in [grouped](grouped.md). Write W for its column space on the two ordinary signs and W′ for the projection on the first six rows. Use dimensions over the respective degree-64 sign fields. Write e,d for the sums of the two dimensions in W,W′ respectively. The high products in Y₉ are the linear readings

    y=M H ∈ S=W² × (W′)⁴.

The first two copies use bands 4 and 5 and the last four use bands 6,…,9. The other products in Y₉ use U alone. In particular χ(V) is a unit phase depending on U times χ(V′(U,y)) from just the selected high products. For **fixed** S independent of U and any fixed additive character ψ on S,

    E_U |E_{y uniform in S} χ(V′(U,y)) ψ(y)|² = 1/|S|.

Indeed two unequal tuples give different packed cells at some offset in Y₉. The difference of that short cell is a unit by the two signs and the short coefficient bound. An independent key cell in U at this offset of a nontrivial output component makes the off-diagonal character average zero. The diagonal gives equality. This is the hash argument of tilt9, also valid for a fixed subset of bands.

## Summing the opening frequencies

First suppose d≥3. At fixed U, Parseval on the image of B gives

    E_{BH} |E[χ(V) | U,BH]|²
      = Σ_λ |E_H χ(V) λ(BH)|²,

over at most q⁵¹¹ characters λ. Each term vanishes unless λB is trivial on ker M. When it survives, λB induces a character ψ on S. We can specify both S and this ψ with a short list of data even though they may depend on U.

Choose bases of W on each sign using columns of the seven-row matrix. Start with one common nonzero column, possible because a nonzero short column projects nontrivially on both signs. Extend separately on the signs, listing the first sign and then the second after the common column. The dimensions fix the lengths. Thus at most e−1 columns are needed. List each column's position and its seven unprojected packed cells, at cost at most 10+7·512 bits per column. This determines W and W′. It also specifies a section S→H of M. In each band, use the listed columns on the relevant sign to express each label, taking a deterministic subbasis after projection for W′. Place its coefficients at the listed positions of that band on that sign. Combine signs by the Chinese remainder isomorphism. Therefore for fixed λ the induced ψ is determined by the list alone, by composing λB with this section.

Bound by the sum over lists and use the hash identity on the unrestricted U for each list. At fixed sign dimensions the price is at most

    2^((10+7·512)(e−1)) q^(511−64(2e+4d)).

There is no second factor q⁵¹¹. Parseval prices the **mean square** over BH, and the section is used only to identify each surviving term. The sign dimensions increase by zero or one on appending row 22.

## One-dimensional cases

If some row in 16,…,21 is structurally active choose one such row in advance. Otherwise choose row 22. Its probability of being zero is at most q⁻¹⁰²⁴ by grouped. Outside that exception, when d<3 and the chosen row is among the first six, both dimensions of W′ are one. Use just the last four bands, fixing the other high bands, so the selected label space is (W′)⁴. When only row 22 is active use bands 4 and 5 with two independent ordinary labels. In either case on each sign the chosen row coordinatizes the label in every selected band.

Except on a further U mass at most 12q^(511+64−1024), these labels are uniform even given the B reading on the selected bands. Indeed otherwise a nonzero dual of the label space pulls back into the span of B. Restrict to one band and one sign with nonzero component. In the chosen coordinate the dual is a field trace against a nonzero sign scalar. For each of at most q⁶⁴ such scalars, at most q⁵¹¹ projected row vectors are possible by nondegeneracy of the trace pairing. Projection determines the whole row and all its pre-expansion words by grouped. Each fixed row has mass at most q⁻¹⁰²⁴. This argument does not condition on the one-dimensional case.

The remaining hash estimate uses at most 2^(6·512) possible spaces W′ since one unprojected short column spans on both signs. For row 22 alone there is just one space. The selected labels are now uniform conditional on U and the unselected bands and B reading, since these bands are independent before taking B. Their mean-square bounds are respectively 2^(6·512)q⁻⁵¹² and q⁻²⁵⁶. The script sums these bounds with the preceding prices, proving the mean square inequality.

## Applying the estimate on the positive prior

For 0≤v≤.000224 use the positive upper polynomial of tilt9 for exp(vx), of degree 448. At each frequency take as a common bound the sum of the absolute transforms of the individual polynomial terms at v=.000224. These dominate the coefficients at every smaller rate, and their sum is below 2²⁶⁰⁰ by the same power-by-power Wiener estimate there. By the triangle inequality in L² the sum over nonzero frequencies of these bounds times |E[χ(V) | U,T,D]| has norm below 2⁻¹⁴⁰⁰. Outside one set of (U,T,D) of mass below 2⁻²⁷⁰⁰ it is at most 2⁻⁴⁰. The constant coefficient is bounded by the independent field-grid price of tilt9 with factor 1+2⁻⁴⁰. Thus on the good set

    E[exp(v(x−8·115248)) | U,T,D]
      ≤ (1+2⁻³⁹) η¹⁰²⁴ exp(−8·115248v) M₃(v)⁸.

The centered grid moment is at least one. If all rows vanish structurally the inequality is automatic. At zero rate use one with no density.

Use [highfull](highfull.md) through the signed expansion and the late defect estimate, retaining its x cutoff and the capped scalar. On the positive constant term with the late uniforms available, restore the B₀ comparison of closerfour and project from the original P,T,D,A marginal with an independent B₀. The required observations are just those in closerfour. Keep the x cutoff and capped scalar through this step. Before uncapping, the contribution of the bad set just proved is bounded by 2⁻¹⁹⁰⁰ using highfull's 2⁴⁹⁹ and 2¹⁷⁹, even allowing 2¹⁶ for the earlier prospective and grid factors. This is relative to the separate constant coefficient of the Z polynomial. It fits the same 10⁻⁷ allowance. No indicator of this set was inserted into a signed expansion or before the earlier substitutions.

On the good part use the unclipped positive bound, dropping the x cutoff. Regard the centered V tilt restricted to the good set as part of the measure. Its (U,T,D) marginal is dominated by the displayed constant times the original marginal. No assertion is made with A held. Equivalently take that constant times the original marginal of (U,T,D) and an arbitrary conditional law of A, namely the conditional law on the tilted measure wherever its mass is positive. Extend it by the original law on zero-mass fibers. All remaining independent substitutions and prospective draws still use their independent laws. This gives domination of the entire remaining positive integral before any Hölder step.

Finally T is independent of (U,D) by the retained second condition. The last scalar argument of closerfour now runs with U instead of P, independent substituted B₀ and the same freedom in A. In particular [projectedmean](projectedmean.md) omits precisely the offending summand, [rawlinear](rawlinear.md) prices the omitted part with the prospective masks before the T grid, and the phase and bin arguments avoid the same quotient. The last seven-row averages use unrestricted U. No V factor remains inside those arguments. Untilted branches and earlier failures use the same marginals without any good-set restriction. This proves the claimed replacement at the same prices on the same retained law.
