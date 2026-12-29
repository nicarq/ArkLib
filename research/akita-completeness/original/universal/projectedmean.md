# Averaging the projected raw L1 response

Use the weak lift and the positive comparison for the Z₁ marginal in [rawlinear.md](rawlinear.md). Retain its external grid and stopping factors, coverage assumptions and other marginal charges. Write Q_Z for the contribution to Q of rows 0 through 11 of X₂, with high digit extended by the integer identity. At any prescribed input and root mask take n=65 or an upper bound on the number of nonzero early rows of X₁ as in [activity.md](activity.md). The conditional grid integral over T₀ and the prospective L1 masks satisfies

    log E exp(t Q_Z) ≤ price(t,n).

For n=65 the upper bounds at t=1,1.5,2,2.5,3 are 2.50,4.41,7.37,13.22,27.19. Run projectedmean.py alongside the rawlinear checks. This is a replacement for zprice in a projection estimate. The scalar and matrix costs outside that marginal require separate arguments.

## Shift and packing estimates

Use physical packing P and L of [maskaverage.md](../terminal/maskaverage.md). Set G=LP. Let S be the signed stride-16 shift on 2048 coordinates. Let Jx be G applied to the sum of the sixteen consecutive 128-vectors of x. The two estimates used below are

    ‖Gv‖² ≤ .291 ‖v‖∞²,
    Σ_{j<128} ‖J Sʲ x‖² ≤ 2048 H ‖x‖∞²,
    H=.987+(2.092−.987) 2/(128² sin²(π/256)).

All vectors in these two inequalities are real. Write ξ=exp(πi/128). In the first inequality normalize to the unit cube. The squared Fourier multipliers of L are 16|g(ξʰ)|² for odd h. Use .001446 for h=±1 modulo 256 and .000087 elsewhere. For the first pair the spectral energy of Pv is |(Pv)(ξ)|²/64. Bound the modulus by maximizing the directional projection over 512 equally spaced directions in a half-circle and dividing by cos(π/512). Each directional maximum is the sum of absolute values of projected columns. The checker calls the resulting upper bound on the energy z. Since ‖Pv‖²≤224, the first estimate follows from z·.001446+(224−z)·.000087<.291.

For the second estimate, split x into sixteen lanes and take their signed Fourier transforms

    v_h(b)=Σ_{k<128} x_{16k+b} ξ^(−hk),      0≤b<16.
    (E_h v)_{16k+b}=ξ^(hk) v(b),            0≤k<8.
    J_h=G E_h Σ_{a<16} ξ^(8ha).

By inversion the shifted J outputs are inverse transforms of J_h v_h, up to direction of shift. Thus the left hand side is Σ_h ‖J_h v_h‖²/128. For h≠±1 modulo 32, the geometric sum has modulus 1/|sin(πh/32)|. Use ‖E_h‖²=8 and ‖G‖²≤2·.001446 to get ‖J_h‖²≤.987. For the remaining h the checker bounds ‖J_h*J_h‖_F by 2.092 for h=±1 modulo 256 and .987 otherwise. For a real unit-cube lane, |v_1(b)|≤1/sin(π/256). Indeed the maximizing signs for any direction select a consecutive half-circle of the 256 roots of unity, whose sum has this modulus. Hence the first pair contributes at most 2/(128² sin²(π/256)) times 2048 to the input energy. Parseval gives the second estimate.

In grams() the trig enclosures use denominator 10²⁴ and width ≤10⁴ units. The coefficients of g obtained by applying Pᵀ to the cosine sums in [linear4.md](../terminal/linear4.md) have absolute errors ≤2·10⁻¹⁸ after rounding. Each is below .001 in magnitude before adding the error. Thus each real component in an odd-root evaluation has error below 3·10⁻¹⁶, covered by the 10⁻⁸ margin after weighting and squaring. For J_h each real component has error ≤128·16·10⁻¹⁸+128·8·10⁻²⁰<3·10⁻¹⁵. Hence the Frobenius error is below 10⁻¹¹. The 10⁻⁷ margin on the computed Gram norm covers this by the triangle inequality and ‖J_h‖<2 for the computed matrix.

## Move the raw terms before splitting the integral

Outside columns 129 through 140 keep the entire response as in rawlinear.md. In the twelve omitted columns, all in row 6, retain also the raw contribution z₁/256 except for the summand from X₁ row 109. Use this enlarged vector of projected means with row j divided by √s_j, where s₆=.45 and all other s_j=1. Call the result U. The remainder on row 6, before scaling, is the periodic plus constant part D of rawlinear.md and a raw summand R from row 109. The identity of the three digits gives

    Q_Z ≤ ‖U‖² + ‖D+R‖²/.55,
    ‖R‖ ≤ √.291 · 12·4·31/(64·256) < .05.

The last bound uses just the size of each omitted quotient digit and the fixed mask weight. No law for the quotient conditional on T₀ is needed.

Use the I₀ comparison at the end of [center.md](../terminal/center.md), keeping prospective L1 masks fixed with no T₀ digits exposed. All non-T₀ entries needed by U are fixed. A retained raw-only scalar has proxy ≤44·31·83/(4·256²)<1 by the bounded differences argument there. The other scalars retain the proxy 103 including splits. The incidence bound 62 still applies since the remaining raw terms use only the same digit and carry incidences. For row 6 count 10 columns at full weight and 12 at 1/103. Their weighted count divided by .45 is below 23. Other rows have at most 22 columns. The proxy of U−E[U|I₀] therefore has norm ≤.0081 and trace ≤.17 as in rawlinear.md.

Decompose the conditional mean as m+e+W, respectively the constant term, the residual periodic means and the projection of the raw response on replacing T₀ letters by their means. We have ‖m‖²≤.345 and ‖e‖²≤.286. In row j write l,b,h for the counts of included low, middle and high roles outside the twelve omitted columns. The constant term is L(M₀)(l+b−17h/256)/(64√s_j). For the residual use the .0001 and .827 absolute average bounds at each logical index from rawlinear.md. The first estimate on G gives a squared bound

    .291 (.0001(l+h/256)+.827(b+h/16))²/(64² s_j).

For W, let x_rj sum the mean X₁[r,c] vectors over the m_j columns contributing a high role to row j, including the twelve omitted columns with the row 109 summand set to zero there. In each column at most n+1 nonraw rows have magnitude at most four and each of 44 T₀ rows has mean magnitude at most 1/2. Cauchy over the columns followed by summation over r gives

    Σ_r ‖x_rj‖∞² ≤ m_j²(16n+27).

The block from mask r to output row j has columns J Sⁱ x_rj/(1024·256√s_j). The .2625 directional proxy of [shape.md](../l3/shape.md) and the second shift estimate give a proxy for W whose trace and operator norm are both at most

    .2625·2048 H (16n+27) Σ_j (m_j²/s_j)/(1024·256)² ≤ T=.095(16n+27)/1067.

## Integration

At an included tilt t put K=t/(1−.0162t), with both denominators below positive. Gaussian linearization over T₀ costs .17K+K‖m+e+W‖² in the exponent. Use Young with weights p and 1−p on m+W and e. Integrate the prospective masks by Gaussian linearization, giving a log bound

    K(.17+.286/(1−p)+(.345+T)/(p−2KT)).

Minimizing over 2KT<p<1 gives included(t,n) with the last two terms replaced by (√.286+√(.345+T))²/(1−2KT). This step allows arbitrary dependence of e on the masks.

For the original tilt t split U and D+R by Hölder with weights 1−f and f. Put y=t/(.55f). In the second integral use Young on D and R with weights h and 1−h. Its log costs at most polynomial_log(⌈4y/h⌉/4)+y·.05²/(1−h), using the marginal polynomial bound for D from rawlinear.md. The checker minimizes the sum of the two weighted log costs over finite grids.

## A diagonal bound for opening lanes

For the same G the diagonal D with repeating entries (1798,3338,2596,1448)/10⁶ satisfies GᵀG≤D and tr D=.29376. Indeed the entry error for G in grams() is ≤16·10⁻¹⁸, hence the operator error is below 3·10⁻¹⁵. The true operator norm is below one, so the Gram error is below 10⁻⁹. In diagonal() subtract 10⁻⁹I and the computed Gram from D. Clear the scale and take Schur complements in order. The divisions round each entry of the complement up by less than one, so an additional subtraction of 128I gives a lower matrix by the absolute row-sum bound. Positivity of every pivot proves the claim by induction back through these complements.

In the opening estimate of rawlinear.md take Jensen weights Dᵢᵢ/tr D across lanes in place of wᵢ/224. The same point marginal argument applies to each lane. This permits replacing d·224 by .29376 in the exponent h, equivalently calling opening() at the old tilt multiplied by .29376/(d·224). With unequal opening rates, still take weights across openings proportional to their rates as in activity.md.
