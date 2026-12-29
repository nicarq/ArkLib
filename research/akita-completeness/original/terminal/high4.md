# High digits in an outer mixed norm

Use the variant comparison and 11 ordinary T₁ donor rows as in donor4.md. Work at fixed earlier row entries, prospective L2 masks, point and prospective L3 masks. At any j the two high positions among rows 0…5 have indices k and k+512 for one k<512. Use the unbounded integer h=(z−l−16m)/256 as in ../l3/earlier.md. The two 128-vectors h come from independent T₁ grid cells, conditional on all fixed translations. Other positions are not used in this local inequality. In particular one may apply this after inner integrations replace low and middle vectors by translations. No independence before the mixed-norm step is presumed.

Write Mᵣ=√w Cᵣ P for the L3 map, and for i=1,2 let Wᵢ=Mᵣ(hᵢ−E hᵢ) for the relevant r. Let x include both high means and all remaining deterministic translations. Use L for a bound on the squared operator norm of each relevant Cᵣ and K for the maximum over odd roots of the sum of squared L2 mask evaluations in the varying input rows per position. For K one may also take the maximum over all 14 masks in rows 16…29. Use the overlap and signed-autocorrelation tests of ../l3/earlier.md on the 11 fixed donors, and the occupancy test below. Those tests cost <2⁻¹⁵⁵ and exp(−100) on the prospective L2 law respectively, before earlier comparisons. L and K themselves are **not** priced by those costs.

For L≤200, K≤1000, ‖x‖≤10000 and 0<t≤.0000008 the implication is

    E exp(t‖x+W₁+W₂‖²)
      ≤ exp(t [1.01242 ‖x‖² + 2·7131 + 12.694 (κ₁+κ₂)]).

The two κ quantities are defined below. With ‖x‖≤8000 the multiplier can be replaced by 1.00919. These are conditional prices. In particular neither L≤200 nor K≤1000 is a uniform bound. Run python3 -B high4.py beside the original terminal scripts. cost takes other bounds too, subject to its positivity requirements and K≥341. Its arguments t and the constants that are not integers should be exact fractions.

## A covariance bound for the rounding error

Put e=(−l−16m−8.5)/256, a translated and possibly reflected centered sawtooth on ℤ/256 with amplitude 255/512. Its nonconstant Fourier magnitudes are A(k)=1/(512 |sin(πk/256)|) by first differences. By second differences its square has nonzero Fourier magnitudes ≤2A(k)², with constant term <1/12. Let G=.993612 as in ../l3/earlier.md. The script uses the bounds

    Σ A(k)<P=1.806,    Σ 2A(k)²<.17,
    A(r)+A(128−r)≤u,v,w=.1612,.0816,.0551 respectively for r=1,2,3.

For the 11 donors form the concatenation B of C'P with C' their L2 negacyclic multiplication matrices. Put nᵢ=(BBᵀ)ᵢᵢ and gᵢⱼ=(BBᵀ)ᵢⱼ. Then nᵢ=682−sᵢ, with sᵢ the total support count hitting the 32 singleton positions. Require sᵢ≤218 for each i, so nᵢ≥N=464. Its failure probability on the prospective masks is ≤128 ρ¹¹ ((3+c)/4)^341/c^219 for c=21/4, ρ=binom(128,31)/2^98. Extend each support sum to the full shell and apply the elementary symmetric mean inequality at the 32 special positions with weight c. The bound is <exp(−100).

Additional varying donors can be fixed as translations for all the following uncentered estimates. Use the character damping argument of ../l3/earlier.md over the 11 donors, so a single residue of magnitude one modulo 128 costs at most G^N, residue at least two costs G^(4·341) and frequency 128 alone vanishes. Thus

    |E eᵢ| ≤ 2u G^N + P G^(4·341) < .52−255/512,
    E eᵢ² ≤ D₀=1/12+.102 G^N+.17 G^(4·341).

In particular ‖e−E e‖≤.52√128, and |E hᵢ−E zᵢ/256|≤.054.

For i≠j consider E eᵢ eⱼ. First take the four sign choices of frequencies of residue magnitude one modulo 128. Each product after summing lifts has coefficient sum ≤u² for a fixed sign choice. Their squared costs are at least nᵢ+nⱼ±2gᵢⱼ by the packing identity. Indeed the entries before Pᵀ have absolute representatives modulo 128 at most two, and actual lifts can only increase the small sum/difference costs used here. Each cost is also ≥410 by the unweighted bound 2·341−2·136 of earlier.md. Put z=nᵢ+nⱼ≥928. Interpolate G^(z+2g)+G^(z−2g) as a convex function of g² between zero and (z−410)²/4, using its positive cosh series. The resulting upper bound for these terms is A+B' gᵢⱼ² where

    A=4u² G^(2N),
    B'=8u²(G^410+G^(4N−410))/(2N−410)².

For clarity the remaining terms with overlap at most c are bounded by

    J(c)=2b(P·14⁻¹¹+.004G^341+P G^(4·341))+b²
          + P² G^(16(341−c)) + 4w P G^(10(341−c))
          + 8uv G^(5·341−4·136) + 4v²G^(8·341−8·136),
    b=1/512.

If one frequency is 128, an actual other magnitude 1,2,3 leaves at least one packed coordinate within six of 128 on each donor. This follows from the odd support of a single output site. Each such coordinate contributes at most 1/14 by the sine bound. Other frequencies of residue magnitude one have coefficient sum ≤.004. For the other nonzero residues use the unweighted cost, and for both 128 use b². If neither frequency is 128, a residue magnitude ≥4 pays the unmatched cost 16(341−c). A magnitude 3 with any other nonzero residue pays at least (9+1)(341−c) by counting unmatched sites on both sides. For magnitudes one and two, or both two, use the autocorrelation lower bounds as in earlier.md.

Since ‖BBᵀ‖≤2K, Σ_{j≠i} gᵢⱼ²≤nᵢ(2K−nᵢ)≤z₀(2K−z₀), where z₀=min(K,682). The absolute row sums of E eeᵀ are therefore at most

    D₀+127A+126J(197)+J(239)+B' z₀(2K−z₀)
       ≤ V=.138+.000000057 z₀(2K−z₀).

This bound applies after averaging additional translations too. Cov(e)≤E eeᵀ in PSD order, so it has operator norm ≤V. The assumptions used no independence between rounding and the raw integer.

## The joint estimate

Split Wᵢ=Uᵢ+Rᵢ with Uᵢ=Mᵣ(zᵢ−E zᵢ)/256, Rᵢ=Mᵣ(eᵢ−E eᵢ). Use D=4L, S=D·128·.52² and τ=85/4. Then

    ‖Rᵢ‖²≤S,    E‖Rᵢ‖²≤12152 V,    Cov(Rᵢ)≤D V I.

The raw linear vector Uᵢ has a subgaussian proxy Σᵢ bounded in operator norm by D d with d=2Kτ/256². In fact if f runs over all 128 unit odd Fourier vectors, let Kᵢ(f) be the sum of the varying L2 mask squared magnitudes at that frequency. By PPᵀ≤2I one can take

    Σᵢ=(2τ/256²) Σ_f Kᵢ(f) (Mᵣf)(Mᵣf)*,
    κᵢ=Σ_f Kᵢ(f) ‖Mᵣf‖²/12152.

Here tr(MᵣMᵣᵀ)=12152, and tr Σᵢ=12152·d·κᵢ/K.

Put U=U₁+U₂, R=R₁+R₂. Let α=.6, A₁=1+α, B₁=1+1/α, C=2.5, q=C/(C−1). Use ‖U+R‖²≤A₁‖U‖²+B₁‖R‖² and apply Hölder with C on exp(t(2x·U+A₁‖U‖²)) and q on the analogous R term. The U term, after its power and Gaussian comparison, costs in log

    t [ A₁·12152 d (κ₁+κ₂)/(K(1−z)) + 4tC Dd ‖x‖²/(1−z) ],
    z=4t C A₁ Dd.

For the R term complete the square at x/B₁, subtracting tq‖x‖²/B₁. Use the following estimate twice for a deterministic vector y and one centered residual Rᵢ at tilt b. Let Z=2b y·Rᵢ, W=‖Rᵢ‖²≤S, s≥2b√S‖y‖, h=exp(bS), g=(exp(s)−1−s)/s². Pointwise

    exp(Z+bW) ≤ 1+Z+h g Z²+(h−1)(W+W Z)/S.

Indeed first majorize exp Z by the nonnegative Taylor quadratic, then use the secant majorant on exp(bW). With η=.1, W Z≤ηW+S Z²/(4η), hence

    E exp(b‖y+Rᵢ‖²)
      ≤ exp(b [ (1+4bDV(hg+(h−1)/(4η))) ‖y‖²
                 +(1+η)(h−1)·12152V/(bS) ]).

The first application conditions on the other residual with ‖y‖≤‖x‖/B₁+√S. The second has y=x/B₁ and the increased tilt. Division by q and subtraction of the completed-square constant give precisely the iteration in cost(). The conditional estimates depend monotonically on the chosen positive upper bounds. There is no truncation on the integer quotient.

## Total trace cost and the translation bound

When these estimates are applied with outer weights sⱼ/t for sⱼ=T cⱼ from column4.md, Σⱼ 2sⱼ≤T(800+224·1.119)=r. Use the actual per-position costs rather than bounding κᵢ by K. Enlarge Kᵢ(f) to the sum for all fourteen L2 masks. Conditional on the L3 masks and the choice of the donor face design, all κ values occur linearly in the resulting upper bound. Combine their weights, padding their total to r if necessary. For the 64 conjugate representatives the resulting probability weights p_f have maximum ≤2D/12152. They depend only on L3 masks and positions, not on L2 masks.

Use Hölder with power H=20 on this trace factor against the remaining expectation over prospective L2 masks. The latter consequently needs power 20/19, which is a real remaining cost. To bound the H-th moment of the trace part only, drop K restrictions and keep the fourteen masks under their original independent prospective law. The subgaussian and Fourier argument in signed4.md gives for b the trace coefficient per high position, τ₀=33.6, a=Hrb and p=a τ₀·2D/12152<1,

    log E exp(a Σ_f p_f K_all(f)) ≤ −14 Σ_f log(1−aτ₀ p_f)
      ≤14 a τ₀ (1+p/(2(1−p))).

After the H-th root, including the fixed residual term, the total high log price is <1.375 at T=97·10⁻⁹ for the indicated caps. The code also prints the individual trace and residual coefficients if another treatment of the L2 masks is desired. This step bounds only the trace contribution. It does not drop any dependence of the remaining integrand on L2 masks or establish the separate K restriction.

For an example giving ‖x‖≤8000 assume all twelve squared L3 mask norms ≤200. Let the weighted norm of the two fixed-mean L2 raw columns be ≤17000, as in the paired overflow test of projection.md. Use full means for the varying T₁ cells. If the comparison first fixes only the original eleven means, extension to the extra free T₁ cells costs at most a factor of two in that paired overflow probability on the comparison grid. In fact conditional on fixed other data, those extra centered digits add a symmetric vector v to the new mean y. For ‖y‖>17000 the event ‖y+v‖>17000 holds whenever y·v≥0. This argument requires the comparison-grid estimate of overflow, not a bound conditional on selection.

Use two middle means bounded by 1.2 pointwise, two low means −1/2, two high means as above, at most one unaveraged O₂ cell with raw magnitudes ≤8, and at most five further means of magnitude ≤1/2. If no such opening cell is present, the same upper estimate applies. The triangle inequality gives

    ‖x‖ ≤ 2√200 (√2·17000/256+2√128·.054+2√128·1.2+7√32+√8192) <8000.

This example assumes substitutions of means without additional deterministic shifts. If other inner bounds change those translations the 10000 test can be applied directly instead.
