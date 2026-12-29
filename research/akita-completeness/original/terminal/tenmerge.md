# Integrating the ten remaining openings in the original split

Use rowtier.md with the actual 64-product split, the same comparisons and matrix hypotheses, rate ceiling λ≤24.1 and trace price 10.24. Replace the event U+Δ+229712B≤1166000 by C₃≤0 and the following test of X₃ rows 0 through 9 only. Here Δ is the upper charge for C₃ in onerow.md. The probability of reaching X₄ under these conditions with E₄≥25033103 is below exp(−92.4), apart from the same external comparisons and exclusions. In particular no B₃,V₃ rank is used for the 41664 suffix cap. The new test precedes the L3 opening point and mask. Its incidence is a separate question. This proof applies to any input satisfying the hypotheses and is a written argument with arithmetic checks.

## A deterministic test

Use q=2³²−99, K the degree-four field and Q=q⁴. Write ρ for the nine uniform independent K axes of the actual L3 point. A regular point has axes 6,7,8 all outside {0,1}. The ten opening rows before decomposition have 1280 physical prime-field words. For each nontrivial additive character supported on at most 36 of these words pull it back as ψ(F(ρ)), where ψ is the standard nontrivial trace character of K and F is multilinear. This uses the packing and trace pairing in images/partial.md as in bias.md. Require its regular-point expectation to have modulus at most 2⁻¹⁸⁸. On each of the six faces fixing one of axes 6,7,8 to 0 or 1 require the corresponding nontrivial characters of at most 12 words to have modulus of expectation at most 2⁻¹²⁴. These latter expectations use eight unrestricted uniform axes.

At each test separately one may drop identically zero words on its domain. Append fresh independent uniform prime words there for the analysis. They increase the energy pointwise and kill every character involving one of them. A sufficient face test is that F on that face is nonconstant for every required character. Summing on an axis where the derivative is nonzero costs ≤7/Q by the polynomial zero bound. This can be checked by linear rank at the Boolean vertices. On regular points the following algebraic alternative is sufficient for each character, with the triple allowed to depend on the character.

Choose distinct axes x,y,z from 0 through 5. Write the coefficient polynomial as

    F=a xyz+b xy+c xz+d yz+e x+f y+g z+h

with the coefficients in the remaining six axes v. Require a nonzero as a polynomial. Put A=a z+b, D=c z+e, E=d z+f. Require A,D coprime as polynomials in z,v after removing factors vᵢ and 1−vᵢ for i=6,7,8. Alternatively it suffices that there is no common irreducible factor of A,D,E after the removals. Finally require the rational function

    (ae−bc)(af−bd)(ag−cd)/a⁴

to be nonconstant. Another sufficient case is that F has an unrestricted axis whose coefficient is nonzero everywhere on the regular domain.

To verify the triple test, integration in x,y when A≠0 gives Q⁻¹ times the phase with argument gz+h−DE/A. When A=0 the average vanishes unless D=E=0. The probability of simultaneous zeros is at most 2·7³/Q² before the small conditioning on v, by the following elementary argument. After removing the indicated factors, use A and one constant linear combination of D,E coprime to it. Such a combination exists since each irreducible factor forbids at most one projective choice. If either polynomial is a nonzero constant there are no simultaneous zeros. Otherwise choose a direction where their two highest homogeneous parts are nonzero using the zero bound, and use that direction as last axis on the full uniform space. The leading coefficients are then nonzero constants. The Sylvester determinant is nonzero by coprimality over the fraction field of the other variables and has degree at most 2·7² by its expansion. Its vanishing is necessary, and for each remaining fiber there are at most seven roots in the last axis. For the tighter constant needed below one may use degree 7² instead, since a determinant term for degrees m,n uses n coefficients of the first polynomial and m of the second with total univariate index mn, by summing the pivot column indices and subtracting row shifts. Its total degree in the other variables is at most 2mn−mn.

On a≠0 translate z to z+b/a. Up to a constant the resulting phase on the punctured line is

    (ag−cd) z/a − (ae−bc)(af−bd)/(a³ z).

Outside the zeros of the numerator factors a scaling gives the sum K(t)=Q⁻¹ Σ_{z≠0} ψ(z+t/z), with t the negative of the displayed ratio. The excluded v for a and the factors cost at most 42/Q before conditioning, multiplied by Q⁻¹ for this branch. Every fiber of t has probability at most 36/Q before conditioning by the polynomial zero bound. Orthogonality gives Σ_t |K(t)|²=(Q−1)/Q. Cauchy therefore gives at most 6/√Q for its mean modulus on this part of the original full v space. The combined expectation on regular points is at most

    (Q/(Q−2))³ (6/Q^(3/2)+(42+343)/Q²) ≤ 7/(Q·2⁶³)+700/Q² < 2⁻¹⁸⁸.

No bound on an individual Kloosterman sum is needed. The triple test is only sufficient. In particular sparse windows inside one face by themselves do not prove it. A product F_low·F_high can agree with arbitrary data on that face and have a large constant contribution where a high factor vanishes.

## Three ranges of the energy

Here U is the sum over the ten rows. On regular points use bias.md with n=10, σ=12000, degree 18, error 2⁻¹⁸⁸ and double nodes −4 through 4. The same Hermite proof gives

    E 1{U≤1650000} exp(s(U−1166000)) ≤ 1.033

through s=92·10⁻⁶ by interpolation. On each exceptional face the degree-12 polynomial with half-integer nodes −2.5 through 2.5 gives Pr(U>1430000)<2⁻³⁹. The additional charge at or below 1430000, including the possible one-Boolean fallback, is at most (6/Q) exp(s(1430000−1166000+229712)). Multiple Boolean axes still use the original common endpoint exclusion.

For x>1376667 use the smooth digit majorant of finish3.md on regular points. Its total center is at most 826000·10/6, and its centered Fourier absolute sum at most 2500000. The variance and absolute bounds per word are unchanged. Thus

    T(x)=min_{m=32,34,36} (M_m+2⁻¹⁸⁸ 2500000^m)/(x−1376667)^m

bounds Pr(U≥x), with M_m the independent moment upper bound of tail3.py on 320 single and 960 double words. In particular the union of regular U≥2300000 and exceptional-face U>1430000 costs below exp(−95.3) on a bounded event before any L3 comparison or admission multiplier. The test and U use actual exterior data and a fresh point at that step.

For a regular range [a,b) above 1650000, use exp(s(a−1166000))T(a) plus the upper sum of T(x) against the increases of exp(s(x−1166000)) in steps of 2500. This is integration by parts with a decreasing tail bound. The ranges used here are all above 1166000, so the maximal allowed tilt suffices. Combining [1650000,1950000) with the Hermite result and the retained faces costs at most exp(.05) at any s≤92·10⁻⁶. The remaining regular range [1950000,2300000) costs at most exp(−14.90) at s=70.2·10⁻⁶. This last upper bound also holds for smaller tilts. Run tenherm.py with the dependencies of bias.py and tail3.py.

## Combining with the split

Use rowschur.md at each fixed endpoint, keeping exp(s(U−1166000+229712B)) outside the donor and rounding estimates as in finish3.md. First use the comparison of the 64 donors with rows 0–9 retained. No endpoint test uses their digits. Use the weighted site count of mixedcost.md in the combined grade-8 tests for rows 10,11 as in splitprice.md. For the lower range use the steps and rates of rowtier.md unchanged. In the upper range change the grade-8 step to 78, with its own corresponding combined tests. This is a partition determined before the prospective L3 mask. The bound is uniform in each endpoint and the marked-row estimates only use the exceptional mask probabilities, unchanged by the step choice. In grades 1–7 the same estimates on both ranges permit adding the endpoint factors, at most exp(.051) together. Other common exceptions use the same clip and point tests, each charged once. The independent L3 point is integrated before the earlier trace moment. No independence of U from that earlier trace is required.

The grade-8 negative logs before the endpoint factors are at least 95.4 and 81 respectively. Use rowtier.md in all other grades. Run tenmerge.py with weightedgrid.py and the earlier dependencies. It checks the sum including the outside tail and 40 exp(−108) by rational upper bounds. As in rowschur.md the integrated positive-part variant of the trace is valid provided the same reference applies in each range.
