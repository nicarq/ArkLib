# Moving the linear multipliers on unused masks

This uses exactly the hypotheses on the honest experiment, scalar statistic χ, image branches and exclusions of [variablephase.md](variablephase.md). The sign of the scalar is unrestricted. No condition on the rank or pattern of F occurs. The estimates retain V at the same separate charge as [linearcombo.md](linearcombo.md). This is only a bound on the scalar moment.

Run payphase.py with its earlier checkers. The following entries bound the average of the two branch log prices in natural units.

| abs(λ) | 0.50 | 0.80 | 0.90 | 1.00 | 1.05 | 1.10 | 1.15 | 1.20 | 1.25 | 1.30 | 1.35 | 1.40 | 1.50 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| price | 8.01 | 9.51 | 10.13 | 10.82 | 11.20 | 11.59 | 12.00 | 12.44 | 12.91 | 13.39 | 13.91 | 14.47 | 15.70 |

Use the order of [linearcombo.md](linearcombo.md), in particular its positive unrestricted integral after the constant-mode reduction. Denote all observations before the late Y grid and the L2 mask draws by R, and keep the V tilt on this measure. In the proof on this integral the surviving restrictions on R may depend on R arbitrarily until discarded for a particular marginal. At fixed R the two trial ranges of the Z₁ bins are determined. If no valid bin exists the integrand has already been discarded. Take a=w+h, splitting low score versus high score conditionally over d,Y at fixed c, with C rows 0:16 and D rows 16:30. Use v=a−r. Below σ denotes the signed slope, t=κσ²/2, κ=.2625. Write u_b=L(mean X₂ row b), e_b=⟨u_b,c₂[b]⟩. For any real τ and row where u_b is fixed before the mask,

    exp(τ e_b−κτ²‖u_b‖²/2)

is a nonnegative density of mass at most one on the prospective mask by l3/shape.md. Its integral against any unit-modulus phase has magnitude at most one. We will use this only when the mask contributes no attenuation to the given phase estimate.

## D side

Use the same penalties D',O',Z' as in the high estimate there, allowing them to depend on the **range** of the known R-bin. On each D row b=16,…,22 all entries are fixed by R. Put fraction ρ=h/(h+w(1+D')) of σe_b into the high side, at denominator h. On the low side use the above subprobability at τ=(1−ρ)σ/w. Keep the compensator t(1−ρ)²‖u_b‖²/w outside at the scale of the original log price. Its value is fixed by R, so include it in the high side at the outer denominator v. No error is incurred by this factorization. These seven D masks will contribute no grid factors in any of the three phase classes.

On the five whole-grid donor rows 24:29 put m=L(M₀) with M₀ the packing of the logical constant −1/2. Write δ=.45. Move only δσ⟨m,c₂[b]⟩ to the low side, leaving σ⟨u_b−δm,c₂[b]⟩ in high. No part of u_b itself is frozen in this step. Use the original donor variance exponent L₀ in renyiphase.md. Its deterministic terms are unchanged. For the random off-diagonal terms let z=kA²/1.265 as in cov() there. By Hölder with weights z/6 and 1−z/6 use the tilt-six comparison from covtab.md on the former and the fresh prospective mask bound on the latter. This gives the same .511z bound plus the linear fee

    5tδ²‖m‖²/(w(1−z/6))

including the external w. Normalize the resulting donor mask measure exactly as in renyiphase.md. It depends on σ,w but is independent of R. Use the unmodified assignment on rows 23 and 29.

## C side

After integrating the five donor rows of cells, write the remaining mean as Σ_j p_j V_j over j=floor(k/16) mod 3, p=(22,21,21)/64. At fixed R,c use Hölder with these weights on the low integral, and increase the exponent on each V_j from 1/w to 1/r. This costs the external weight r instead of w. The same inequalities hold on a common subprobability of the remaining Y and D masks. In particular a normalized density on rows 16:23 need not have mass exactly one. At this stage before the outer power 1/a the three phase integrals have exponents r p_j, and the high integral has exponent h.

For class j the attenuation factors of variablephase.md use only these C rows.

* Among rows b<12 use b≠6 with b+j=0 mod 3.
* Use row 14 in each class, and row 15 only in class 1.

For each C row let U_b be the sum of r p_j over classes not using it. Take P=Z' or O' according to its block. Put ρ=v/(v+U_b(1+P)). For U_b>0 allocate fraction ρ of σe_b to the high side, and on the unused phase classes take the normalized density at τ=(1−ρ)σ/U_b. Assign the compensator t(1−ρ)²‖u_b‖²/U_b to the high side, at outer denominator v. If U_b=0, take ρ=1 without a compensator. These are pointwise factorizations before the outer Hölder step, using that e_b is fixed at R,c. Apply that step over R,c with weights r p_j/a for the three classes and v/a for high. Thus the high integral is raised internally to h/v, and the C allocations are evaluated at denominator v.

In each phase class expand the exponential as before. At fixed R,Y and donor masks the prospective independent remaining masks contribute their own factors. Discard the absolute characteristics of unused rows by the normalized bound, before changing the law of any of the R variables. This removes all the new R-dependent densities. All masks kept in that phase still have their original law. The normalized donor law is independent of R and the earlier bounds on the retained harmonic amplitudes are uniform on its support. This proves precisely the old phase bound with the counts of variablephase.md, not counting a mask in a class where it was tilted. No bin, nuisance parameter or compensation enters the phase bound once the unused characteristics have been dropped.

## Resulting high coefficients

Use the previous two Gaussian integrations of linearcombo.md with the new vectors. Their determinant bounds are unchanged. Each shifted translation bound holds for any concatenated vector of that block, including vectors with different shrinkage on different rows. A C row now costs, per squared projection in the high integral,

    t[(1+P)ρ²/v²+(1−ρ)²/(v U_b)] = t(1+P)/(v(v+U_b(1+P))).

Use U_b≥42r/64 on Z, U_b=r on rows 12 and 13, U_b=0 on 14, and U_b=43r/64 on 15. Denote the resulting coefficients by tz,to0,to,to15. The 64 openings of 12 and 13, two early openings of 14 and final opening of 15 cost v·opening((64to0+2to+to15)/67,67) by the original lane Jensen bound with weights proportional to their respective coefficients. The 43 interior openings cost at most v·.25to. Use tz unchanged in the Z₁ comparison.

The corresponding coefficient on D rows 16:23 is

    t[(1+D')ρ²/(hv)+(1−ρ)²/(wv)] = t(1+D')/(v(h+w(1+D'))).

Write it as tde, retaining td=t(1+D')/(hv) for the other non-Y contributions in D. The grid price on early T₁ uses the 9,112,9 aligned blocks of rows 15, 16:23 and 23 with respective coefficients to15,tde,td. Its doubled log moment is still <60. The suffix uses the old coefficient td. Of the 90 late blocks, ten are on rows 23 and 29. Use the old Jensen bound on these ten at denominator h. On each of the other five rows the shifted projected mean has mean (1−δ)m on the independent grid, with centered proxy norm ≤g=(85/4)·16·128B/1024 and trace ≤2g by maskaverage.md. The five rows are mutually independent and independent of the ten other late blocks. Thus with R*=t(1+D')/h² they cost

    5h R* ((1−δ)²‖m‖²+2g)/(1−2R*g).

The full Y density is already charged. Sum over the two ranges, use the scalar truncation at B=116, and restore allseed and the separate V price as in linearcombo.md. Both a values are ≥.94. The original path truncation follows from the first branch at each slope, omitting its opening and fixed costs, with no signed argument in this step. All other external fees and remaining shape obligations are unchanged.
