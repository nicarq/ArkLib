# Charging B before the supports are drawn

Use phasegrid.md or coverage.md and their preceding Full comparisons and first selection. Keep their earlier exceptions and their notation A, χ, D, W and S. The following alternative replaces the signed correction B by a positive statistic of X₂ alone. It controls a term on the actual original experiment. It does not prove the remaining spectral incidence estimate.

Let w be the coefficients of ℓ° from fivepredict.md on the 25 non-donor rows. For a real v define

    ψ(v)² = 1/(1−sinh²v)              if sinh²v≤1/2,
            4 sinh²v                   otherwise.

Using the actual X₂ non-donor means, set

    J = Σ_{r<24 or r=29} (1/32) log E_S ∏_{i∈S} ψ(3w_{ri})^32,
    M = D exp(3χ−J−K),          R = (W−1−exp(6.5)M)₊.

Here E_S is the uniform average over **one** 98-bit colex support, without signs. This can be computed as in proxy.py. Use K=1.708 plus the log price in this table, averaged over the 64 labels with the rules of coverage.md. Homogeneous lower coverage may be used on every label. Run mbudget.py after the other scripts.

    n       ordinary       split boundary
    3        21.325           21.668
    4        16.124           16.698
    5        11.786           12.604
    6         8.489            9.492
    7         6.176            7.281
    8         4.612            5.764
    9         3.559            4.732
    10        2.843            4.027
    11        2.351            3.540
    12        2.011            3.202
    13        1.772            2.966

On good histories E[1_good M]≤1.01². The residual condition E[1_eligible R]≤268 suffices for the same joint L4 bound below exp(−92) as phasegrid.md. Indeed when μ>23.2 before clipping, W=M exp(K+A+J). Otherwise W≤exp(S). In particular R vanishes on histories with S=0 and A+J≤6.5−K. At n≥11 without splitting this threshold is 2.441. For the coverage of variant.md on the strong lift K=3.86775 and the threshold is 2.63225. The tests concern earlier selected data and the comparison binary grid. No incidence claim is made for them.

## Proof

Repeat the opening and five-donor integrations of phasegrid.md. J only uses non-donor data, so is fixed for those integrations. In the remaining signed expansion, use the actual shift v=3w on the non-donors. For each support site,

    |cosh(v+ix)|≤ψ(v)(.75+.25 cos(2x)).

Maximizing (cosh²v−s)/(1−s/2)² over 0≤s≤1 proves the displayed definition by taking s=sin²x, as in centerphase.md. Omit unwanted attenuation terms as in coverage.md. All retained factors are nonnegative and ≤1 after removing ψ.

For a single character in the expansion and at fixed non-donor X₂, let Z be the product of retained attenuation terms. Hölder over all 25 supports bounds the price by

    exp(−J) E_S [(∏ ψ) Z] ≤ (E_S Z)^(31/32).

The ψ product uses all sites of those supports. Its 32nd moment is exactly exp(32J). This step completely removes the means before any earlier marginal is taken. In particular the comparison used here need not preserve those means. Integrating over the remaining earlier subprobability now costs at most (E Z)^(31/32), by Jensen with zero extension. As in coverage.md the preceding comparisons and the grid replacements apply to E Z. Their extra densities can each be retained in full, since all are at least one. If comparison exceptions are set aside by indicators, keep the earlier good indicators until their uses. Do not apply Jensen under a conditional law given passing masks. The donor masks and all fixed choices determining the character remain fixed during this calculation. The phase and branch Hölder step in coverage.md is outside the character expansion.

For the support price of E Z use phasegrid.md with H=1, b=.25, a₀=.257. The chord condition at 1/3 is verified in mbudget.py. There is no 1.424 term. For each retained row the price is

    F(Tᵣ)^(31/32) ≤ [1−b′+b′((1−a₀)a^(2Tᵣ)+a₀a^Tᵣ)]³¹,     b′=31/128,

by the upper tangent at one for the fractional power. Apply the rest of coverage.md with b′. Adding .003, the donor price 1.641 and the earlier log density gives the fixed charge 1.708 in the statement. The checker verifies every table entry using directed arithmetic. Its floating log only proposes an integer upper bound.

## Diagnostic

The [joint replay](cashreplay.md) includes the digit projection χ, the opening log price and J on each row of rayreplay.txt. Run [rayreplay.py](rayreplay.py) to reconstruct A and J alongside the earlier diagnostic.

Across 28 states J ranged from 1.29219 to 1.53502. The 2240 fresh draws have S=0 and maximum A+J below 2.29805. These are floating diagnostics on the indicated archived requests with sampled comparisons. They do not imply a population result or verify the setup premises.
