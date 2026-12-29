# Absorbing earlier row fluctuations in the phase-integrated L4 proxy

Use the hypotheses and notation of phasegrid.md with m≥7, the same sets of eligible histories and the same K convention. Run centerphase.py with the earlier checkers. Here m counts T₁ coverage and n is total coverage including three or four low Z₁ rows. These prices concern the original nonnegative comparison law.

Let w be the coefficients of ℓ° and v₀ those of ℓ₀, both before multiplying by 3. Define w′ as follows.

* Begin with v₀. On every designated T₁ row in 16 through 23 replace it by w. This gives the first option.
* For the second option also add U−m(I) on the twelve response rows, using the earlier information and conditional center of center.md. Use the strong or weak U corresponding to the lift. On the weak lift this added term excludes columns 129 through 140.

Put B′=3⟨w−w′,c₂⟩. Use

    M = D exp(3χ−B′−K),    R=(W−1−exp(6.5) M)₊.

The following table gives E[1_good M]≤1.01². Use the same E[1_eligible R]≤268 requirement, or A+B′≤6.5−K when S=0, with A unchanged.

     n      K first     K second
    10       5.952        6.441
    11       5.477        5.953
    12       5.150        5.586

For example at n=11 the remaining allowances for A+B′ are 1.023 and .547. In the second option, on the original strong lift the remaining B′ uses the actual conditional center instead of the realized fluctuation on Z₁, and has no direct term from designated T₁ rows. Contributions from O₁, the suffix, unselected rows, and any omitted weak-lift response still enter. It also contains the deterministic comparison to v₀ on these residual entries. This is not a bound on the residual. The first option has the same exceptional ledger as phasegrid.md. The second adds the center.md screen <2⁻¹⁵⁴, before unbounded estimates. Use the center information on the earlier-law side of the pointwise split, with no observation added to a later rank test. If only the earlier X₂ exterior was retained, disintegrate the earlier law over that exterior and integrate the split over the missing earlier data. The comparison in complete.md itself retains the earlier T₀ and X₁ data.

## A sign bound valid at arbitrary row means

For |u|≤.093, any real d and x,

    |cosh(u+d+ix)| ≤ exp(.515 u² + ud + 1.5 d²) (1−sin²(x)/2).

To see this let t=u+d and s=sin²(x). The ratio of the squared left side to (1−s/2)² equals (cosh²(t)−s)/(1−s/2)². Its maximum on [0,1] is 1/(1−sinh² t) if sinh² t≤1/2 and 4sinh² t otherwise, by differentiation. The log of the unsquared ratio is always ≤t². In the first case use −log(1−z)≤1.5z on [0,.5] and sinh²(t)≤1.2t² there by |sinh t|≤|t|/(1−t²/6). For the second case exp(2y)−4sinh²(√y) dominates 1−2y+2y²/3+52y³/45 for y=t². Later coefficients are positive by successive ratios. The cubic is positive by the checker on [0,1] and increasing beyond 1.

For |t|≤.4 one has the sharper t²/2+.6t⁴ by the same sinh bound and −log(1−z)≤z+z²/(2(1−z)). For |t|≤.15, use t²≤(10/9)u²+10d² in the fourth-power error after bounding two powers by .15². For .15<|t|≤.4 use |d|≥(1−.093/.15)|t|, and for larger values use |d|≥(1−.093/.4)|t|. This gives the stated inequality.

## Applying the two comparison grids

Follow phasegrid.md up to averaging non-donor signs. At each selected site use u=3v₀ and d=3(w′−v₀) at that site. Here |u|≤.093 by the cosine interval calculation. The phase factor is now 1−b+b cos(2x) with b=1/4. The only additional factors are exp(ud+1.5d²). Hold supports fixed throughout the next two integrations.

First fix the setup prefix, root data independent of T₀, prospective L1 masks and all independent late grids. For the response part in option two, apply Hölder on the T₀ grid with weight θ=.1 on the exponential involving d, and 1−θ on the phase factors of the low rows. This step follows the same nonnegative comparison order as phasegrid.md. On the exponential side use the index and sign disclosure of center.md. On the phase side remove that disclosure and its support screen and apply lowgrid.md. In option one use θ=0 and just the latter side. All retained phase factors are between zero and one, so powers 1/(1−θ) inside the integral can be replaced by one for an upper bound. The resulting product bound on a row is raised to power 1−θ. Keep the earlier density in full, since it is ≥1.

Second, after eliminating the T₀ dependence by this bound, apply the T₁ grid of phasegrid.md and use the same argument on designated rows, now with θ=.02. Actual means on structural zero segments are zero, on the uniform segments they are the packed means. In the preceding sign inequality use u equal to the corresponding fraction of 3v₀ and d the centered fluctuation on this grid. This is the same w′ on those rows. All upper bounds on |u| can use the full nominal value. There is no sign price on a structural zero component and its character factor equals one. Correlations between the designated T₁ readings and the previously retained setup prefix do not matter because the preceding T₀ integral bound is uniform in that prefix. All unused row factors were reduced to deterministic envelopes.

For either exponential calculation let δ be an upper bound on the norm of the conditional proxy of the vector d restricted to the selected sites, and T a trace bound. Gaussian linearization gives, after the Hölder power, the log price

    1.5 T / D₀ + δ‖u‖²/(2θ D₀),     D₀=1−3δ/θ.

Use the following choices. The response proxy from center.md is block diagonal in the twelve rows. Each selected block has trace ≤9·.002287·31/64 since each row of LA has squared norm ≤16·2‖g‖². Thus take this bound for δ and 12δ for T. On the T₁ grid take δ=9·(85/4)·16·128 B/1024 by the packing and convolution calculation in maskaverage.md, where B=.000001759. The restricted trace is at most 8·31δ/64; inactive positions reduce this proxy. Both denominators are positive.

## Last support sum

For each non-donor row use k=.515+δ/(2θD₀) for the corresponding calculation or .515 if it has no fluctuation. Thus the remaining weight is the deterministic product over selected signs of exp(ku²). Repeat the colex inclusion step of phasegrid.md with H=1.005, an upper bound on all these factors. The row log price apart from attenuation is at most .246 exp(k max u²) k Σ u². To keep the phase power 1−θ apply Hölder under the positively reweighted support measure to the attenuation factor; the same normalizer with the same upper price is used on both sides. This gives the same polynomial F of phasegrid.md, with b=.25, a₀=.257, raised to 1−θ on each contributing row.

The total polynomial exponent in units of a single sign can therefore be rounded down to

    floor(31(.98m+(1−θ_Z)(n−m))),

with θ_Z=0 or .1. For fixed n use the smallest exponent among the allowed m. In the first option this uses m=7,8,8 for n=10,11,12. In the second it uses 7,7,8. The last sum, earlier densities and donor mask charges are otherwise those of phasegrid.md. The checker adds the two exponential prices, the support normalizers and that last sum with outward rounding.
