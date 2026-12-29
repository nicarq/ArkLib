# L4 trace estimates without a native rank restriction

Use the original fp32 law, arbitrary fixed ordinary query and the two centered quantities a₀ and a₁ of [pairedtrace.md](pairedtrace.md). Write Lᵢ for the upper log moment of .096(aᵢ−1090) on the reached submeasure through L2 after the stated exclusions. The L₀ column requires **no marginal hypothesis about T₂**. Each of the other two columns bounds (L₀+L₁)/2 and additionally needs the indicated N separate comparisons for the 238 unintegrated T₂ products as in pairedtrace.md. All columns are conditional on the activity counts below. The bound applies even if the native readings reveal the setup prefix.

| n | Early | Late | L₀ | N = 7 | N = 23 |
|---:|---:|---:|---:|---:|---:|
| 44 | 6 | 4 | 9.44 | 10.40 | 11.88 |
| 44 | 4 | 4 | 11.16 | 12.15 | 13.85 |
| 44 | 4 | 2 | 14.25 | 15.91 | 18.98 |
| 44 | 2 | 2 | 20.45 | 24.33 | 27.69 |
| 16 | 6 | 4 | 9.83 | 10.97 | 13.01 |
| 16 | 4 | 4 | 11.55 | 12.75 | 15.05 |
| 4 | 6 | 4 | 10.65 | 12.59 | 15.21 |
| 4 | 4 | 4 | 12.42 | 14.43 | 17.19 |
| 0 | 6 | 4 | 13.44 | 16.35 | 19.05 |
| 0 | 4 | 4 | 15.13 | 18.11 | 20.84 |
| 0 | 4 | 2 | 19.90 | 23.32 | 26.15 |
| 0 | 2 | 2 | 28.51 | 32.12 | 35.13 |

Here n counts active slots in each X₁ column as in [singlegrid.md](singlegrid.md). For each residue modulo eight require the indicated numbers of the following T₁ indices t of that residue.

* An early t lies in [5,65) and has a nonzero fixed X₁ multiplier row at the returned root proposal.
* A late t lies in [65,109) and has all eleven slots of some active native product in that row.

The indices may be selected given the input and returned root proposal, before observing the setup. The statements hold with the indicator of these tests. At **any rank**, if every native ring entry is nonzero the first line applies with the costs below. Indeed [orbits.md](orbits.md) gives all requested early rows using [5,60) by fixing one whole six-position response group per chosen row. There are at least six such rows for each residue. More generally each chosen group can have one or at least four active multipliers. Use 48·1.01·2⁻¹⁵⁸ for this root test, including first passing. All native products active imply n=44, and each residue has at least five late rows. Any other way of guaranteeing the nonzero fixed rows also suffices, with its own failure charge.

The additional joint exclusion is <2⁻¹³⁹ including the stated root test when used. The T₂ exceptions are external. The strong conclusion for dense requests is the L₀ column. It does not supply missing T₂ comparisons, the exterior matrix estimate, or the source changes needed to separate a donor grid. In particular it does not prove that all dense requests pass L4.

## Pricing the two low digits of Z₂

As in [schurtrace.md](schurtrace.md) use weights n′/1024 over the seven full parts of length n′=128 and two half parts of length 64. The wrap includes only fixed assignments on each half. All chosen indices use mask rows in D=[16,30) of X₂. Write W for the centered two-plane energy of [cohort.md](cohort.md). The first step of that argument at a fixed X₂ integrates the prospective masks in D. All other shifts from C=[0,16) are removed by taking absolute Fourier coefficients. Apply the same part weights on the earlier law to the resulting nonnegative majorants.

Within one Fourier monomial let Bᵢ and Cⱼ be the absolute real mask characteristics of a chosen early and late product, with counts e and l. As in [bipartite.md](bipartite.md), their product over all indices is bounded by

    (el)⁻¹ Σᵢⱼ Bᵢᵉ Cⱼˡ.

Both powers are even. Each summand separately admits the two-product comparison in [orbits.md](orbits.md), costing at most η⁴⁰⁹⁶ with η=2³²/q. No other columns need a joint comparison with this pair. The total number of cross pairs is at most 8·6·4, their rank failures below 2⁻⁴⁰⁹⁵⁸ each. Use two independent auxiliary grids, each acted on by its own sum of m masks, one with m=e and the other m=l. The masks on each grid are shared across all n′ cells. This proves the positive-frequency comparison of cohort.md with the new mask sums.

### First-plane valuation

Use [valuation.md](valuation.md) and the complementary parity improvement of [sharpfull.md](sharpfull.md). For a single sum of m masks the probability of membership in α³²R is bounded by bound(0)[m] in valuation.py. The next two ideals α¹⁶⁰R and α²⁸⁸R require all coefficients to vanish modulo 2 or 4 respectively. To bound either event use the support extension with positive weight z for every signed hit. Write

    gᵢ(m,z)=[Xⁱ](1+zX+z/X)^m.

The resulting bound for modulus d is

    (Σ_{d|i} gᵢ(m,z))¹²⁸ / (2¹²⁹ z³¹)^m.

Multiply the corresponding bounds for the two independent sums. The integer lower bounds on negative log₂ give the three cutoffs for subgroup steps 2, 4, 8, 16. The last step always applies.

### Middle-plane moments

Use the masses, diagonal and off-diagonal decomposition of [cohort.md](cohort.md). For frequency of absolute residue h=1,…,7 modulo 128, the tap penalty for one summed mask coefficient i in a single site is d_h(i)=min(48,h²i²), doubled off the singletons. For the remaining frequency class h=8 the penalty is 1{|i|=1}, without doubling. The factor per unit is G=.993612 for small frequencies and .64 for the last class. Sum each penalty over all 128 taps and both mask sums.

Here is a check on aliases which is useful with six masks. The raw grid characteristic at x is ≤G^min(192,dist(x,128ℤ)²). For a pair before transposed packing, with arguments a,b, charge twice min(48,dist(a,64ℤ)²) and twice the corresponding value at b. Indeed, if neither raw cap binds, choose nearest representatives of a+b and a−b modulo 128. Half their sum and difference represent a and b modulo 64. The sum of squares identity proves the bound. If a raw cap binds, 192 covers both charges. The undoubled version holds at a singleton. On a single mask coefficient |hi|≤42, so this gives the stated d_h. On a **two-site** argument use the distance to 64ℤ directly in the displacement cycles. For h=8 use the original unit coefficient test of cohort.md, with either sign and any other paired argument. For each single harmonic, even in this high class, the two-site test uses differences or sums of taps at that same harmonic.

For a positive t the Laplace transform of the single-mask-sum penalty is bounded by

    (Σᵢ gᵢ(m,z) exp(−t d_h(i)))¹²⁸ / (2¹²⁹ z³¹)^m.

For h below eight take the smaller of this and the [avoidance estimate](singlegrid.md). For that second bound ignore the last five taps and use 123 others. Given k hits, take the sign average of exp(−t d_h(2j−k)) with j binomial(k,1/2), then its nonincreasing majorant before applying the Bernoulli comparison.

Multiply the independent bounds and use Markov to obtain the lower quantiles of each penalty sum. The test for a proposed integer x at mass 2⁻ʲ is the rational upper bound on the transform times exp(tx) ≤ 2⁻ʲ. Zero needs no test. Use these quantiles in the weighted singleton chord for the first moment as in cohort.md. For the second moment the modified cycle kernel above gives the sequence of upper quantiles for each off-diagonal term by [harmony.md](harmony.md). Take the trivial diagonal and use Minkowski. Use the layer-cake argument of cohort.md to align all these quantiles and the first-plane valuation, including the 2⁻⁶⁰⁰ tail. In particular the use of many separate quantiles in one polynomial does not assert simultaneous high probability at each cutoff. The integer n′p of the conditional first-plane factor is chosen separately for the two part lengths.

## Finishing the two estimates

Use the bins of [singlegrid.md](singlegrid.md). The D energy cap is 80,300,000. There are at most 105 raw products from indices below 109 in D, since four complete products have already gone into C. Use [suffixcap.md](suffixcap.md) and [highraw.md](highraw.md) for the bound

    256(105·22500 + 40000d) + 572669118

on the squared operator. Here d=0 when n=44 and d≤8 in general. The former holds because each native product contributes eleven slots, hence equality in all column counts implies every native product is active. The product at 109 is charged in the final deterministic term. The earlier costs are below 2⁻¹⁴⁰+2⁻¹⁴⁴+1024·2⁻¹⁶⁰ as in generaltrace.md. The union with the earlier root and pair failures fits 2⁻¹³⁹.

Use the conditional Gaussian integration and order of [schurtrace.md](schurtrace.md). On the first branch put w+h=1, on the second reserve 1−w−h for the centered T₂ factor at doubled rate as in pairedtrace.md. The remaining calculations, including the split at bin 20, the opening price and the prior charges, are the same. Run [rankslope.py](rankslope.py) with [groupprice.py](groupprice.py) after the earlier checks. The script uses upper rational arithmetic to verify the selected parameters in the table. No changes to the setup, challenge filter, nonce selection, caps or serialized proof enter this argument.
