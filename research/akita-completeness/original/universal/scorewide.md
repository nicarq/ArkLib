# A single weighted residual for L3 under the weak lift

Use the actual input, ordinary point, setup and first-passing coefficient process of original/Challenge.lean. On the event the returned root mask meets the weak lift of universal/suffix.md, no further conditions on F, T₂ ranks, opening ranks or other fixed matrices are needed for the following reduction. The conclusion remains a joint estimate. In particular a remaining expectation must be bounded to claim it for the entire weak event.

Freeze the reached X₂ except for rows 24–28, draw the L2 endpoint and one fresh prospective L2 mask tuple independently. The law used here is the marginal of the unnormalized earlier weak event on reaching X₂, before selecting L2. Use the affine comparison measure of universal/complete.md before extending field words to binary grids. In particular the late B₁ readings are the independent formal substitutions on this measure. One can alternatively use the original reached marginal at the cost of the late B₁ exception below. At displacements 1,…,64, use the sum of the five unsigned mask overlaps, requiring at most 112 except at 64 where the bound is 134. Failure is separately priced. Use the good endpoints below, with failures similarly priced. On these observations evaluate the following score.

* Let Nⱼ bound the norm of the two Z₂ cells at k,k+512 for k=171(j−2) mod 512 with the five donor rows replaced by means as in universal/m5.md. Use weight 1 on multiples of four, 2 elsewhere in squared norms. Take the actual oⱼ opening energy for j<240 outside [192,232), zero otherwise. All these quantities are fixed by the retained X₂, endpoint and masks. Choose v,K bounding respectively the middle-only variance divided by 1000 as specified below and the maximum summed mask power at an odd root from universal/m5.md. K=4805 is always allowed.
* Use lag.py evaluate on the 512 (Nⱼ,oⱼ) pairs with v,K and the default μ=5984. Write E for its output in bits. Use only proved parameter ranges, in particular all script assertions must succeed. When they cannot be met use score weight 1. Otherwise use weight min(1,2^(-E)). These choices can be made on the retained data.
* If the expectation of that weight over this marginal is at most 2⁻¹⁴¹, then the weak joint mass with L3 admission below 1/40, plus the weak L3 retry charge on its complement, is below **2⁻¹³⁹**. Alternatively this conclusion holds on the joint event E≥141 with no further premise, using the actual selected masks for E and assigning no passing test to paths outside the parameter range. The latter leaves the mass outside the inequality unpaid.

## Separate images

Apply universal/together.md to the seven groups of whole tiles. On the retained submeasure each group separately is dominated by 1.001 times the independent digit grid, with structural zeros omitted. Use the actual n′ active images per tile in l3/spectrum3.md if n′≥3. The choice of the active images is fixed in the earlier marginal comparison, and all spectral losses together cost at most 1.001·2⁻¹⁴⁸. If n′<3 use the unconditional table of l3/tiles.md. Impose the image energy cutoff quantile(n′) of tiles.py in each column.

Independently pad missing images up to n=4 on [80,240) and 5 elsewhere. Use the independent radix-16 grid on each fictitious plane conditioned on energy ≥3000. A rejected pad has probability <2⁻¹⁷ by square_cdf, so all padding plus original grid densities are bounded by 1.03. Also impose the cutoff quantile(n) on each padded energy. Both sets of cutoffs cost ≤1.03·1024·2⁻¹⁶⁰. On the remaining mass use the increasing conditional table C at padded total energy, rounding up by 50. For n′<3 add .00005, since scorewide.img verifies unconditionally

    fourier[j] ≤ conditional[j + 60(n−n′)] + .00005

for every required index through ceil((quantile(n′)+7·14336+224)/50). Padding is auxiliary to the probability calculation only. The pointwise implications on the original passage use all six response planes, the opening and the maximum 224 binary cost on [80,272).

For n=4,5 take L and H=base(n)[0]/10⁹ as in universal/separate.md with a=10 and offset 10. Choose L as in the script, with floating arithmetic used only to propose integers. H bounds the log₂ of the truncated image-grid expectation of 2^(10 L). For each integer t write Dₙ(t)=maxᵢ(C[50(t+i)]−Lᵢ) over the padded cutoff indices. All prices use real units, with script tables scaled by 10⁹. Hölder with exponent seven on the seven groups, regardless of their sizes, bounds the mass with average L above

    I=(7·141+160 H₄+352 H₅)/5120=.22027323615

by 1.03·2⁻¹⁴¹. This follows by retaining only that group's cutoffs in each factor and using the independent image digits on that grid. The right-hand numerical value refers to the script's H upper bounds.

Thus on L3 admission below 1/40, outside the preceding exceptions, the sum of Dₙ(tⱼ) exceeds 512(.97495−I). Here tⱼ is the ceiling in units 50 of the actual remaining costs, including the low, middle and high planes at their distinct source indices, opening and binary allowance. This last assertion no longer reads T₂ or the artificial pads. No independence of images from responses has been used.

## Response at fixed retained data

Replace the first-passing L2 choice at fixed X₂ by a fresh proposal for this nonnegative event at cost 1.01 from carry/argument.md. On passage extend the response by the ordinary two low planes and h(x)=floor((x+136)/256) of l3/earlier.md. Pay universal/complete.md's 2⁻¹⁸² exception and replace all 45 late products, leaving the complement unchanged, then extend the fresh 45 to the digit grid at cost below 1.01. First make the late B₁ substitutions, dropping the rank indicator that can still read T₁. Only the five donor rows need to be extended. They consist of complete grids disjoint from all field words in the complement (their boundaries and the raw product start are multiples of eight cells). Thus no density change on the retained data is required. To move a bounded weight back to the original reached marginal, reinsert the late B₁ rank indicator before reversing its substitution. The newly excluded portion has mass below 2⁻⁶⁰⁶ by complete.md. Earlier good indicators remain in place, so after reversing the substitution they can be dropped by nonnegativity. This extra allowance fits within one additional 2⁻¹⁸² in the checker. There is no condition on selection on the replacement grid. Drop remaining indicators that read donor values. The overlap exception costs 64·2⁻¹⁵¹ before the common comparison factors.

## Actual response indexing

For 0≤i<512 put k=171i mod 512. Let Xᵢ be the fresh donor letters in both cells k,k+512 of each of the five rows. After the indicated replacements, these 512 blocks are independent. Let Lᵢ,Mᵢ,Hᵢ be the paired weighted energies of response planes 0,1,2 from these cells. They can be arbitrarily dependent within a block. Stock.decompose and the subsequent 128-wide packing put plane d from cell k at cell index 3k+d in the next source. Since 3·171≡1 mod 512, the actual remaining charge at j, all indices cyclic, is

    Lⱼ + Mⱼ₋₁ + Hⱼ₋₂ + oⱼ + Oⱼ + σⱼ.

Here σⱼ=224 on [80,272), zero otherwise, and Oⱼ is the actual opening energy on [192,232), zero otherwise. In the formula and code the Nⱼ argument already refers to source pair j−2. On the independent grids cap H by the final atom of universal/m5.md carry(Nⱼ), with spectral upper bound K. Pay 512·2⁻¹⁶² on the marginals before any Hölder steps. The capped H is dominated for increasing functions by this carry distribution. All replaced grids are used after dropping the acceptance indicator.

## Donor opening factors

Use the endpoint argument of terminal/early.md with the face [448,512). If a single axis i is Boolean with surviving bit b, keep the surviving half for a low axis, and for (i,b) equal to (6,0),(7,0),(8,0),(9,1) respectively use [256,320), [256,320), [128,160), [960,1024). Each live face has 32 or 64 sites, no repeated residue mod 512, and no live k sends any (3k+d) mod 512 to [192,232). lag.certify checks this and the same recursion as early.md. Discard two or more Boolean axes or a chi-square bound above 2⁻²⁴ for a common cost below 2⁻¹⁶⁰.

Apply Markov at base-two tilt B=.9. With all donor cells except the live face fixed, apply Hölder with p=10/9 on all factors outside [192,232) and q=10 on all inside. In the second factor the response contributions are fixed. Apply Cauchy to the likelihood against independent field rows, then extend to independent opening digits. The aggregate cost is below 1.001 since (1+2⁻²⁴)^160 η^640<1.001. Let y be the remaining argument for D in units of 50 without O, rounding the H charge and o+σ charge separately upwards, and rounding up (M+L)/50. The new factors are

    Ψⱼ(y) = 2^(B Dₙ(y))                                      outside [192,232)
    Ψⱼ(y) = (E_O 2^(2qB D₄(y+ceil(O/50))))^(1/(2q))          inside [192,232).

O now has the independent radix-16 cell energy law of square_cdf(1). The second line is constant on the live face, so it can be moved under the first p-norm. Jensen over the frozen cells bounds the whole result by 1.001 times

    (E_X ∏ⱼ Ψⱼ(yⱼ)^p)^(1/p).

This does not condition on independence of an opening and its response.

## Cyclic mixed norms

For each cyclic start a omit factors j=a,a+1. Each factor occurs 510 times among the 512 cuts. Hölder with 512 equal weights therefore bounds the last display by the geometric mean over starts of the same expression restricted to retained factors raised to the additional power 512/510. For each cut integrate Xᵢ in increasing cyclic order from a. At each block use Hölder weights PH=.05, PM=.77, PL=.18 for its incidences at j=i+2,i+1,i respectively. If an incidence is omitted insert a unit factor. Earlier integrations leave a product of functions of the still unintegrated variables in their original scopes. For any retained j all three source blocks occur within the cut, in order j−2,j−1,j. Thus the factor Ψⱼ^(p·512/510) receives the nested marginal norms over H, then M, then L, of exponents 1/PH, 1/PM, 1/PL respectively. This order is identical at every cut retaining j. Its log₂ contribution is multiplied by 510/(512p) when all cuts are averaged.

For a single middle side use the proof of universal/frequency.md with f(x)=d₁(x)²−21.5 in place of d₀(x)²+d₁(x)²−43. The lag.certify checks the amplitude sums for f and f², all needed low harmonics, aliases, the zero at 128 and the mean square 378.25. Hence the same bounds for high and off-diagonal terms hold, and the weighted diagonal constant falls by 416·378.25. The per-side mean is at most μ=10800−224·21.5=5984 and the variance is at most

    188648 + Σᵢⱼ wᵢ wⱼ frequency.bound(s,c)/frequency.D,

omitting displacements 0 and 64, with s,c and all overlap requirements as in frequency.md. Use V=1000v at least this large. The two sides are independent on the grid. The middle side is bounded by 14336. If necessary move it toward that endpoint by affine contraction until its mean is μ, which can only decrease its variance and increase increasing test functions.

For the low pair apply the all-even increasing convex comparison of l3/earlier.md on each side, giving 64 independent even letters of weight one and 192 of weight two, uniform on {−8,−6,…,6}. This comparison is used only after the middle and high integrations.

## Verification of the one-factor bound

With J=pB·512/510, openbase computes upper bounds for the ordinary exponential at J/PH or the donor-opening moment at 2qB raised to J/(2qB PH). Next highcurve averages over carry, then raises to PH/PM. The array z so obtained is indexed in units of 50. For u=(M+L)/50+ceil((o+σ)/50), knots uses a spline h+s u+Σᵢ mᵢ(u−i)₊² with nonnegative coefficients, checking every left endpoint i against z[i+1]. This majorizes the rounded argument on the full required domain u≤292+2·28672/50<1444. The spline has nondecreasing second derivative. Apply the quadratic tangent comparison of l3/earlier.md to each independent middle side, at arbitrary nonnegative shifts within the domain. With r=14336−μ this gives the atoms μ−V/r and 14336 with respective weights r²/(r²+V) and V/(r²+V). The middlecurve calculation uses their exact paired sum and raises the result to PM/PL≥1. Before numerical rounding this preserves convexity and monotonicity in the low pair. Thus use the all-even comparison and only then round the low energy upwards to units of 50. Numerical upper bounds need not themselves be convex. The outer PL power and cut factor appear in rate. Powers use exp2up and the reciprocal exponential log₂ check from universal/separate.py.

Subtract these 512 log₂ prices from B·512(.97495−I)=347.75505278208 to give E. For E≤0 use probability one directly before integrating. The charges and retry sum are checked in scorewide.verify. These arguments use only the indicated marginal parts of the older response calculations. They do not use any preceding assertion grouping different planes of Z₂ at a common destination.

## Reproduction

Set PYTHONPATH to original/universal, original/l3, original/terminal in that order. Run python3 -B lag.py with assertions enabled. For the arithmetic replay run `clang++ -std=c++20 -O3 -o /tmp/profile3 profile3.cpp` and `python3 -B replaywide.py /tmp/profile3 /absolute/path/to/runs` from this folder. The replay rounds N upwards in units of 250, v upwards to multiples of 50 with minimum 450 and K upwards to multiples of 100 with minimum 700. It checks every saved L2 response by direct convolution and every one of its 3072 packed destination cells against the saved X₃. All 70 fixtures with a response have E>155.66. This replay checks arithmetic only. It does not check the weak lift, endpoint divergences, selection or the remaining expectation over the actual histories.
