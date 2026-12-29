# The actual L4 matrix suffices

This removes every hypothesis on the center and reflected residual matrices from both conditional L4 estimates of [maskpower.md](maskpower.md). The two remaining tests concern the actual residual alone, with just one compression argument on each schedule entry. They are consequences of the paired tests, even if the two old contrast coefficients were different. No choice of a matrix measurable before the two M products is required. The two **scalar** trace estimates retain their original separate comparisons. The estimates below give no probability for the remaining actual tests. In particular the two [unrestricted.md](../unrestricted.md) fields are still open.

Use the unchanged fp32 experiment on an arbitrary fixed request and ordinary query. Use the 126 substitutions, weak lift, earlier comparisons and exclusions and p₃≥1/40 as in maskpower.md. The bounds on the joint masses at p₄<1/200 and 1/200≤p₄<1/40 are respectively exp(−90.88) and exp(−75.60), enough even on doubling. The extra comparisons, exclusions and their point in the original law are in [lastcolumn.md](lastcolumn.md). After the previous checks run [lowerpair.py](lowerpair.py), [lowerphase.py](lowerphase.py), [lowfft.py](lowfft.py) and [actualprice.py](actualprice.py) with [onebody.py](onebody.py) and the usual terminal, l3 and universal paths. These are written estimates with arithmetic checks.

[The unmarked calculation](unmarked.md) drops every marked test and every unshifted test in this argument. Use its single-comparison prices when taking that reduction.

## Remaining tests and implication

Retain the original step j₀ and its old raw rate t₀ for all detector matrices. Use C* of [periodicrow.md](periodicrow.md), the matrix at the 126 substituted means with the original coherent correction. Its physical diagonal may be taken before the nonpositive projection term. Keep α=.99, β=31/128. At the earlier observations before the prospective L3 tuple choose a single coefficient 0≤v≤d₀ as in [roleprice.md](roleprice.md), now allowed to depend on M. Use its signed χ, q=q(χ), U,Q and P=U+Q. Write

    C* = α(qU+vQ+V) + diag(e+Δ),

where V is zero on the physical diagonal, e constant per row and Δ centered on each row. Use the same shift symmetry and mark scaling R=DVD. Write h for the extra tail flag, n for mark count and γ for the mark power. Require

    tr R² ≤ T = 540+185 nγ/(1−γ)+90h.

Put a=√(tr R²/2), A=√(T/2), Z=a+√(A²−a²). Use one argument per schedule entry. On unmarked central and auxiliary entries take s₀=.566t₀ from the angular comparison of maskpower.md. On marked or negative entries take s₀=.525t₀. Keep G=C+s₀W/(1−s₀f₀) from that test, and require

    1/s′ = max(1/s₀, A/.999, (1/s₀+Z/.999)/2),
    P D R(I−s′R)⁻¹ D P ≤ G P + 1.9 Q.

The inverse is automatically positive since the signed shift pairs eigenvalues. These tests have the old dependence on grade and the earlier data only.

Indeed take the mean of the two old v's. Then R is the mean of the two old Rᵢ. Write aᵢ²=tr Rᵢ²/2. The parallelogram identity gives a≤A and aᵢ≤Z, while (a₀+a₁)/2≤A. The mean of max(1/s₀,aᵢ/.999) is at most 1/s′ by separating zero, one and two active caps. On dI−R positive definite,

    R(I−R/d)⁻¹ = R + R(dI−R)⁻¹R

is jointly convex in R,d in the matrix order. On a vector x the extra term is the supremum of 2yᵀRx−yᵀ(dI−R)y. It decreases in d. This proves the stated implication by averaging the old compressed estimates.

For a distinction at the level of matrices, consider two possible unmarked matrices with the same pre-M observations, opposite residuals with blocks (6,7) and (7,6) equal to ±10 times the projection onto the third odd conjugate pair and all other blocks zero. They have tr R²=400, satisfy the shift symmetry, and have zero compression at the first pair. For a common center the larger old paired square statistic is at least 800, by projecting to these blocks and averaging over the two possibilities. Contrast subtraction does not change these blocks. This distinguishes the requirements at T=540 without making a claim that particular histories realize the matrices.

## Primary rounding

We use the smaller donor norm 3234 of [leafplane.md](leafplane.md), and the following refinement of the untilted J second moment of [signedlag.md](signedlag.md). It matters here because the part carrying no matrix will use some of the available mask power. For minimum signed distance d≥5,6,7 use respectively K=855,585,385 in

    E J_column² ≤ K Σ wᵢ Vᵢ.

Use the setup and degree-two projection of [tworow.md](tworow.md) on one donor, allowing any constant term in zᵢ and using Vᵢ=E zᵢ². Here zᵢ includes any fixed coherent shift in [coherent.md](coherent.md). In centered independent digits ξ of variance τ=85/4 each coefficient has magnitude at most two and Vᵢ≥31τ from PPᵀ≥I for the packing matrix P. This paragraph uses P only for packing.

For clarity, at a Fourier term let a coordinate be forced when its pure digit characteristic is zero. The degree-two projection of the product of characters has squared norm equal to the probability of at most two inclusions, independently including a site with probability one minus the squared modulus of its characteristic. The projection on functions of at most two centered sites suffices since zᵢ zⱼ is quadratic. Use its norm times √3 as in tworow.md, in units of √(VᵢVⱼ). If one site is forced the multiplier √3 can be scaled by .6. Indeed project zᵢ zⱼ onto its part centered at this site. The linear part there has squared norm at most 16/31 in normalized units, by triangle inequality on its two coefficients and the bound on V. The squared centered quadratic adds at most 32/31² by the fourth moment. With two forced sites only the mixed product survives, with norm at most 8/31≤.15√3.

On the diagonal use the Fourier expansion of (r+1/2)² for balanced r. Its mean is 85.25 and its coefficient at 16 vanishes by reflection. The total absolute nonconstant mass is at most 210 by the square and sawtooth bounds of signedlag.md. Odd frequencies cost at most 50·.655³¹ as there. Other even terms require at least 16 forced sites. This gives 85.3 for the diagonal.

On different sites retain the mixed and mismatched bounds, and vanishing for matching valuations one and two, of signedlag.md. At equal valuation three retain its at most 32 lags and total weight two per lag. At least one factor is forced. All frequencies after packing are multiples of eight. With two forced sites, the expectations of ξ times a character have modulus at most 1/√2 by the geometric sum at 8,16,24. Thus pay at most 4/(31τ). With just one forced site its frequency must be 16. Before packing the number of entries equal to 8 modulo 16 is even. Any packed pair receiving an odd multiple of eight and an even multiple has two forced outputs. With only one forced output all such inputs on pairs occur in twos, leaving an even singleton count. Hence a single 8 or 24 is impossible. At 16 the centered square times the character averages to zero and the linear average has modulus 1/2. This costs at most 2/√(31τ). Both bounds are below .08. For the two 16 frequencies, vanishing of all packed frequencies requires a lag divisible by 32 by column4.md. On these three lags use the old .25. Otherwise there are at least two forced sites by the same parity count modulo two, with normalized cost ≤2/(31τ) before .25.

At matching odd frequencies use the signed orientation of signedlag.md, with 2a exclusive odd entries and b doubles equal to 2 modulo four, a+b=i the signed distance. Suppose x pairs receive two odds. Each forces at least one centered site. Let q count the remaining purely even groups containing a double, including singletons. Each forces at least one, so x+q≤2 suffices. At least y=max(0,b−2q) doubles must be paired with odds. There are at least 2a−2x odd outputs plus y further odd outputs on these mixed pairs. In each mixed pair at least one odd output is different from ±1 modulo 32, since the even input is 2 modulo four. Thus take 2a−2x characteristics bounded by .638 and y bounded by .216. Use the independent inclusion bound above with 2−x−q remaining sites available and the corresponding forced-site multiplier. Maximize over feasible a,x,q. The function lag() of lowerpair.py sums the resulting decreasing prices with the same 83 orientation weight and signed distance count, and the same final factor two for the permutation of the weighted sites. This proves the stated K values.

Use sharpen() of onebody.py in the primary raw calculation with these K and the original J passage cap. Only the scalar grid determinant and second moment bounds change. The shift tests, first moments, clipping, polynomial comparisons and signed support charges stay in place. As in maskpower.md take j≤j₀, round the raw rate up to t in millions, and retain all internal parameters of the additional 64 products at t₀. The same columns, mark tests, 34 and 32 grid rates and detector list suffice.

## Splitting the actual mask integral

Let φ=.9j·10⁻⁶/1024 and φ(1+ε) be the unrounded primary raw price. At fixed prospective masks the coherent tangent uses z′=z−u with u=μΠz° as in coherent.md. Keep its exact low contribution on M. After extracting the primary raw cost on all columns, the remaining contribution there in units φ is

    1025‖r‖² − 2⟨r,z−u⟩ − ε‖z−u‖².

There is also the saving ε μ(1−μ)‖Πz°‖² from the coherent tangent, before rounding. Since u is common to 512 cells, this saving is at least 38ε‖u_M‖² by 32(1−μ)≥38μ. For μ=0 the shift vanishes. Maximizing out u gives a log factor L on M equal to φ times the weighted sum of

    (1025+1/(39ε))r² − 2(38/39)zr − ε(38/39)z².

This uses the original integer z on M. It no longer needs any exterior grid values. Round up the remaining nonnegative coherent raw quadratic as usual. The whole adjustment uses positive integrands at the specified binary readings. On the 496 primary columns the comparison of [imagehash.md](../universal/imagehash.md) has exactly the same protected frequencies.

Apply Hölder on the prospective tuple as in periodicrow.md with powers α and 1−α, putting L/α in the first integral. The second uses only the marks. Write ρ′=t(1+δ(t₀))/.096 and take

    p=min((1−ρ′)/α, 1.16t),     p′=αp,     u=1−p.

On each coefficient chord of roleprice.md split the first integral further with powers u,p. At an endpoint with upper plane and contrast coefficients q,v use the following two factors, retaining the marks and clips in both.

* The ordinary factor uses V/u, diagonal variations at t/(αu), and plane rate (tq−pc)/u. The contrast rate is max(0,tv−pf)/u.
* The low factor uses plane and contrast rates c,f, with exp(L/p′). It has no residual matrix or diagonal variation. The rates c,f of [actualprice.py](actualprice.py) are fixed across each schedule interval, including all its chords.

For the actual contrast, first reduce the endpoint v's to give the actual interpolated mean as in roleprice.md. These factors dominate pointwise in the exponent by positivity of the projections. The ordinary bound at the upper v remains valid at smaller ones with lower slope .90 in the nonnegative contrast rate as in maskpower.md. Since the diagonal extraction saves 4βαt times the actual contrast, the ordinary endpoint can be priced at its upper v with saving .90α(tv−pf), also when this is negative. Indeed for the reduced endpoint the sum of max(0,tv−pf) and pf is at least tv. The low integral is common to all chords. Use its same actual U and the common plane clip Y. A contrast clip can be discarded there. This retains a single low factor after interpolation.

For the ordinary factor use [balancecurve.py](balancecurve.py) with a bounded by A. At s=.525t or .566t as appropriate take the secant estimate of maskpower.md from s′ to s/u then divide the resulting compression by u. In slices() an upward bound for A is divided into 24 intervals. Bound Z by its maximum on the interval using concavity and its maximum at A/√2, giving a lower argument s′ and thus a valid bound. Use the upper endpoint for the residual norm. Take the worst bound across intervals before choosing any price. The determinant, angular and detached calculations are unchanged with these bounds. There is no event partition or cost for the intervals.

For Δ take the actual diagonal bounds of periodicrow.md. On the first six rows the sum of the maxima is at most 3.45, each maximum ≤1 and each range ≤1.6. On the last six the sum is at most one. Each range is ≤1.6 using the opening plus **one** copy of the binary and image bounds in [residuebound.py](residuebound.py), since 1.027(240·3584+2·270000+192·56)<1600000. Thus use that note's shifted count with t/u inside, and outside power u. The old angular and simple slope charges suffice by 128(t/u)·4.45≤59 and the checked simple allowance. If the detached charge 81/2 falls short of 128(t/u)·3.45 pay the difference times .043, bounding the largest activity slope. The function diagonal() includes the outer powers here.

## The low integral and exterior powers

At fixed L2 scalar weight exp(S) use lastcolumn.md and [lowerdigit.md](lowerdigit.md) to estimate the low factor. To remove its dependence on χ through U, linearize cU radially as in [orbitplane.md](orbitplane.md), first shortening the field using the actual clip Y. The normalized vector of row amplitudes turns in a fixed two-dimensional space with angular speed at most .049 by differentiation. Use a uniform mesh with N subintervals on the possible χ interval of width W. For central intervals this is [x,y], starting at −7 in the first. Use [−y,0] in the negative part and [0,y] in the auxiliary part. The amplitude vector is a positive combination of the two bracketing unit vectors with sum of coefficients at most

    B = 1/(1−(.049W/(2N))²/2).

Integrate opposite angular directions together. By convexity and monotonicity in the absolute argument, the resulting hyperbolic cosine is bounded by the sum over all N+1 mesh vectors using field amplitude enlarged by B. The shortening charges still use the original amplitude and Y. This domination is pointwise before averaging any digit. The fixed contrast Q acts in an orthogonal space and uses only the first six unmarked rows.

After the column comparison, lowerdigit.md restores the simple linear envelopes for each field with their original mark charges. For U the variance multiplier is B²(1+Knγ/(1−γ)) with K the maximum marked amplitude square from the schedule. For Q the variance is at most .2625 even at the other simple rates. The Gaussian integral adds −2 log(1−.525f). This gives lowbound() with log(N+1). The shortening parameter at each radius can be chosen for the enlarged field since the expense of shortening still uses the original field. The column and support costs multiplied by p′ are in delta(), subtracting the former M charge on each of the two fixed-input alternatives of [noM.md](noM.md).

To see the order of the exterior comparison, write F for the low mask integral, with all its constant prices still included and before the power p′. After the pointwise ordinary estimate the scalar trace powers are exactly those in [traceplane.md](traceplane.md). Allocate total weight ρ′ to those factors and preserve their internal active or inactive weights and absolute Z,V assignments. Give weight 1−ρ′ to the pure scalar factor

    exp(S) F^(p′/(1−ρ′)).

This split is on the common restricted law before using the M projection. The pure scalar factor needs no T₃ readings. Since p′≤1−ρ′, use Hölder once more within that weight. This needs the ordinary pure bound with weight 1−ρ′−p′ and the bound with F at first power with weight p′. The latter is exactly the comparison above. In particular there is no assertion of conditional independence of the last two tiles from the other products. One pays the scalar price in total with weight 1−ρ′. The mark saving of the low integral has weight p′, and the two other mask powers restore the remaining mark saving.

All other scalar costs, trace shifts at t₀, opening regions, slope gains, clips and external restrictions are those of maskpower.md. The checker uses 193 original detector tuples and 224 pricing tuples within the two 256-case allowances, keeping the original .001 log margin charge and adding the three lastcolumn.md exclusions once. It sums the third profile into both bounds before checking doubling. No step changes any proposal distribution, selection rule or admitted input.
