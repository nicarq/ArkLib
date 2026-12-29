# The even O₄ cells under the original selection

At a fixed admitted request and query, retain F₂,B₂,V₂, F₃,B₃,V₃ as in combine.md and actual L3 admission ≥1/40. Reaching the relevant observation leaf is included. The 24 energy terms below are the physical 128-word O₄ cells with relative indices 0,2,…,46 in X₅, absolute 512,514,…,558. In row r each such cell is radix-64 plane j=0,2,4 of the 128 physical opening words, with energy

    e = Σᵢ wᵢ digit(64,j,yᵢ)²,    wᵢ = 1 if 4 divides i and 2 otherwise.

There is one common discarded event of joint mass <exp(−104). On the remaining subprobability law, for any predetermined nonnegative weights sᵢ with sum t, the joint expectation of exp(Σ sᵢ eᵢ) is ≤M(t) exp(g), where

    M(t)=Φ(t)^32 Φ(2t)^96,    Φ(t)=mean_{x=−32,…,31} exp(tx²).
    t·10⁶       30      100      200     400     800
    all 24   .00033   .00033   .00033   .006    3.07
    first 12 .000004  .000004  .000004  .006    3.07

These are single prices for the whole bundle. Use Hölder with powers t/sᵢ. For intermediate t the checker also verifies .00033 for positive multiples of 50 through 200, .006 through 400, and 3.07 through 800. Interpolate the entire log bound including log M between neighboring multiples or between zero and 50. Relative to log M(t) interpolation adds at most .035 by (log M)''≤416·1024²/4 and the interval length. Each cell also satisfies, jointly with the rank and admission tests,

    Pr[e≥x] ≤ M(.0008) exp(.50−.0008 x)   for 120000≤x≤180000.

This last inequality even includes the discard. Nothing here implies stochastic independence of these cells or a conditional distribution given the realized Z₄. In the first twelve cells, rows 0–3, the data are known upon fixing the point and the actual pre-T₃ leaf. They can be used after a later bound uniform on this leaf and point, just as in finish4.md. These cells use only the earlier ranks and L3 premise. Rows 4–7 share T₃ and compression bits with Z₄. Their estimates omit the later L4 pass test before comparison. If retaining a function of Z₄, either use Hölder with a separate valid moment or prove the required uniform charge in a reservation order.

Replay in this directory, after finish4.md and earlier.md.

    clang++ -std=c++17 -O3 bins_o4.cpp -o bins_o4
    ./bins_o4 > bins_o4.hist
    python3 -B cellcheck.py

The helper scripts are angles4.py, cellshape.py and light4.py. As in finish5.md all decisive numerical comparisons use rational or integer arithmetic.

## Observation order and discard

Use the fresh common ρ∈K⁸, Q=|K|=p⁴, p=2³²−99, η=2³²/p. Follow finish4.md for the X₃ and Z₃ comparisons and the finite ratio R=ρ₀/(1−ρ₀). In estimates using a single prospective L3 attempt the total price is <41 since 40η^(128·306)<41. The original support law and earlier tests are unchanged. Keep the rank exceptions of cert4.rank, including the high-only case. That script used a price 4100, so divide by 100 and add another copy of the endpoint terms without that price. The ordinary G for a single opening row now requires affine span 32 over K after combining even and odd vertices at R. Require each of the four whole row tests at R=32 directly, costing ≤41·4·2·16^(−4·96). Each remaining row loses at most 32 ratios. Boolean coordinates and lost ratios are priced below, apart from the explicit rank exceptions.

For rows 4–7 use earlier.md. Charge two or more Boolean axes, and any of the four endpoint scores Dᵣ>1/64. The individual first moments on the remaining axis cases are ≤d=2⁻¹⁷⁰+16/(Q·2³⁸). The additional exclusion is ≤4 binom(8,2)/Q² +4·64d. Together with the earlier exceptions the cost is <exp(−104). These exclusions depend only on the pre-T₃ data and the common point. They may be charged once on the actual reaching tree before any L4 or later price. A retained row uses a full T₃ and suffix comparison, density η^(128·102), with its prescribed protected groups. For either physical weight w the ratio (η Φ(2wt)/Φ(wt)²)⁸ is ≤9 through t=.0008 by convexity and the checker. The lane-pair argument gives a factor ≤exp(96√Dᵣ) for the 16 pairs. Integrating this factor costs ≤1+96 exp(12)√d since Dᵣ≤1/64. Including the field density on the output the excess ≤.00033 follows. All later tests may be dropped for these nonnegative estimates. This argument also gives the stated tail bound for these rows.

## A character bound retaining the selected mass

Fix one of rows 0–3, and any fixed nontrivial additive character on its 128 physical words before digit decomposition. It is the trace of a nonzero K-linear functional h on its 32 logical lanes. Refer to finish4.md for Aⱼ,Bⱼ in this row on j=0,…,127 and the grid recombination Aⱼ+32 Bⱼ. For this proof keep only the actual reaching event up through L3 with the earlier ranks and admission. At a non-Boolean ρ₀ keep G. Allow all seven other independent axes, including Boolean values. On this subprobability law the absolute expectation of the character is ≤2⁻¹⁵⁹. The constant character costs at most one. The following proof explains why the prospective selection price does not multiply the constant Fourier term.

For a fixed non-Boolean ρ₀, the character phase is a K-valued multilinear polynomial evaluated in the trace, including the common nonzero scalar 1−ρ₀. Separate the other axes into u,v,w and four parameters z. Write the trilinear part as

    F = A(w) u v + B(w) u + C(w) v + D(w).

The four polynomials in w are affine. Their coefficients are multilinear in z. For good z require A₁≠0 and the two determinants of the coefficient pairs (A,B), (A,C) nonzero, where A₁ is the linear coefficient. At fixed w with A≠0 the u,v character average equals Q⁻¹ times the character of D−BC/A. At the unique root of A the average vanishes. Changing variable from w to A gives a constant plus a linear term and a nonzero reciprocal term. For any nonzero pair of parameters a,b, not both zero, the complete sum on x≠0 of the additive character of ax+b/x has modulus ≤(3Q⁴/(Q−1))^(1/4). Indeed its fourth powers summed over all a,b count Q² times the quadruples of nonzero elements with equal pair sums and equal reciprocal pair sums. At zero pair sum there are ≤Q², and otherwise the product is determined and there are at most two orderings for the second pair. The nonzero pair has Q−1 distinct scalings (ta,b/t) with the same sum. This proves the bound directly. After averaging the contribution on good parameters is ≤3·2⁹⁵/Q².

If the product of the three trilinear tests is not the zero polynomial in z, the bad parameters have mass ≤20/Q by total degree. The conditional average there is ≤2/Q except when all seven nonconstant coefficients in u,v,w vanish. This follows by summing u,v first if A is not identically zero, then using B or C if possible, or averaging the affine D.

Let V(z) be the vector of these seven coefficients. Require V(0),V(eᵢ) to be independent over K for each of the four coordinate unit vectors eᵢ. This bounds Pr[V(z)=0] by 12/Q². Indeed isolate the first parameter as z₁. A two-row determinant of V(0,z′),V(1,z′) is not identically zero and has degree ≤6. If not both vectors vanish, a zero requires that determinant to vanish and then fixes at most one z₁. If both vanish retain just V(0,z′)=0 and recurse. The remaining degree charges are 4,2,0, and the terminal constant vector is nonzero.

Verify the test at R=32 on the earlier donor grid using the actual choices only through a nonnegative failure event. Remove the common scalar before this check. Every one of the 128 independent vertex values h(Aⱼ+32 Bⱼ) has maximum atom a=16⁻⁴ by recombination. On each of the 16 disjoint trilinear cubes the product of the three tests is a nonzero degree-five polynomial in the eight vertex values, since passing to coefficients is invertible and the three conditions can clearly hold simultaneously. The probability all 16 fail is ≤(5a)¹⁶ by the polynomial zero bound for independent coordinates of maximum atom a. Conditional on the constant vertex of a cube, hitting a codimension-t subspace with V costs ≤aᵗ by independent pivots. Thus the four independence tests fail with probability ≤4(a⁷+a⁶). Pay 41 times the sum. On every other actual leaf, the witness cube and four independence minors remain nonzero except at ≤5+8 ratios, by their degrees in R. In these exceptional cases and on the failed-test mass use 8/Q by G and the derivative argument. In total

    3·2⁹⁵/Q² + 52/Q²
      + (8/Q) [41((5a)¹⁶+4(a⁷+a⁶)) + 13/(Q−2)] < 2⁻¹⁵⁹.

The witness tests can depend on the character. Their failures are charged inside each Fourier estimate. No simultaneous union over characters is required.

For farther tails an alternative bound uses the prospective price 41 on the entire positive polynomial integral. Now require all axes non-Boolean and G, and use the signed estimate 2⁻²³⁵ of finish4.md. The proof there works directly with dimension 32 and degree 32 in place of 112; cellcheck.estimate checks the arithmetic. For the 2⁻¹⁵⁹ comparison the nonnegative polynomial permits enlarging the seven remaining axes to the unrestricted grid before the signed integral. All constants below are uniform on the fixed translations.

## Ratio and Boolean prices

For the row in question the discarded-from-regular but retained ratios and Boolean classes have total mass ≤48/Q. The affine tests of finish4.md leave rank two on each pair on its active vertices. The other axes can be unrestricted in these positive upper comparisons. Their characters have bias ≤8/Q. Apply Jensen across the sixteen eight-word blocks with probabilities proportional to their common weights. At total tilt t each block needs per-word tilt u=28t. The resulting extra expectation is at most

    (48/Q) [η⁸ Φ(u)⁸ + (8/Q)(400 exp(1024u))⁸].

For the Fourier sum used here, one period of the exponential of the square has cyclic second-difference absolute sum ≤4 exp(1024u) by convexity away from the wrap. Its nonconstant coefficients are at most exp(1024u)/32 times the corresponding square coefficients, by the second difference identity of bias.md. The repetition and real-frequency bounds below for a single square cost <12000, hence 400 suffices including the period mean. This price is included in both the MGF and per-cell tail comparisons.

## Three upper functions for the digit square

Use the period-64 estimates of bias.md and the periodization proof of finish4.md. Let y be centered. Write Dⱼ(y) for the square of digit j continued periodically on all integers without the field wrap. The following upper functions f are tabulated in bins_o4.cpp. Each model uses a center u and A bounding the absolute Fourier sum of f−u. Define X=Σ wᵢ f(yᵢ) and Z=(X−224u)/6240.

    model   j      function                 u      A       maximum degree of P
      0     0      fade δ=.004            342    3000          16
      1     0      fade δ=.04             360    2150          26
      6     0      fade δ=.01             347    2620          25
      2     0      peak                     256    1650          31
      3     2,4    smooth square            360     715          30
      4     2      fade δ=.08             344    2020          16
      5     4      fade δ=.08             344    2480          16

For a fade use

    α=max(0,(|y|/p+δ−1/2)/(2δ)),
    f=Dⱼ(y)+α(H+Dⱼ(y−sign(y)p)−Dⱼ(y)).

Use H=1024 at j=0, H=63 otherwise. At j=2,4 a shift by p is congruent modulo the digit period to a shift of magnitude 99, shorter than one run 64ʲ. Adjacent balanced squares differ by ≤63, including at the wrap. Thus f dominates Dⱼ. The periodization window multiplier at distance t is sinc(t)sinc(2δt) as in finish4.md. The tent correction costs ≤H/2 in Fourier sum.

For the peak let b(y)=128 max(0,|digit(64,0,y)|−24) on the infinite periodic grid. Use f=b(y)+max(0,(|y|/p−.2)/.3)b(y−sign(y)p). This is periodization with a window one on [−.5,.5] and linearly falling to zero over .3 on either side, hence multiplier 1.3 sinc(1.3t)sinc(.3t). Since D₀≤576+7b/16, e≥x implies X≥16(x−224·576)/7. The period-64 Fourier magnitudes of b/1024 are 1/8 at zero and sin²(8πh/64)/(512 sin²(πh/64)) elsewhere, by convolution of a length-eight box and its reversal.

For model 3 use f=(64‖kⱼ y/p‖+.52)² from finish4.md since b₂,b₄≤.52. This dominates Dⱼ pointwise. Its nonconstant absolute Fourier sum is ≤2048/3+32·.52. The histogram uses the permutation y↦kⱼ y of the field.

Here are details for angles4.py. For all low fades and the peak use the exact 64 mode magnitudes and sum the absolute periodization multipliers at shifts i+d where |d|≤1/2 is the nearest signed mode mismatch. For multipliers a sinc(at)sinc(bt), the tail beyond |i|=N costs ≤2/(9b(N−1)) by reciprocal squares. In the peak discard the h=i=0 frequency before grouping. The interval estimates use 3.14<π<22/7 and sine bounds as in bias.md. At j=2,4 for δ=.08 the summed multiplier is ≤1+2|sin πd|, by retaining the nearest term and using

    π⁻¹ Σ_{l≥1} (1/(l−1/2)+1/l) min(1,1/(.16π(l−1/2))) ≤ 2.

Use terms through 100 and the integral tail. angles4.high is the repetition estimate of bias.md with this factor 2 or the unsmoothed factor 15. More explicitly, n=64ʲ, r=1,…,63 and a=r/64. The contribution with coefficient C=2 or 15 including the conjugate frequencies is bounded by

    [((1+C min(1,312a/n))/a + 1+log(n/2)+6.1 C)/π
       + (1+C)(1/8+1/n)] / sin(πa).

This follows from the two reciprocal-sine terms there, keeping h=0 separate. The unsmoothed centered square thus costs <12000 at j=2,4 and at j=0 by 16·683. The constants for the upper functions include the shift between their actual mean and u. It is bounded by five except for the peak where it is ≤100, by exact bin counts.

## Tail certificates

The histogram generator enumerates all p field words. Low and peak functions are even, and model 3 after permutation is even. The high fades evaluate both signs separately. The bin reports floor(16 f). For the smooth square it first rounds each summand down on the 2²⁰ grid. The error in using bin/16 is ≤1/16+2·68/2²⁰<1/15. All unsigned operations in the higher digits use only the low bits of a power-of-two modulus. Signed interpolation products are below 2⁶³ by the displayed ranges. The exact independent weighted moments for these bins are computed by integer binomial convolution.

For each candidate degree d the script uses a rounded monic polynomial chosen by a three-term recurrence for the bin distribution, then multiplies by 10³⁰ to obtain integral coefficients. The choice is heuristic and the following bounds are exact. With Z₀ the normalized bin sum, the independent square moment of this scaled P is bounded by

    I = (Σ_j (224/(15·6240))ʲ ‖P^(j)(Z₀)/j!‖₂)².

This is the triangle inequality after Taylor expansion. Bin moments are rounded to integers on scale 10⁹², allowing one unit times each absolute coefficient when bounding the dot products. Put C=(Σ |Pᵢ| (224 A/6240)ⁱ)². On the retained regular part with no Boolean axes the integral of P(Z)² is bounded by

    min(I+2⁻¹⁵⁹ C, 41(I+2⁻²³⁵ C)),

with appropriate upward roundings. For the first bound, the signed estimate applies separately to each nonconstant character while the constant coefficient is a nonnegative independent square moment. For the second bound the positive polynomial integral is compared to the earlier grid before expansion.

For each x use X≥x except for the peak where use the floor of 16(x−224·576)/7. Put z equal to that threshold minus 224u, divided by 6240. A polynomial is used only after checking all its Taylor coefficients at z are positive. Thus P is positive increasing from z onwards, and division by P(z)² gives a tail bound on the retained regular part. Minimize with one across the valid polynomial choices and applicable envelopes. The checker takes spacing 200 from 115000, and uses each bound up to the next grid point. All threshold and divisibility checks use integers.

## From tails to MGFs

For the direct comparison let Z now denote the actual centered cell energy divided by 6240, centering at 224·341.5. For cap c put r=(c−224·341.5)/6240 and θ=6240 t. For even d the positive polynomial

    P(z)=Σ_{i<d} (θz)ⁱ/i! + exp(θr)(z/r)ᵈ

majorizes exp(θ min(z,r)). Below r this follows from the integral Taylor remainder divided by zᵈ, which is nondecreasing in z. Above r the last term suffices. The nonconstant error is ≤2⁻¹⁵⁹ Σ Pᵢ(224·12000/6240)ⁱ. The independent polynomial expectation costs the exact uniform balanced digit-grid moment times η¹²⁸ by positivity. Multiply by exp(t·224·341.5). Use d=22 and c=229376 for t≤.0002, d=22 and c=130000 through .0004, then d=20 and c=115000. For c below the maximum add, starting at x=c, the preceding regular tail times exp(t(x+200))−exp(tx) at each grid point. The code uses an upper exponential geometric sequence whose initial value and ratio are both rounded up, so the increments are also upper bounds. Add the separate ratio and Boolean price at t. This gives the table, with the .0008 excess actually <3.069 for the first twelve.

## Finer single-cell Chernoff table

For x/1000 in the consecutive half-open intervals starting below, each of width five, replace .50 in the initial tail inequality by the corresponding g. This table includes the entire common discard.

    start    120    125     130     135     140     145     150     155     160
    g        .50    .50    −.68    −.64   −1.27   −4.10   −5.58   −5.46   −5.47

    start    165    170     175     180     185     190     195     200     205
    g      −5.06  −4.36   −3.43   −2.30   −1.10   −1.46   −4.58   −6.78   −6.01

Use the same regular grid-point bounds. Add the anomalous-axis expectation times exp(−tx) at t=.0008 for the first two intervals and .0003 afterwards. For rows 4–7 the first two intervals use the MGF table. For the others write u=η¹²⁸ M(.0016) exp(−.0016x). Under independent field words the event has probability ≤u. On a retained point the joint divergence of all 32 independent translated logical lanes is at most (1+Dᵣ)³²−1≤64Dᵣ. Thus Cauchy and the integrated endpoint score give η^(128·102)(u+8√(du)). Add exp(−104) to cover the discard in all cases. Compare to M(.0008) exp(g−.0008(x+200)) on the full width-200 bin. All limits for this refinement are checked by cellcheck.cdf and integrals.
