# Paying the donor covariance in the L4 proxy

Use the Full and five-donor comparisons of fivepredict.md, including their earlier admission, opening and setup premises. This alternative integrates the covariance price L of fivepredict.md on the actual prospective mask law. It uses no profile, shape or mean restriction on X₂. The checks in covtab.py supplement those in fivepredict.py, proxy.py, maskaverage.py, opened.py and ../l3/earlier.py. No fresh root query or independence among earlier products is required.

## Result and remaining expense

Use D of opened.md on the 25 non-donors, ℓ₀ of proxy.md, ℓ°,χ,b₃ of fivepredict.md. On eligible exteriors remaining after the overlap and occupancy exceptions below define

    M = D exp(3(χ−b₃) − 3(ℓ°−ℓ₀) − 3.032).
    R = (W−1−exp(6.5) M)₊.

Here W is as in predict4.md. On this good reached subprobability E M≤1.01². At the reference opening of cash4.md the joint E₄ price is below exp(−92) if E[1_eligible R]≤268, apart from external earlier comparisons. Indeed the price including the new mask exclusions is bounded by

    exp(−99) (1+1.01² exp(6.5)+268) + exp(−94) + 2⁻¹⁴⁵.

There is no donor-opening endpoint exception in this version. A useful split of what remains is

    A = S + 3(μ−χ−23.2) − log D,
    B = 3(ℓ°−ℓ₀),     C = 3b₃.

On μ>23.2 the unclipped W equals M exp(3.032+A+B+C). On smaller μ it equals exp(S). Thus an alternative sufficient pair of conditions is

    E[1_eligible exp(S)] ≤ 268,
    E[1_eligible M exp(A+B+C)] ≤ 1.01² exp(3.468).

Use the clipped positive excess R if either moment is too expensive. Under S=0 and A+B+C≤3.468 there is no excess. None of these residual bounds has been established on general requests. In particular the eigenvalue in A is that of the true comparison Gram, including its quadratic fluctuations.

## Covariance price over the five masks

Write c for the five mask vectors and m for five copies of L(M₀) from maskaverage.md, hence ℓ_d=⟨m,c⟩ is their part of both linear scores. For q=1,2,3,4 respectively the following log bounds hold on the prospective law:

    log E[1_good exp(3ℓ_d+qL)] ≤ .429 + q l_q,
    l_q = 1.212, 1.235, 1.274, 1.307.

Integrate D first at the fresh L2 point, since the score in M uses no O₂ cells. Remove L2 selection at cost 1.01 and use the weak lift and five-row grid comparison at cost 1.01. Given the masks and all non-donor cells, fivepredict.md gives E_grid exp(3(χ−b₃))≤exp(3ℓ°+L+.003). For the 25 other masks the exact deterministic colex log normalizer of proxy.md is below 1.386. Thus the log cost including the three donor-independent corrections is at most .003+1.386+.429+1.212<3.032. The same rule applies to the mixed moments in B and C at fixed non-donor data by retaining the additional factors, which do not depend on the five free rows. This removal cannot be performed in A, which depends on the actual varied response.

## Support and sign estimates

Use 155 selected taps across the five donors. For physical position i let nᵢ be the number landing on either of the two singleton intervals. Then eᵢ=310−nᵢ. With N the directed overlap at nonzero displacement i−j, remove any proposal with

    max nᵢ > 130,    N>112 except at displacement 64,    N₆₄>134.

The overlap estimate of ../l3/earlier.md with the radii in covtab.py costs at most 63·2⁻¹⁵²+2⁻¹⁵¹. Opposite displacements have the same count. For nᵢ use the full support shell divided by 2⁹⁸ per row. At radius r≥1 the five-row moment is at most

    [binom(128,31) ((3+r)/4)^31 / 2⁹⁸]^5

by the elementary symmetric mean inequality. Radius 14 gives price <2⁻¹⁷² per i. The union including the 1.01 selection multiplier costs <2⁻¹⁴⁵. These indicators precede all uses of unbounded integrands.

For a fixed ordered distinct pair i,j take c=|⟨vᵢ,vⱼ⟩| in the notation of fivepredict.md. Given supports, the inner product is a sum of products of two signs over the overlap edges, each with weights 1 or 2 from packing. The cycle argument of ../l3/earlier.md holds with the weights: a full cycle has negative product, so the product of the hyperbolic sines is subtracted from the product of coshes, for either tilt because each cycle has even length. A broken cycle has independent edge signs. Thus c≤2N and Pr[c≥j₀ | supports]≤2 exp(−j₀²/(8N)). At displacement 64 the two orientations cancel because the weight pattern repeats under 64. In that case c=0 and one may use overlap zero for the signed tail and the remaining lower cost, retaining the special high-frequency allowance below.

For an ordinary pair put m₀=max(nᵢ,nⱼ). The function nm bounds Pr[N≥n or m₀≥m] by a union of the same overlap and occupancy estimates at a finite grid of radii. For the special pair the overlap is replaced by zero in this calculation. The checker groups supports into nested rectangles m₀≤m, N≤n ending at (130,112). On each rectangle, the conditional price uses the sign tail with n in place of N. The code takes the running maximum of these prices, then allocates the largest permitted tail to each larger rectangle. This is stochastic domination for a nondecreasing step function, valid also on a subprobability after exclusion. The conditional sign tail calculation similarly allocates mass from successive survival differences, putting c=0 in the first bin ending at 1.

## Bounding one covariance

In items 1–5 of fivepredict.md use the following majorizations. Item 1 costs .000008 on ordinary pairs and .144 on special ones. Charge item 2 separately. Let r=310−m, q₀=2r and a=min(c₀,2n,r−155+n) with c₀ the sign-bin upper endpoint. For item 3 use r. For item 4 the true first-harmonic expression is bounded by substituting q₀,c₀ when c₀≤r−155+n. Indeed at fixed c each of the differences is nonincreasing in the actual sum q≥360 by (G/G₀)^360≥(1−G₀)/(1−G), and the expression increases in c. In the checker c₀≤2n. For larger c₀ omit both subtracted terms and use G^(q₀−2a)+G^q₀. To justify the cap on a, work before applying Pᵀ with weights one and two. At least 155−n unmatched positions occur on each side, hence q−2c≥2(155−n). At displacement 64 only c=0 is needed, and one may use G^q₀ for each term before subtraction, or the ordinary bound with effective n and sign bin as in the code. Specifically for the special pair the unrestricted inner product is zero, q≥2r and every substituted c≥0 majorizes it. For aliases bound the other three terms by G^q₀.

For item 5 with frequencies h≤l the two single costs sum to at least k=(h²+l²)r. For the smaller signed joint cost use k−2hla. For ordinary pairs this follows both from the bin and from the matched-support calculation: the common weight J and two unmatched weights u,v satisfy u,v≥155−n and J+min(u,v)≥r. Thus the signed joint norm is at least

    (l−h)² J + h²u + l²v ≥ (l−h)²r + 2hl(155−n).

At displacement 64 use c=0 directly. For the larger joint cost use k. Truncate both exponents as in fivepredict.md. This proves the function X(m,n,c₀), nondecreasing in the sign-bin endpoint. Integer powers are rounded outwards at denominator 10²⁴. Clipping positive upper exponents at 5000 is conservative.

## Assembly of L

Write k for the positive coefficient of V in fivepredict.md. Then k≤6302, k(Σ|gᵢ|)²≤1.265. The diagonal, item 1 and item 2 together cost at most

    k ((53+.144+.75)‖g‖² + .000008 (Σ|gᵢ|)²) ≤ .598,

using Cauchy on each displaced sum. For the remaining ordered pairs use exponential Jensen with weights |gᵢgⱼ|/(.014163)² and unused weight at zero. By the preceding support and sign integration the resulting log price per unit tilt of this off-diagonal part is at most .511 at tilt t=6 and .580 at t=8.

The final term is z‖Bᵀg‖² for z=92160·(85/4)/256². It is a quadratic form in the five masks with trace ≤5z·224‖g‖² and norm ≤z·128‖g‖² by the conjugate-pair and packing argument of maskaverage.md. For the requested moment q use Hölder weight q/t on the off-diagonal part and α=1−q/t on the linear and quadratic forms, taking t=6 for q≤3 and 8 for q=4. With v=.2625, trace bound T and norm bound J, Gaussian linearization at that power costs

    (qvTα + .429)/(α−2qvJ)

after taking the α power. Here 9v‖m‖²/2≤.429. The denominator is positive. Adding the diagonal and off-diagonal prices gives the table.

## Diagnostic only

Run python3 -B covdiag.py in the private replay directory after the earlier controls. On the same 2240 fresh proposals the respective means and standard deviations of A,B,C were (−.2951,.2852), (−.0001,.0981), (−.0063,.0763). S vanished there. The maximum combined A+B+C was .9940 rounded upward. This gives no universal bound on these terms or their joint law.
