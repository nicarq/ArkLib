# The Z-fed openings under an affine span test

This gives a finite endpoint calculation for the part U of the opening energy left as a hypothesis in three.md, earlier.md and pair.md. It uses the original challenge experiment, StockSource.openingTrace as defined under AkitaOriginal.Stock in original/StockSource.lean, and the field and trace identification of images/partial.md. It concerns the original first-passing process with the same fixed input and query. No independent endpoint is introduced for different rows.

## Statement

At stage h=3,4,5, let n=6,4,4 and let Uₕ be the sum of the energies of rows 0,…,n−1 of that opening after balanced decomposition and packing. These rows of Xₕ consist entirely of the previous response digits. Let d=9,8,7 be the number of independent stage-h opening coordinates in K, where p=2³²−99, K has Q=p⁴ elements, and η=2³²/p. On an earlier leaf before T_{h−1} these input rows are fixed, and the stage-h point is fresh by original/Challenge.lean. Equivalently one can choose a later leaf fixing the source and stage-h search, provided the point is still independent uniform.

Use the affine span test below. The following are bounds on every such leaf, with no assumption on later events.

    h      u           c       a·10⁶    k
    3     740,000     895,000   180     42
    4   1,700,000   2,040,000    80     40
    5   1,580,000   1,710,000   103     21
    5   1,624,000   1,820,000   103     30

For every 0≤s≤a,

    E[1{Uₕ≤c} exp(s(Uₕ−u))] ≤ 1,      Pr[Uₕ>c] < 2⁻ᵏ.

All expectations here are over the actual common endpoint. Thus with Cₕ≤0 one can use the higher ceiling c in the indicated joint tests while retaining the moment price of u as described at the end. The standalone 2⁻ᵏ tails are much larger than 2⁻¹³⁸ and do not close an unconditional theorem. Nor is the affine span premise established for every earlier source. If 0<Cₕ≤v is allowed, add sv to the log price.

## Test and Fourier bias

Stack the n input cells at each column as one vector xⱼ in K^(32n), using the two-bank isomorphism of images/partial.md. Form the matrix with rows xⱼ−x₀ for j>0. Require its right kernel over K to contain no nonzero vector supported in 24 or fewer coordinates. Full column rank suffices at h=3,4. At h=5 the matrix has only 127 rows. Rank 127 and a generating kernel vector with more than 24 nonzero entries suffice.

For every nontrivial additive character on at most 12 of the physical coefficient words in the opening **before decomposition**, its expectation has modulus ≤(d−1)/Q≤8/Q. Indeed its linear functional over the prime field pulls back to a nonzero functional on the logical K lanes by the invertible packing map. A physical coordinate involves at most two such lanes, so the trace representation has at most 24 nonzero K coefficients. The polynomial inside the trace at the endpoint is the multilinear interpolation of this K functional applied to xⱼ. Its values at Boolean vertices are not all equal by the kernel test. Pick an axis with nonzero derivative. The derivative has degree at most d−1 in the remaining axes. Its zero set has probability at most (d−1)/Q by the polynomial zero bound, and outside that set the omitted uniform axis kills the character. The axis may vary with the character.

## The sum of absolute Fourier coefficients of a centered digit square

Use the normalized additive Fourier transform and write A(f) for the sum of the absolute coefficients. The normalization is such that the constant function 1 has A=1. It follows directly by convolution that A(fg)≤A(f)A(g). We prove a bound for a **true** single-word digit function over the prime field including the wrap. Write b=32 or 64, l=6 or 5 respectively. Represent y by its centered integer. Define

    f(y)=Σ_{j<l} (digit(b,j,y)²−μ),   μ=85.5 for b=32 and 341.5 for b=64.

We claim A(f)<16,000 for b=32 and <38,000 for b=64.

First consider a real-frequency exponential exp(2πiθy) on these p representatives. Put d₀=dist(pθ,ℤ). Its nearest Fourier coefficient is bounded by one and the others have numerator |sin(πd₀)| divided by p times the absolute sine of their phase distance. For 0<x≤1/2,

    1/sin(πx) ≤ 1/(πx)+x

by sin t≥t−t³/6. Pair the bins at distances j±d₀ from pθ, j=1,…,N=(p−1)/2. The reciprocal sum 1/(j+d₀)+1/(j−d₀) is at most 2/j+(2/3)j⁻³. Since Σ j⁻³≤3/2 by the integral test, 2Σ j/p²<1/4 and log N<31·.694, the total norm is bounded by

    1+15 min(1,πd₀).

The notation 2Σ j/p² here means twice the sum of j divided by p squared. The recorded sine bound follows from π/(6(1−π²/24))<1.

For digit j put n₀=bʲ and L=b n₀. On the integers its square is periodic of period L. The period consists, up to translation, of the balanced digit squares with each value repeated n₀ times. This follows by iterating the quotient floor((y+b/2)/b), whose j-th iterate is floor((y+(b/2)Σ_{i<j}bⁱ)/n₀). The centered period has zero constant term. At nonzero residue r modulo b the magnitude for one unrepeated period is 1/(2 sin²(πr/b)), by the cyclic second difference: it equals 2 except at the minimum balanced digit, where one subtracts 2b. Repetition multiplies the magnitude at mode m≡r mod b by

    sin(πr/b) / (n₀ sin(πm/L)),      0<m<L.

Other modes vanish. Every L divides 2³², so conversion of this mode to the prime grid uses d₀=dist(99m/L,ℤ) in the preceding real-frequency bound. Translation inside the period changes only a phase.

For j=0 sum the resulting b−1 bounds directly. For j>0 use conjugate symmetry and sum positive m<L/2, doubling the cost. Write m=b h+r with h=0,…,n₀/2−1. The reciprocal-sine estimate decomposes the repetition multiplier into terms bounded by

    sin(πr/b) [ 1/(π(h+r/b)) + (h+r/b)/n₀² ].

The second term summed in h, with conversion factor at most 16, costs at most sin(πr/b)(2+8/n₀). In the first term retain h=0 separately at factor 1+15 min(1,312r/(n₀b)). For h≥1 the sum with the conversion factor is bounded by

    sin(πr/b) (H+15 min(H,6.1))/π,
    H=1+log(n₀/2).

Indeed Σ_{h≥1}^{n₀/2−1} min(1/h,312/n₀) is at most H and at most the integral from zero to n₀/2 of min(1/x,312/n₀), which is ≤1+log(156)<6.1. Multiplying these three terms by 1/sin²(πr/b), including the doubling, proves the bounds checked by bias.py. For lower sine bounds use reflection, 3.14<π and the sine series through the negative seventh degree term.

## Twelfth moments and the exponential majorant

Each physical word contributes its low digit squares plus a top square in [0,4], with weight w=1 or 2 in the final pack. There are 32n weight-one and 96n weight-two words. Define

    B=224n(l μ+4),    σ=9400 at h=3, 28000 otherwise,
    Z=Σ w f(y)/σ,    W=B+σZ.

The symbol σ is just a normalization. Thus Uₕ≤W≤Uₕ+4·224n. For any polynomial P of degree at most 12, each term of the expansion of Zⁱ involves at most i words. The character bias and convolution estimates above imply

    E P(Z) ≤ E_field P(Z) + (8/Q) Σᵢ |Pᵢ| Aⁱ,
    A=224n·(16000 or 38000)/σ.

Here E_field uses independent uniform prime-field words. For a globally nonnegative polynomial P the field term is bounded by η^(128n) E_grid P(Z). On the grid [−2³¹,2³¹) the l low digits are independent uniform balanced choices since bˡ divides 2³². The code computes moments exactly by binomial convolution on the centered variable 2x²−2μ and divides by (2σ)ⁱ after adding the weighted terms.

Use six nodes r in {±.6, ±1.9, ±3.4}. Let V(z)=∏(z−r)². For z≥(c−B)/σ the polynomial V is increasing, since this cutoff exceeds all six nodes. Applying the preceding inequality to V and dividing by V((c−B)/σ) proves the tail bounds.

For the tilted estimate put t=aσ and q=(c+4·224n−B)/σ. Take the degree-12 Hermite interpolant P of exp(tz) with value and derivative at the six nodes and value at q. Then P(z)≥exp(tz) for z≤q. In fact the interpolation error is a positive thirteenth derivative divided by 13! times V(z)(z−q), by repeated Rolle's theorem (subtract a suitable multiple of that product to force an extra zero at z). For z>q the interpolant is positive by the Newton formula in increasing node order, repeating the double nodes. All divided differences of the exponential are positive by the same repeated Rolle argument applied to their leading coefficients, and all Newton factors are nonnegative there. Consequently the field-to-grid estimate is valid on the whole real line, and P majorizes 1{Uₕ≤c} exp(a(Uₕ−B)).

The checker forms P as the sum of exp(tq)V(z)/V(q) and the six expressions

    exp(tr) Lᵣ(z) [1+(t−Lᵣ′(r))(z−r)],
    Lᵣ(z)=(z−q)/(r−q) ∏_{x≠r} ((z−x)/(r−x))²,

where the product runs over the other five double nodes. These have the required interpolation data. For the main term use signed linearity and for the error use the triangle inequality on coefficients. Round each exponential in the direction dictated by its resulting multiplier. The total is below exp(a(u−B)) for every line of the table. Hölder interpolation with the bound one at s=0 gives the result for smaller nonnegative tilts.

## Integration into the previous tests

One must apply the tilted estimate after the response and later opening integrations, where the pointwise estimates used to insert exp(su). Keep the indicator of Uₕ≤c and exp(sUₕ) instead. Before the comparison on T_{h−1}, the Z-fed rows are fixed and this factor depends only on the fresh endpoint. Later rank or pass indicators are removed in the same order as before. If Cₕ≤0 is imposed, replace it by zero pointwise while keeping the corrected image term. None of these comparisons conditions the point law on a later event.

* At L4 the aggregate calculation for the L5 energy uses tilts up to .000080. Its uniform maximum over face choices is valid at every retained point. Thus the larger ceiling 2,040,000 applies with the same prices and the common endpoint exception of earlier.md.
* At L3 the claim in three.md requires that the opening tilt **inside** the low integral be ≤.000180. On the exceptional face with a deterministic P₁₁ charge, bound U₃ by c. The extra relative term is still below .01 because (3/Q) exp(.000180(c−u+344960−115248))<.01 and M(s)≥exp(115248s). The regular term uses the tilted estimate. If a different response bound is used on different endpoint classes, a uniform envelope is required for this substitution.
* At L5 use the tilted bound on the principal pair estimate of pair.md. On skipped principal endpoints and on the fallback use the deterministic c, increasing the two respective costs by at most exp(.000103·196000) and exp(.000060·196000). The script checks that together with the inherited endpoint exception and the regular term, the price is below .72·2⁻¹³⁸ for either line at h=5.

The ceilings and rank tests still define restricted joint events. In particular, an actual unconditional result needs the remaining outside probability or a further joint argument. These estimates do not charge rank-test failures at zero.

## Replay

Run python3 -B bias.py beside law.py for the rational bounds. The optional endpoint.cpp checks the affine rank premise only on each supplied physical Xₕ input. Compile it with clang++ -std=c++17 -O3 endpoint.cpp -o endpoint and run ./endpoint h PATHS with the corresponding Lh_n0_input.i8 files. The code inverts the two-bank packing, uses the polynomial basis in a with a⁴=4a²−2 and original basis (1,a,a²−2,a³−3a), and reduces the first min(2ᵈ−1,32n) differences by exact elimination. At stage 5 it additionally checks the null vector against every difference. In the two archival batches all 96 files at each stage passed, giving ranks 192,128,127 respectively and every entry of the stage-5 kernel generator nonzero. This replay checks recorded inputs only.

## Further L3 tilts

At opening tilt a=.000200 the same proof with the L3 affine test and C₃≤0 gives the alternatives below, including the deterministic fallback check with a in place of .000180. The price is the additional log over η^(12·128) M(a)^12 inside the low integral in three.md. Use only one line. As there, the endpoint exception <2⁻¹⁶² is charged separately before selection.

     u        c       k      price
    705000   800000   31      2.84
    710000   825000   35      3.84
    725000   850000   38      6.84
    740000   875000   40      9.84
    755000   895000   42     12.84
