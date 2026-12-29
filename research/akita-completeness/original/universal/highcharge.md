# Eliminating the realized high digits from the four-column test

Fix an arbitrary input, ordinary query and passing root proposal in the [fresh experiment](outputlaw.md). All bounds average over such proposals without normalizing by later passage. Use the original L2 masks. No setup surjectivity, donor positions or independence between low and high response digits is assumed.

**Unrestricted reduction.** The first test below uses just the lower two response digits, together with quantities determined before the L2 masks. The pre-mask quantities include the [fresh endpoint](../EndpointLaw.lean), which can be sampled ahead of the masks. The test needs no source counts. It removes the realized high digits even when a single column is responsible for the large score.

**Further reduction.** With the 4+4 sources of [coupled](coupled.md) one may also remove the realized low digits and 118 or 126 image products. A bound for the remaining weighted tail is still needed. The remaining random response digits in that statistic are exactly the **middle** ones. The charge for the high digits uses the joint response operator on the input X₂. It need not be small for arbitrary X₂.

Run [highcharge.py](highcharge.py) after [bandclasses](bandclasses.md), [prefixweighted](prefixweighted.md), [tilegram](tilegram.md) and their prerequisites. These computations check the numerical estimates in this written argument.

## Charging a weighted selection of high cells

Let j denote a physical column in [the actual layout](../columns.md). Write Vⱼ for its energy with the binary allowance and Hⱼ for just its high pair. This pair consists of cells p,p+512 of the integer response with p=171(j−2) mod 512. On L2 admission, Hⱼ sums the squares of ⌊(x+136)/256⌋ with weights 1,2,2,2 repeated. The interval in [Stock.admits](../StockSampler.lean) is [−2184,1911].

Use r=1.00435 throughout. Let A be a nonempty selection of at most four distinct columns and let M be A itself or A with one member repeated once. Sums over M count multiplicities. At fixed X₂ form the real matrix R of the linear map from the 30 by 128 prospective masks ξ to the selected response entries, scaled by the square roots of the packing weights. For a repeated column include both copies. Take

    G=RRᵀ,    T=tr G,    L≥‖G‖,    W≥tr(G²),    v=.266.

These statistics are defined on X₂ alone. One may use exact values or certified upper bounds. To define g_q(M) for q in {5,9,14}, always allow 28672 |M|, and take zero if T=0. Otherwise take the minimum with the following entries for i=0,…,7. Write

    a₀=0,    aᵢ=(256i−136)² for i≥1,
    d=(2i+1)/(aᵢ₊₁−aᵢ),    b=i²−aᵢd,    s=2vq · .00434057 · dL.

Use an entry only for s<1. Its value is

    448 |M| b + vd [T + min(W/L,T) (∑_{h=1}^{15} sʰ/(h+1) + s¹⁶/(17(1−s)))].

For fixed X₂ and the original fresh mask law this gives

    E [1_{L2 pass} r^(q ∑_{j∈M} Hⱼ)] ≤ r^(q g_q(M)).                 (1)

Indeed each digit square is at most b+dx² by the checked chords. Squaring the linear map gives ‖Rξ‖². Apply the [Gaussian integral](tilegram.md) with proxy v from [sharpone](sharpone.md). This uses the independent fresh mask rows with their actual colex supports. No coordinate independence within a mask is required.

For eigenvalue λ write u=2vq(log r)dλ. In the logarithm of the Gaussian bound its contribution is −log(1−u)/2. The linear terms give vq(log r)dT. For h≥1 use u^(h+1)≤2vq(log r)d (λ²/L) sʰ and bound the series tail from h=16 by a geometric sum. This gives (1) since log r<.00434057. Replacing the test by the chord on passing paths precedes dropping the pass indicator. Outside the passing range there is no digit claim.

## A sampling bound without a maximum

Take the 25 classes g, their weights qⱼ=uₙ/∑_{i∈g}uₙᵢ and factors F_g in [bandclasses](bandclasses.md). Here n=nⱼ is 9 or 10. Let w_g=∑_{i∈g}uₙᵢ/499.2. Write xⱼ=max(.36,Pⱼ/uₙ), using the [rotation prices](rotationgain.md) with the pre-setup flag σⱼ. Active means Pⱼ/uₙ>.36. Take Cₙ′ from [coupled](coupled.md), and put

    Nⱼ = 9632+(n−2−σⱼ)5170+1024.
    zⱼ = Cₙ′ r^(Vⱼ−Nⱼ) if active, and .36²⁷ otherwise.
    c(9,0)=67713,   c(9,1)=61413,   c(10,0)=71753,   c(10,1)=60753.

Thus zⱼ≥xⱼ²⁷. For each ordered distinct four-tuple in g with active sublist A give the product ∏ qⱼ zⱼ the multiplier

    1 + ∑_{i∈A} r^(Vᵢ−c(nᵢ,σᵢ)−3000).

Let U_g denote the sum of these weighted products. No sampling is added to the prover.

For m=∑_{j∈g}qⱼxⱼ the improved bound is

    U_g ≥ .78 F_g (1+58(m−1)).                                         (2)

The proof uses the first three factors of [bandclasses](bandclasses.md). For k≤3 draws left and current normalized mean m′, their product through k multiplies min(m′,m′ᵏ)²⁷. To allow m′>1 use the same proof as [triad](triad.md). In the small-entry case the first step gains (m′)²⁷ by Jensen and deleting an entry leaves mean at least γm′ with γ=1−.15δ/(wₖ−δ), using the notation there for the bandclasses recursion. In the large-entry case keep one entry y m′, y≥1.15. Deletion leaves mean at least min(1,m′) max(.36,1−q(y−1)/(wₖ−q)). This gives the endpoint bound of that recursion also for m′≥1.

For four draws we can assume m>57/58. If every x<1.13 then every x<1.15m. The small-entry case gives at least F_g min(m,m⁴)²⁷. Both m²⁷ and m¹⁰⁸ dominate .78(1+58(m−1)) by minimizing the power divided by the positive affine function.

Otherwise use all four placements of one member of weight q and value y=x≥1.13. Put u=(m−qy)/(1−q), the remaining normalized mean. Take the least energy e in this member's actual price bin. Beyond the last bin take its least saturated value. The checker verifies for every possible weight, flag and such bin

    4q Cₙ′ r^[e−N+max(0,e−c(n,σ)−3000)]
        ≥ .78 (1−.15q/(1−q))⁸¹
            max_{a=27,81} sup_{u≥.36} [1+58(qy+(1−q)u−1)] / uᵃ.

For (A+Bu)/uᵃ with B>0 the supremum is attained at max(.36,−aA/((a−1)B)). This is a rational check. Since q≤δ, the fourth factor of F_g is at most (1−.15q/(1−q))⁸¹. Apply the three-draw result on the remaining entries to get (2).

On S outside the rotation exception, bad admission p₃<1/40 gives ∑ Pⱼ>499.2. Hence ∑ w_g m_g>1. Summing (2) gives

    ∑g w_g U_g / (.78 F_g) ≥ 1.                                      (3)

The weights sum to one. The bound uses the whole price sum without charging the union over 25 possible winning classes.

## Sufficient test for every input

Consider the expectation of (3) on S. For a simple upper bound expand each tuple by a choice of active positions A. On A replace the z factors by their active expression, elsewhere use .36²⁷, and drop the activity indicators. In the expansion use M=A for the base term and M=A with i repeated for the extra term indexed by i∈A. The only mask-dependent quantity left in each term besides admission is then r^(∑_{j∈M} Vⱼ). In particular keep −Nⱼ just once for each j∈A, and keep −c(nᵢ,σᵢ)−3000 once in that extra term.

At fixed earlier data up to the fresh L2 masks, including the endpoint, replace the masked expectation of this last exponential with its L2 passage indicator by

    min_q r^g_q(M)
        ( E_ξ [ 1_{L2 pass} r^[(q/(q−1)) ∑_{j∈M} (Vⱼ−Hⱼ)] ] )^((q−1)/q).    (4)

Use value one as an upper bound for M empty. This follows by Hölder and (1) separately at each earlier history. The history can pick its best q. The remaining L2 indicator may also be dropped with the integer periodic extension on the two lower planes.

A sufficient remaining target is that the resulting sum integrated over the first two fresh passes and the other earlier data is at most .99151 · 2⁻¹³⁶. Add the .00049 · 2⁻¹³⁶ [price exception](rotationgain.md) and apply [Stock.fresh_exceptional](../DrawLaw.lean). Formula (4) can also be used only on the histories lacking the sources below with a corresponding share of the budget.

## With four earlier and four late sources

Take either the 118 or the 126 products. Require the source availability in [bandclasses](bandclasses.md), meaning at least the specified four groups of each kind in each of the five parent classes. This is an additional hypothesis for the rest of the note.

Use the good measure of the corresponding calculation. The additional simultaneous [tilegram](tilegram.md) singleton caps cost below 2⁻¹⁴⁷. For these caps let g_∞(M) be the sum of those individual high bounds over M. For a set A of k active columns in one of the 25 classes let

    J = ∑_{j∈A}(Lⱼ−9632),
    β = r^[∑_{j∈A} (Iⱼ−(dⱼ−σⱼ)5170)].

Lⱼ is the paired low energy and Iⱼ the covered images. From [coupled](coupled.md) or [prefixweighted](prefixweighted.md) use the actual bound Z on the integral of β r^J for that occurrence profile. It is computed before the sampling weights. Let M₀ be the bound on the integral of β and Mᵢ the signed moment bounds through order 192. They use the earlier good measure before the extra L2-dependent restrictions. There is no assertion that J and β are independent.

For each finite q use p=q/(q−1). Compute Z′ bounding the integral of β r^(pJ) just as for Z, keeping β unchanged. Use the same moment bounds, cap Cₖ and even Taylor argument with p log r instead of log r. The degrees and transition points in order of k are (102,8000), (120,12000), (86,11600), (74,12800).

The checker computes a nonnegative integer shift ℓ_q(A) with

    (Z′)^(q−1) M₀ ≤ r^(q ℓ_q(A)) Z^q.

Set ℓ_∞=0. For q finite the positive terms use upward rounding, with exact powers of r at fractional exponents bounded by rounding the exponent outwards. Floating-point choices of shifts and even orders are checked by integer bounds. With the profile arguments (k,o,x,prefix) of [prefixweighted.py](prefixweighted.py), [offsets](highcharge.py) returns the three shifts in order 5,9,14. For 118 use the bandclasses profile with prefix=0.

Use the following price determined by X₂ and the addresses alone,

    G_A(M) = min_{q=5,9,14,∞} (g_q(M)+ℓ_q(A)).

For the good measure on S we have

    ∫ β r^[J+∑_{j∈M} Hⱼ−G_A(M)] ≤ 4 Z.                                (5)

For finite q use Hölder with measure β times the good measure. The first integral uses pJ. The q-th power for the other factor before the constant shift costs at most M₀ by (1). In that factor drop the extra restrictions before averaging the L2 masks and keep L2 passage. The image weight β is known before this draw. Thus each choice costs at most Z. For the infinite choice use the simultaneous high caps directly. Since the q giving the best charge can depend on X₂, sum all four bounds. This is the step permitting both low and high terms to be removed despite their shared masks.

## Remaining estimate

Let D be the maximum of zero and the following two expressions for all nonempty subsets A of at most four members of one class, and all i∈A. Write A+i for the multiset with i repeated and k=|A|. Define

    R⁰ⱼ = Vⱼ − Lⱼ − Hⱼ − Iⱼ − (nⱼ−2−dⱼ)5170.

This leaves the two middle planes, the L2 opening where present, the uncovered images and the binary allowance, with the indicated centering. For a vector h=(h₁,h₂,h₃,h₄) use

    ∑_{j∈A}(R⁰ⱼ−hₖ) + G_A(A),
    ∑_{j∈A}(R⁰ⱼ−hₖ) + R⁰ᵢ − 1700 + G_A(A+i).

The following are upper bounds for E_fresh [1_S 1{p₃<1/40} r^(−D)], in units of 2⁻¹³⁶. These include all common losses.

| Image products | h | Upper bound |
|---:|---|---:|
| 118 | 1024, 1024, 1024, 1024 | .0131 |
| 118 | 2600, 1800, 1500, 1390 | .263 |
| 126 | 1024, 1024, 1024, 1024 | .017 |
| 126 | 2400, 1600, 1400, 1260 | .304 |

To see this, multiply (3) by r^(−D). In an active sublist use

    ∑_{j∈A} (Vⱼ−Nⱼ) = J + log_r β + ∑_{j∈A} (Hⱼ+R⁰ⱼ−1024).

The singleton caps on Lᵢ and Iᵢ imply Vᵢ≤c(nᵢ,σᵢ)+Hᵢ+R⁰ᵢ. This follows from the formula for v in bandclasses after subtracting 2400.

For the first term in the tuple multiplier use (5) at M=A. For each extra term use (5) at M=A+i. This leaves a factor r⁻¹³⁰⁰ on each such term since 3000−1700=1300. Drop activity indicators on these positive tests. The unchanged factors for an active sublist are its weights, the Cₙ′ and r^[k(hₖ−1024)]. Bound the inactive weights as in bandclasses. Thus the coefficient calculation of bandclasses or prefixweighted applies with the additional class multiplier w_g/.78, and overall factor 4(1+4r⁻¹³⁰⁰). This last factor also safely covers the all-inactive term. Add the common losses once.

Consequently each entry is an ordinary probability bound on bad admission with D=0. For example, using the fourth line, a sufficient **unpaid** condition on requests with the source counts is

    Pr_fresh[S, p₃<1/40, D>0] ≤ .688 · 2⁻¹³⁶.

One may instead bound the smaller integral of 1−r^(−D) on these histories. The latter still needs an estimate on the real law. The charges do not imply a distribution of the realized middle digits and do not pay for missing 4+4 sources. To combine different source cases, use their masses with the original root probabilities, without conditioning on a rare event or charging the full budget separately to multiple branches.
