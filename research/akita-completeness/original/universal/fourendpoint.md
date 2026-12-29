# Removing the L2 point from the four-column test

Fix the original request and ordinary query. Work on the [fresh experiment](outputlaw.md) with S denoting the three fresh passes. Use the original prior weights of passing root proposals and L1 points. No passage probability is used as a denominator. All terms in the remaining tests are known at or before [Stock.beforeOpening](../EndpointLaw.lean). The prover and proof size are unchanged.

**Scope.** The prepoint bound (3) below works for every input, every rank and every source count. An optional mask integration also removes realized high digits without requiring sources. The numerical bound (1) further removes the two low digits, both high digits and 126 image products from a single residual. It uses exactly the five parent classes of 4+4 sources in [coupled](coupled.md). The endpoint argument covers all eight planes of a row and all 30 rows on the same L2 point. There is a price even if no rank certificate is available.

**Open conditions.** A bound on the residual under the actual law is still needed. The 4+4 hypothesis is not known at arbitrary inputs. For nonraw rows the frequency of needing the larger centers remains open. None of these bounds alone proves the third field of [Stock.TierEstimates](../TierBudget.lean).

## Residual and cost

Use the 25 classes of [bandclasses](bandclasses.md), the 126 products of [prefixweighted](prefixweighted.md), and the physical addresses in [columns](../columns.md). Thus the product indices are

    B = {120,…,139} ∪ {160,…,229} ∪ {i ∈ [230,290) with i mod 10 ≥ 4}.
    Bⱼ = {i ∈ B with (30+i) mod 64 = floor(j/8)},     dⱼ = |Bⱼ|.

Write Vⱼ for the [rotation](rotationgain.md) energy with the binary allowance 224 on 80≤j<272. Write Lⱼ, Hⱼ for the paired low and high energies at the actual cyclic addresses, Iⱼ for the sum of the selected image planes, and Oⱼ for the L2 opening energy, zero on j≥240. Let nⱼ=10 on j<80 and 9 otherwise. Use the fixed structural flag σⱼ of rotationgain. Let tⱼ count the designated structural zero plus any further products in Bⱼ known structurally zero before setup, so σⱼ≤tⱼ≤dⱼ. Taking just tⱼ=σⱼ always works.

Set r=1.00435 and τ=11/5. Compute centers bⱼ by one of the two schedules below. Put

    Rⱼ = Vⱼ − Oⱼ + bⱼ − Lⱼ − Hⱼ − Iⱼ − (nⱼ−2−dⱼ)5170
         − 3400σⱼ − 5170(tⱼ−σⱼ).

After cancellation this uses only the two middle digits, the 174 remaining products, the binary allowance, the centers and the indicated constants. In particular no L2 point coordinate, value of the L2 opening, or reading being subtracted in this formula is needed.

For every nonempty k-subset A of a class with k≤4 use G(A) from the high-charge section below. For a single column j also use G★(j) from that section. Both are computed from X₂ and fixed addresses alone. Define D as the maximum of zero and all of

    ∑_{j∈A} (Rⱼ−hₖ) + G(A),
    τ(Rⱼ−h★) + G★(j).

There is no activity filter. Under the 4+4 hypothesis, in units of 2⁻¹³⁶,

    E_fresh [1_S 1{p₃<1/40} r^(−D)]
        ≤ loss + T₀ + ∑_{k=1}⁴ Tₖ r^[k(hₖ−1024)] + T★ r^[τ(h★−1024)].       (1)

The entries here are upper bounds. The loss is below .013345.

| Schedule | T₀ | T₁ | T₂ | T₃ | T₄ | T★ |
|---|---:|---:|---:|---:|---:|---:|
| A | .000020 | .000217 | .001330 | .001147 | .034540 | .004808 |
| B | .000166 | .001847 | .011337 | .009782 | .294604 | .015386 |

Using the unrounded coefficients gives the following bounds including the loss.

| Schedule | h₁, h₂, h₃, h₄ | h★ | Upper bound |
|---|---|---:|---:|
| A | 1024, 1024, 1024, 1024 | 1024 | .056 |
| A | 2100, 1500, 1350, 1110 | 1250 | .395 |
| B | 1024, 1024, 1024, 1024 | 1024 | .347 |
| B | 1770, 1270, 1180, 1040 | 1160 | .677 |

Each row is an ordinary bound on the bad mass where D=0. For the second row a sufficient remaining condition is

    E_fresh [1_S (1−r^(−D))] ≤ .597 · 2⁻¹³⁶.                                      (2)

One can restrict this unpaid integral to bad admission, at the cost of reintroducing the point into that condition. The unrestricted integrand above is known before the point. Use [Stock.fresh_exceptional](../DrawLaw.lean) at .992. When combining source cases, multiply their bounds by the original root and point masses and budget the common losses once.

## A bound without the 4+4 assumption

Use u₉=.816 and u₁₀=1.8336. In each class g let w_g be its total u weight divided by 499.2 and let qⱼ be uₙ divided by the class total. Use Cₙ′ from [coupled](coupled.md) and put

    m=17,    s=10,    f=.198,    Nⱼ=9632+(nⱼ−2−σⱼ)5170+1024,
    aⱼ = Cₙ′ r^(Vⱼ−Oⱼ+bⱼ−Nⱼ−3400σⱼ),
    xⱼ = max(f, aⱼ^(1/m)).

For a member of weight u=qⱼ let T(u) be the largest hundredth y≥1.50 with

    y ((1−uy)/(1−u))³ ≥ 1.25,

plus 1 for u≥.067 or .60 otherwise. The cubic factor makes the left side unimodal on [1.50,1/u]. For all class weights the test holds at 1.50 and the resulting T(u) is less than 1/u. Define

    E_g = ∑_{ordered distinct i,j,k,l in g} ∏_{v∈{i,j,k,l}} qᵥ xᵥ^m,
    B_g = ∑_{j∈g} (aⱼ / T(qⱼ)^m)^τ.

Take F_g by the formula below. At the prepoint stop let

    J = ∑_g w_g E_g/F_g,            J★ = ∑_g w_g B_g.

The pair (K,K★) is (17,5) for schedule A and (145,16) for schedule B. For an arbitrary prepoint weight 0≤W≤1, at every input,

    E_fresh [1_S 1{p₃<1/40} W]
       ≤ .00049 · 2⁻¹³⁶ + 2⁻¹⁴⁶
          + E_fresh [1_S W (K J + K★ J★)/.78].                           (3)

The 2⁻¹⁴⁶ fee can be dropped when omitting the first raw-row option of the center table. One may truncate the integrand multiplying W at 1. Any further prepoint restrictions can be retained on both sides, or removed at their prior cost.

There is also a test before the L2 masks with no source assumptions. Use W=1 and choose b from X₂. Expand each xᵐ by its upper bound fᵐ+a. A term with exponent α=1 on k distinct columns or α=τ on one column involves the L2 masks only through r^[α∑(Vⱼ−Oⱼ)] and L2 passage. With earlier history fixed, replace its masked integral by the minimum over q in {5,9,14} of

    r^[α g_{αq}(A)]
       ( E_ξ [1_{L2 pass} r^[αq/(q−1) ∑_{j∈A} (Vⱼ−Oⱼ−Hⱼ)]] )^((q−1)/q).

For no columns use one. This is Hölder with the Gram estimate of [highcharge](highcharge.md). The upper bound uses the two remaining response digits with their original shared masks. It makes no low or image comparison. A bound on this earlier integral remains necessary.

## From prices to distinct draws and a singleton

Let Pⱼ be the rotation price at Vⱼ. At the least energy in every rounded bin, including saturation, [fourendpoint.py](fourendpoint.py) checks

    (Pⱼ/uₙ)²⁷ ≤ max(fᵐ r^(−14336), Cₙ′ r^(Vⱼ−Nⱼ−3400σⱼ)).

This includes the structural discount. Every center is in [0,14336]. Put

    H = ∑ⱼ (uₙ/499.2) r^((Oⱼ−bⱼ)/s),        L = H^(−s/m).

Outside the rotation exception, bad admission on S forces ∑Pⱼ>499.2. Since m+s=27, Hölder gives ∑ⱼ (uₙ/499.2) xⱼ>L. The weight of column j is evaluated at its own type in these expressions.

For one class put M=∑qⱼxⱼ and zⱼ=xⱼ/M. If any zⱼ≥T(qⱼ), then xⱼ>f and B_g≥M^(τm). Otherwise we prove

    E_g ≥ F_g min(M,M⁴)^m.                                              (4)

Here are formulas for F_g using only the set U of distinct normalized weights in this class. Set δ=max U, d=1.11 and

    D(n,δ)=∏_{i=1}^{n−1} (1−iδ) ((1−iδ d)/(1−iδ))^m.

If all ratios are at most d use D(4,δ) as a candidate for F_g. Indeed after i deletions the surviving weight is at least 1−iδ and the normalized mean is at least M(1−iδ d)/(1−iδ). The latter follows by bounding each deleted value by dM. Apply Jensen to each successive draw. This gives that factor times M^(4m).

Otherwise take a largest ratio x≥d of weight u and write ν=(1−ux)/(1−u). If all other ratios are at most dν, retain all four placements of that largest member and apply the same argument on the rest. Use candidates for each u∈U and x=d,T(u),

    4u(1−u)³ D(3,δ/(1−u)) (x ν³)^m.

Log concavity gives the minimum at an endpoint.

For the remaining case take a second largest ratio y≥dν of weight v. Write w=1−u−v, μ=(1−ux−vy)/w. Here 0≤μ≤1, since the first two values are the largest. Use all twelve placements of the selected pair. For the other two draws, with normalized weights in U/w and mean N=Mμ, a factor F₂ times min(N,N²)^m is available. Put D₂=1.2, δ₂=δ/w. Use

    F₂ = (1−δ₂) min( ((1−δ₂D₂)/(1−δ₂))^m,
            min_{a∈U/w, t=D₂ or 1+(1−f)(1−a)/a}
                2a (t(1−at)/(1−a))^m ).

Indeed if all remaining ratios to N are at most D₂ use Jensen after one deletion. Otherwise keep both placements of one exceptional ratio t and weight a. Its deletion leaves mean at least max(f,N(1−at)/(1−a)). The product of the two means relative to min(N,N²) is at least t max(f,(1−at)/(1−a)). The minimum occurs at one of the two displayed endpoints by log concavity up to the switch and monotonicity thereafter.

Since Mμ≥f and μ≤1,

    M² min(Mμ,(Mμ)²) ≥ min(M,M⁴) max(f,μ)².

For M≤1 use μ≥f. For M≥1 use Mμ≥max(f,μ). Thus take further candidates

    12uv w² F₂ (xy max(f,μ)²)^m

for u,v∈U over the polygon d≤x≤T(u), dν≤y≤min(x,T(v)), ux+vy≤1. Split it along μ=f. The positive expression is log concave on either piece, so all minima occur at vertices or tie at a vertex. The checker intersects every pair of boundary lines and filters by the original inequalities. It verifies μ≤1 at all retained vertices. Take F_g as the minimum of all candidates rounded down to a multiple of 10⁻⁸. These numbers are strictly positive and prove (4).

The powers a=m,4m,τm all satisfy

    tᵃ ≥ .78 (1+36.55(t−1))        for t≥0.

For positive right side minimize the ratio at t=a(36.55−1)/(36.55(a−1)). Use t=M/L. Multiplying (4) by max(H^s,H^(4s)) permits division by min(L,L⁴)^m. On the other branch H^(τs) B_g≥(M/L)^(τm). Adding the two positive tests, multiplying by w_g and summing yields

    .78 ≤ max(1,H⁴⁰) J + H²² J★.                                      (5)

Only the two powers of H need integration over the L2 point. A single dominant column can be handled without inserting a realized energy into D.

## Centers and the shared endpoint

Take bⱼ=0 for j≥240. For j=8z+d, z<30, opening plane d is in X₂ row z. Use the bank convention of [threeendpoint](threeendpoint.md). Bank t has two logical K outputs and eight physical prime words of weight wₜ=1 for 4 dividing t, two otherwise. Here q=2³²−99, Q=q⁴ is the order of K, and ρ=2³²/q. By Stock.conditional_endpoint the ten fresh K arguments are independent uniforms at the prepoint stop. This law is needed before imposing any point-dependent restrictions.

For groups T of l banks let E_{T,d} be 28/l times the sum of their 8l digit squares on plane d. Choose weights λ_T≥0 giving ∑_{T containing t} λ_T/|T|=wₜ/28. They sum to one and recover O_{8z+d} as the weighted mean of E_{T,d}. Single banks at weights wₜ/28 always suffice. An alternative for a whole row, as in [open8](open8.md), is to group consecutive blocks of four banks, weight each group 1/4 and let E_{T,d} use four times the actual packing weights. Use any applicable centers from this table. A minor means a Jacobian minor on the indicated logical outputs, with all choices made before drawing the point.

| Condition | Schedule A | Schedule B |
|---|---:|---:|
| Raw row 16 through 28 by [rawsix](rawsix.md), whole row | 6000 | 5800 |
| Three banks, two coprime six-axis minors | 6065 | 5860 |
| Consecutive blocks of four, two coprime eight-axis minors per block | 6300 | 6060 |
| Two banks, two coprime four-axis minors | 6710 | 6560 |
| Three or two banks, one nonzero maximal minor polynomial | 8060 | 7930 |
| One bank, one nonzero two-axis minor polynomial | 8090 | 7940 |
| One bank with no rank hypothesis | 9820 | 9650 |
| Pointwise bound on E_{T,d}, including zero for a zero group | That bound | That bound |

Use bounds in [0,14336]. Set b_{8z+d} to the ceiling of the weighted mean of the selected centers. For the raw-row option use the indicated number directly. Arbitrary nonraw rows are allowed, including rows supported on few slots.

Put θ=(80·1.8336+160·.816)/499.2 and a_z=8u_{n_{8z}}/(499.2θ). Thus ∑ a_z=1 over opening rows. Write

    h_z = 1−θ + (θ/8) ∑_d r^((O_{8z+d}−b_{8z+d})/s).

Define h_T on a group by using E_{T,d} and its chosen center instead. We have H=∑ a_z h_z. By convexity h_z⁴⁰≤∑ λ_T h_T⁴⁰. A deterministic bound gives h_T≤1. This proves the reduction to single groups for the ordinary rows.

For the raw option let U be the event of the setup and rank requirements and simultaneous bounds of rawsix. Its complement costs less than 2⁻¹⁴⁶ in fresh prior mass, using the combined charge there. When a nonzero raw row uses this option, use the same eight triples as rawsix. For the four triples omitting one weight-one bank give each triple weight 1/28, and give each triple (4i+1,4i+2,4i+3) weight 6/28. The eight six-axis determinants are nonzero polynomials on the required prefixes. A zero row has h_z≤1. If not using this option take U to be the whole space.

Here is the moment computation at a fixed stop. A minor in a axes has total degree at most 1+8a, because the degree-nine parts of the derivative columns are all multiples of the same leading vector. With one or two nonzero minors use a regular comparison when at least one is nonzero at the point. For a given minor, fix the other arguments. The multiaffine map on a K inputs has at most a! nonsingular preimages for each target. The dimension argument of [star](star.md) proves this by multiplying interpolants for the roots by all monomials of degree at most t in the output differences. Lowest nonvanishing order at each root gives linear independence. Comparing the resulting count to the dimension (t+O(1))ᵃ and dividing by binom(t+a,a) gives a! in the limit.

At uniform outputs there are 4a uniform prime words by invertibility of the physical expansion. Extend each once to the full 32-bit grid at density ρ. Only on this grid do the eight planes use independent digits. Write W_d for the indicated sum of independent uniform balanced digit squares plus the stated fixed allowance. With j minors the regular contribution is at most

    j · a! · ρ^(4a) E_grid [(1−θ+(θ/8)∑_d r^((W_d−center)/s))⁴⁰].

| Axes | Digit weights | Fixed allowance |
|---:|---|---:|
| 6 | 24 copies of 28/3 | 0 |
| 8 | 8 copies of 4 and 24 copies of 8 | 0 |
| 4 | 16 copies of 14 | 0 |
| 2 | 8 copies of 28 | 0 |
| 1 | 4 copies of 56 | 0 |
| 1 | 28, 56, 56, 56 | 28·64 |

For the rank-free option a constant bank has physical coordinates in [−16,16] by evaluation at a Boolean vertex. Its eight E values are at most 14336,224,0,0,0,0,0,0 and both centers give h_T≤1. Otherwise choose an axis with a nonzero derivative polynomial in a logical output and use j=a=1. Fix the other nine variables. On the regular set this gives a uniform affine K line since the derivative omits that axis. Apply the line split of [critical](critical.md) as in threeendpoint. Two complementary bases of four prime coordinates give the first one-axis row. For a special line there are three pairs of varying words, one varying singleton and one fixed word. Use the singleton in both bases and one member of each pair in each basis, allowing 64 per plane for the fixed word. This gives the last row. In either case use the same split on all planes. Jensen bounds the increasing convex test by its average on the two bases, regardless of dependence of the bases.

For all options with j=1 or 2 except the whole raw row, add

    ((1+8a)/Q)^j (1−θ+θ r^((14336−center)/s))⁴⁰.

For j=1 use the polynomial zero count. For j=2 use the [coprime count](divisor.md). For the whole raw row use j=1 in the regular grid expression and Jensen over the triples on the event all eight determinants are nonzero at the point. On any singularity use the whole row with U still imposed. Its sorted opening energies are weakly majorized by the successive increments cᵢ of

    0, 14336, 28672, 40500, 50350, 59220, 67160, 74120, 80250.

For instance the sum of positive parts above any threshold is the maximum of the partial sums minus the corresponding multiples of that threshold. This and the full sum inequality imply the comparison for every increasing convex function by piecewise linear interpolation. Apply it to the exponential in h_z. Thus add only

    (8·49/Q) (1−θ+(θ/8)∑ᵢ r^((cᵢ−center)/s))⁴⁰.

This uses a whole-row cap on the singular set. Applying that cap to an individual triple would be unjustified.

The checker gives E_point[1_U H⁴⁰]≤16 under schedule A and ≤144 under B. For example the raw regular and singular contributions under A are below 15.215 and .085. No simultaneous independence across rows is needed. At a failed prepoint requirement of U its indicator is zero. Jensen or Hölder gives E_point[1_U H²²] at most 16^(11/20)<5 or 144^(11/20)<16. Conditional integration of (5) now gives (3), retaining any earlier nonnegative factors and charging the two exceptions on the original prior.

## Low, image and high charges for 4+4

Use the common weighted submeasure of [coupled](coupled.md), [prefixweighted](prefixweighted.md) and [highcharge](highcharge.md) with the paired low caps and the simultaneous singleton high caps. Image caps are unnecessary in this proof. Write

    Y_A = ∑_{j∈A} (Lⱼ−9632),           β_A = r^[∑_{j∈A}(Iⱼ−(dⱼ−tⱼ)5170)].

Each additional structurally zero occurrence counted in tⱼ has factor one. The estimates of the cited notes are unchanged because their grid prices are at least one, including at infinite order. Count all positions in the profile regardless of structural zeros.

For each subset compute the profile (k,o,x,p) as follows. Count occurrences with multiplicities across selected columns. Decide collisions using **distinct products** in a band. Opening products from rows 12 and 13 in bands 0 through 3 give p. Include exterior opening products in o. Raw products use the following rules.

* Without a late product, count in o the early products whose band has just one distinct early product. Count the other early occurrences in x. Two [heldbands](heldbands.md) lists suffice, sharing the products counted in o and splitting a double band between the lists.
* With late products, if p=0 and all early products use exterior bands disjoint from the late bands, count all raw occurrences in o. One [mixedsix](mixedsix.md) list then suffices, retaining the required exterior openings and earlier readings.
* In the other cases with late products include in o each early occurrence in an exterior band unused by late products. Count all other raw occurrences in x. The first list uses heldbands with all early products. The second uses mixedsix with all late products and the shared exterior early products. The exterior openings are on both lists. The prefix openings, if any, enter only through the first list.

The class geometry in bandclasses and prefixweighted ensures at most one late row across the bands and at most one early product per band if a late row is present. With no late row the early multiplicity is at most two. When prefix openings occur the calculation uses the original prefixweighted rules. The refinements for p=0 retain additional products on both lists whenever possible. Cauchy charges M(q) per shared plane and M(2q) per single-list plane, with M of coupled. This gives exactly the profile input to prefixweighted.estimate and prefixweighted.moments. It does not assert independence between the two lists.

For α=1 use the ordinary moment and Taylor calculations with this profile. For α=τ use only k=1 and replace the function M at every occurrence by

    M_τ(q) = M(τ q)^τ,                M_τ(∞) = M(∞)^τ.

Indeed the image weight is now β_A^τ. Every grid or prefix estimate for a power of an image factor uses the original comparison at τ times that power. The late mask and earlier mask factors are unchanged. This includes the prefix term γ in the earlier Fourier estimate of prefixweighted. Thus the same signed-moment calculation bounds ∫₁ β_A^α Y_A^i through order 192 on the submeasure before the extra caps. In particular M₀ bounds ∫₁ β_A^α. The comparison is separate for each A.

Let Z_α(A) bound the integral of β_A^α r^(αY_A) with passage and caps. Let Z′_{α,q} use αq/(q−1) in the low exponent and keep the image exponent α. For α=1 use the numerical rules of [highcharge](highcharge.md). For α=τ use transition 9040 below the singleton cap 9101 and degree 94 with a prefix opening or 132 otherwise, for both Z and Z′. Use the even Taylor bound and the positive upper layers of [coupled](coupled.md). Explicitly, for power l put t=l log r, and P the Taylor polynomial of the displayed degree for exp. Then

    1_{Y≤9101} r^(lY) ≤ r^(9040l) P(tY)/P(9040t) + (r^(l min(Y,9101))−r^(9040l))₊.

P is positive on the whole real line and the ratio exp/P increases for nonnegative arguments. The upper layers use blocks [a,b] of length at most 16 above 9040 with weight r^(lb)−r^(l(a−1)), times an even moment divided by a to that order. Drop only additional restrictions on the nonnegative tests before using signed moments. No signed moment is asserted on the further truncated law.

For q=5,9,14 take a nonnegative integer ℓ_{α,q} such that

    (Z′_{α,q})^(q−1) M₀ ≤ r^(qℓ_{α,q}) Z_α^q.

Use highcharge.offsets for α=1. For α=τ the following integers in q order are obtained by the checker.

| (o,x,p) | 5 | 9 | 14 |
|---|---:|---:|---:|
| (0,2,0) | 1576 | 644 | 376 |
| (1,0,0) | 1167 | 573 | 350 |
| (1,0,1) | 1561 | 709 | 419 |
| (1,1,1) | 2693 | 1395 | 849 |
| (1,2,0) | 2304 | 1179 | 721 |
| (2,0,0) | 1105 | 542 | 331 |

Take ℓ_{α,∞}=0. Use the Gram formula g_z(A) of highcharge at z=αq. Its proof there works for these positive real orders by the same chord and Gaussian integral with z in place of q. For infinity take the sum of simultaneous high caps. Put

    G_α(A) = min_{q=5,9,14,∞} (α g_{αq}(A)+ℓ_{α,q}),
    G(A) = G₁(A),            G★(j)=G_τ({j}).

On the good measure including S,

    ∫ β_A^α r^[αY_A+α∑_{j∈A}Hⱼ−G_α(A)] ≤ 4 Z_α(A).                    (6)

For each finite q use Hölder with measure weighted by β_A^α. The first factor costs (Z′_{α,q})^((q−1)/q). For the other factor drop the extra restrictions before averaging the fresh L2 masks, keeping L2 passage. The image weight, X₂ and g_{αq} are known before those masks. The Gram bound gives at most M₀^(1/q) after subtracting α g_{αq}. The shift pays the remaining ratio. For q=∞ the caps suffice directly. Sum the four bounds to allow the minimizing order to depend on X₂. There is no separation of the low and high digit laws.

## Integration by subset size

In (3) restrict first to the common good submeasure. Use W=r^(−D). The exact identity

    ∏_{j∈A} (aⱼ/Cₙⱼ′)^α
       = β_A^α r^[αY_A+α∑_{j∈A}(Hⱼ+Rⱼ−1024)]

uses the discounts in R. Thus the weighted cost of the left side is at most 4 Z_α(A) times r^[k(hₖ−1024)] in the base case, or r^[τ(h★−1024)] for the singleton. This is (6) after cancellation by the corresponding entry of D. It is immaterial how the remaining energy depends on the charged terms.

Expand the ordered test by xⱼ^m≤fᵐ+aⱼ. For a k-subset A use

    C(A) = (w_g/F_g) binom(4,k) k! f^[m(4−k)] ∏_{j∈A} qⱼ Cₙⱼ′,
    C★(j) = w_g (Cₙⱼ′ / T(qⱼ)^m)^τ.

There are binom(4,k) choices of the k positions and k! orders. Summing the remaining weights after dropping distinctness for those positions costs at most one per position. For k=0 include one empty term per class. In the stated units,

    T₀ = 2¹³⁶ (K/.78) ∑g C(∅),
    Tₖ = 2¹³⁶ (4K/.78) ∑_{|A|=k} C(A) Z₁(A),
    T★ = 2¹³⁶ (4K★/.78) ∑ⱼ C★(j) Z_τ({j}).

The checker expands the finite product over the members of each class and keeps the occurrence data for the profile. Include once the common mass

    c.caps() + 2⁻¹⁶⁸ + 2⁻¹⁴⁹⁰ + 2·2⁻¹⁴⁷ + .00049·2⁻¹³⁶ + 2⁻¹⁴⁶.

Here c.caps() is the sum of the simultaneous paired low exceptions in coupled.py, followed by the threeanchors, heldbands, mixedsix and high-cap costs, rotation and rawsix. The image caps used for a repeated large factor in earlier tests are absent because (5) has its own singleton integral. Multiplication by 2¹³⁶ gives .013344309 as an upper bound. This proves (1).

One can instead leave each k integrated. For example use W=1, and for each k bound

    ∑_{|A|=k} C(A) ∫ ∏_{j∈A} (aⱼ/Cₙⱼ′)
        ≤ λₖ ∑_{|A|=k} C(A) 4 Z₁(A),

and similarly use C★(j), (aⱼ/Cₙⱼ′)^τ and 4 Z_τ({j}) on the singleton sum. The integrals are on the prepoint good submeasure including S. These unpaid comparisons give the ordinary bad-admission bound loss+T₀+∑ λₖTₖ+λ★T★. For instance λₖ,λ★≤23 in A or ≤2.9 in B suffice. They need only hold after summation, without any pointwise restrictions on the residual. The quantities on the left contain the realized low and high energies, whereas the D test has already eliminated them.

## Replay

Run python3 -B fourendpoint.py after the prerequisites of highcharge, rawsix and threeendpoint. The checker recomputes the numerical comparisons with rational inequalities, integer upper roots and upward rounding. For the endpoint grid it encloses r^(±1/30) from above at scale 2⁷⁶⁸. One plane with weights in thirds is evaluated by repeated squaring, then binomial convolution gives the moment through all eight planes. Floating estimates only choose candidate even moment orders and shifts or print diagnostics. The costs and inequalities are checked in integer or rational arithmetic. These are arithmetic checks of a written probability argument.
