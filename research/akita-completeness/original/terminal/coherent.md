# Coherent high digits and an exterior moment for L4

Use the original uniform fp32 experiment and fixed inputs and ordinary query of [allseed.md](../universal/allseed.md), with its weak root lift, earlier restrictions, external exclusions and p₃≥1/40. Replace the two matrix tests by the exterior moment below. With this **additional hypothesis** the following upper bounds hold on the indicated submeasure.

| Event | Upper bound |
|---|---|
| p₄<1/200 | exp(−91.18)<2⁻¹³⁰ |
| 1/200≤p₄<1/40 | exp(−76.97)<2⁻¹⁰⁸ |

The moment remains unpaid. These are joint masses. The actual prover, first passing selection and proposal counts stay unchanged. There is no rank or pattern requirement on F beyond the standing hypotheses. [coherent.py](coherent.py) checks scalar assembly after the referenced checks. All logs are natural.

## Coherent energy on the original path

Let E be the physical energy of X₄ and Z the physical energy of its first four rows. Write z for the raw L3 response, with low residues r and high digits h=(z−r)/32 on passage. Use 512 logical cells of length 128 with weighted scalar product of weights wᵢ=1 at multiples of four and 2 elsewhere. Write P for Stock.pack over the reals, an isometry from this metric to the usual Euclidean metric. In particular Z=‖r‖²+‖h‖². At ξ=exp(πi/128) put

    T y = Σⱼ (P yⱼ)(ξ) / √512,     Π = T* T / 64,

where the complex target has the real Euclidean inner product. The two evaluation vectors at ξ are orthogonal of squared norm 64. Thus Π is an orthogonal projection. Write e=25,033,103.

On the rarer tier with E≤28,000,000, use μ=.1755 and d=μ/64. Then

    Z − d |Th|² + (1−d/4)(E−Z) > (1−d/4)e.

Indeed [tierprice.md](tierprice.md#a-pointwise-test-on-x₄) gives E>e+(.19/31)√V_low without any further conditions on F₃. Use its four-by-four centered Gram H, diagonal weight v=.628·2p·30/127 and off-diagonal weight w=2p² at p=31/128. Unitary Fourier transformation gives separate blocks at ξ and its conjugate. With a=(1,1,1,1)/2, the quantity a*H(ξ)a is the sum over 256 columns of the squared absolute values of half the sum across the four rows, minus Z/4. Keep only odd columns, which contain the 512 high digits, and apply Cauchy across those 128 columns. This gives a*H(ξ)a ≥ |Th|²−Z/4. Weighted Cauchy on the matrix entries and conjugate pairing now give

    √V_low ≥ √(2/(1/(4v)+3/(4w))) (|Th|²−Z/4).

When the last parenthesis is negative use √V_low≥0. The product of the prefactor and .19/31 exceeds d/(1−d/4), proving the claim. For the other tier use μ=d=0 and E>e. For E>28,000,000 on the rarer tier use the same unshifted estimate at that larger threshold.

## Tangent before integrating the donors

Use the five primary rows and 496 donor columns of [imagehash.md](../universal/imagehash.md). At the specified B₂ readings and prospective L3 masks c, let z°=A c use the logical means in just those donor cells, leaving M=[208,224) unchanged. Here A maps to the weighted space above. Set z'=z−μΠ z°. Then

    1024 (Z−d |Th|²)
      = ‖z‖²−2⟨z,r⟩+1025‖r‖²−μ‖Π(z−r)‖²
      ≤ ‖z'‖²−2⟨z',r⟩+1025‖r‖² + (μ−μ²)‖Π z°‖².

The difference is μ‖Π(z−r−z°)‖². The shift is fixed in the donor integration at the specified readings. Use the original integer r throughout, including in every characteristic. In particular the comparison on M still integrates the same low residues.

On passage |zᵢ|≤528 and |z°ᵢ|≤528+17·31=1055 since replacing one packed digit by its mean changes each position by at most 17. Put g=Pᵀ(1,ξ,…,ξ¹²⁷). The coefficient of yₖₐ in (Πy)ⱼᵢ is Re(conj(gᵢ)gₐ)/(512·64 wᵢ). Summing absolute values gives at most 1.48 by the cosine intervals in proof(). Each output cell is also a contractive projection of the mean cell in the weighted metric. Thus the shift has absolute entries ≤277 and weighted norm per cell ≤μ·1055√224. Keep these two necessary restrictions on the shift until their use, since they are fixed at the specified readings and masks. In particular |z'ᵢ|≤805 on passage and Σᵢ wᵢ|z'ⱼᵢ|≤224·714 by Cauchy.

Use step u as in [pairedshape.py](pairedshape.py), in units of 10⁻⁶, with s=.9u and φ=s/1024. Off M use the raw and low split of [tworow.md](tworow.md). In −2⟨z',r⟩ write J=−Σ wᵢ z'ᵢ(rᵢ+1/2) per column and use z'ᵢ≤(z'ᵢ)²/270+135/2. The following changes suffice.

* In [tilted4.md](tilted4.md) the Gaussian clip .065 still costs at most 1000/999, using 496·128 variables and 805 in the translated mean. The donor linear part is unchanged.
* In [signedlag.md](signedlag.md) the first absolute moment sum uses 6229 in place of 5952 and remains ≤400000. At frequency 16 the added constant multiplies a vanishing parity average. The second moment comparison with Vᵢ=E(z'ᵢ)² is unchanged because the sign-polynomial estimate allows any constant term. In the positive Taylor bound use B=224·714·31/2 for the passage cap on |J|.
* In [hashlaw.md](../universal/hashlaw.md) the absolute expansion of J costs at most J₀=224·6229·96. With y=20φ the polynomial absolute expansion costs at most 1+yJ₀+exp(yB)(J₀/B)²<2²⁰, and its positive lower bound 1/2 remains. Changes of translation affect only phases and bounded coefficients. The shifts of the donor characters are the original ones, so the fixed-shift averaging and the 2²¹·.28⁶² bound of imagehash.md remain valid. The ordinary and shifted steps together fit its 256-case allowance.

Thus raw() gives the two coefficients for the donor determinant and the raw square exactly as before with this B. On M bound the cross term directly as in [reflected.md](reflected.md), using the same raw coefficient t₀>φ and its corresponding low coefficient. After integrating donors the shifted raw term satisfies

    t₀ ‖z°−μΠ z°‖² + φ(μ−μ²)‖Π z°‖² ≤ t₀(‖z°‖²−d|T z°|²).

Round t₀ up to t in millions as in pairedshape.py. This is valid by nonnegativity of the entire last quadratic. Make the same row subtractions as in reflected.md to define

    C† = C − d (T A)* (T A)/10⁶.

Take C₀† by this formula with the additional substitution of all 2400 T₂ image cells by their means, including in the row subtraction. Put C₁†=2C†−C₀†. Keep the original paired trace variables a₀,a₁. The identity of reflected.md with the new quadratic is exact. C₀† is measurable in the M marginal. The new matrices need no simultaneous shift-by-four symmetry.

## Trace and other energies

For the opening and binary terms in E−Z increase their coefficient back to s. Use [open12.md](open12.md) and the original binary cap. On all 96 T₃ products retain s'=(1−d/4)s, including on the 40 donor outputs. Multiply the Z,V rates of [noM.md](noM.md) by 1−d/4, where Z there denotes a T₃ energy. All rate upper bounds remain valid. The signed comparison of allseed.md is used only on the trace and these T₃ factors. Use L=7.03 from [renyiphase.md](../universal/renyiphase.md) at λ=0, m=1. Its response weights are 1 and .88 as required. The additional comparison of [prioropen.md](../universal/prioropen.md) retains the prefix for the V tilt. As in [tilt9.md](../universal/tilt9.md), integrate that tilt on the prior prefix. The five-mask restrictions precede the 43 interior readings, and the phase price after normalization of the covariance bound is uniform in those five masks. Charge the two additional exclusions 2⁻¹⁴⁵ and 2⁻²⁰⁰ once.

For any independent digit-grid log moment log M₃(x), the slope is at least 115248 by convexity at zero. Since all powers restore s, the reduction of the total price is at least 96·115248·(s−s'). Thus relative to the old scalar price the net addition including the threshold is s d(e−96·115248)/4. For E>28,000,000 use instead the unshifted price with the additional factor exp(−54·10⁻⁶(28,000,000−e)).

## A sufficient detached moment

At each opening region, grade i and choice of marked rows use the step and mark rates of pairedshape.py. Use γ=0 for grade 8. For each mark let rⱼ denote its log probability saving before multiplication by γ, as in bill(). Let U be the real rank-two orthoprojector of the fixed vector u in [quartic.md](quartic.md), with no adaptive change of plane. Keep ‖Uc‖²≤51 at cost 40 exp(−108) once by [fewangle.md](fewangle.md), verify() of pairedshape.py and fallback() of quartic.py. For k=0,1 use any finite upper bound Bₖ on

    γ Σⱼ rⱼ + log E_c 1_clip 1_marks exp(t cᵀ Cₖ† c).

Each must be measurable on its own exterior before c, with B₀ measurable before the M products in their marginal. The marks here are the charged individual row events only. Put B=(B₀+B₁)/2. The following budgets bᵢ are for the shifted estimate. Add 15 to every entry for the unshifted estimate.

| Region | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Ordinary | 21 | 18 | 16 | 13 | 11 | 13 | 10 | 11 | 13 | 11 |
| Higher | 32 | 29 | 26 | 23 | 20 | 18 | 15 | 3.5 | | |

Take ω=1/2 on the active F branch and otherwise the exterior weight of noM.md. Put ε=1−t/.096>0. Require, separately for each of the above choices,

    ∫ exp((B−bᵢ)/(ω ε)) dν ≤ 1.

Here ν is the unnormalized ordinary exterior marginal after the 62 high products and the B₂ replacements, before applying any trace, point, T₃ or signed response weight. Keep only the earlier allowed exterior restrictions. Explicit density and proposal constants in the scalar bound lie outside ν. The ordinary factors can use the same full exterior before dropping observations. A pointwise bound B≤bᵢ suffices on any retained exterior event, but the integral also permits excesses.

To verify the transfer, insert the additive shift −B₀ in the M exponent and B/ω−Bₖ in each ordinary exterior exponent of type k **before** the Hölder split of noM.md. The weighted sum is zero since the two types each have total weight 1/2. The M shift is measurable in the M marginal. Integrate its low factor first and apply the mask prices. Beyond the mark savings this leaves zero in the M branch and B/ω in each ordinary branch. At interpolation of the trace from zero to .096 use Hölder with remaining weight ε for the displayed detached moment. This costs at most bᵢ/ω in each ordinary branch, hence bᵢ in total. All other factors receive exactly the original trace interpolation powers, with the reduced T₃ rates described above. In particular the detached exponential never appears inside a signed cancellation. In coherent.py the two old matrix prices are set to zero before adding bᵢ, preserving mark savings, counts, low prices, all other charges and the larger of the two F surcharges. Earlier external exclusions remain external.

## Computing a mask upper bound

One option uses q=20 for the shifted estimate and 23 otherwise. For each k take any real symmetric V≥Cₖ†−qU with positive semidefinite diagonal row blocks. Let D equal (1−γ)⁻¹ᐟ² on marked rows and one elsewhere, β=.2625. If F=I−2βt DVD is positive definite put

    H=−log det(F)/2,     b=max(‖DU‖², ‖U D F⁻¹ D U‖).

Here matrix norms are operator norms. For each (p,z) of [plainprice.md](plainprice.md) use the pair (pb,z(1−nγ/12)), where n is the number of marks. Then Bₖ can be H plus leading(t,q) at these modified rates and clip 51. Indeed linearize qU, use row Hölder on each marked row, then [rowschur.md](rowschur.md) on V with proxy pD². The envelope penalty z is additive over the twelve identical rows and the mark costs cancel the γ terms. The determinant cost is convex in p with nonnegative derivative at zero by the diagonal-block condition. The inverse compression is bounded by its endpoint maximum by convexity of 1/(1−2ptx) for each eigenvalue x of DVD. This gives the stated rate substitution, including for each shortened field before paying the rest at the clip. The same trapezoid quadrature applies. Even without positive definiteness one may always use 372t max(0,λ_max(Cₖ†)) by the fixed total weight and the mark probability.

[coherentstats.py](coherentstats.py) is a floating point diagnostic. It uses gᵢ₊₆₄=i gᵢ for i<64, so the projection preserves the signed shift by 64. It first subtracts qU and covers the negative parts of the diagonal blocks of the unshifted residual. For every negative rank correction it adds back that correction's opposite on each diagonal block. Positive corrections stay unchanged. The result satisfies the order and diagonal conditions. The determinant lemma and inverse update work on one complex sign of dimension 768, with the conjugate implicit. The script checks the quadratic and evaluation identities on a test vector. It takes a runs directory with 63 nonzero records. Pass one or more saved outputs to [coherentcheck.py](coherentcheck.py) to check rational prices from the componentwise maxima of the printed thousandths. These are diagnostics on actual record substitutions, without certified matrix rounding or a probability interpretation.
