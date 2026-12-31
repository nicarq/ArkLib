# A tail for the realized middle digit

For every fixed request, without any rank assumption, the reached mass where
all eight groups have middle mean at least 60 is **below 2⁻²¹**.
At one specified active group without a wrap the bound is **2⁻³¹**.
These estimates use the returned L2 word. They remove the joint
grid hypothesis for this tail in [the earlier comparison](../../universal/mask.md).

Take the [same eight groups](../routes/paired.md) of 128 raw cells.
At a cell use weights wᵢ/224 with wᵢ = 1 at multiples of four and
2 elsewhere. Average over cells. The price at raw value y is

    M(y) = (floor((y+136)/16) mod 16 − 8)².

This equals the middle square on passage by [digit](../../StockSource.lean).
The table bounds the mass of a mean at least s. Charge zero on stops.

| s | All eight groups, any request | Specified active group without wrap |
| ---: | ---: | ---: |
| 54 | 2⁻² | 2⁻⁵ |
| 56 | 2⁻⁶ | 2⁻¹¹ |
| 58 | 2⁻¹² | 2⁻¹⁹ |
| 60 | 2⁻²¹ | 2⁻³¹ |
| 62 | 2⁻³⁴ | 2⁻⁴⁴ |
| 64 | 2⁻⁵³ | 2⁻⁶⁶ |

After fixing the passing root mask choose any nonzero fixed X₁ row
t < 60 before observing the setup. Its T₁ product has the
[full marginal](../../universal/marginal.md). Its group starts at
(448+128t) mod 1024 by [foldParts](../../StockFold.lean).
Use m = 128 cells unless the group wraps, then use two segments of
m = 64. A large mean requires at least one large half. For the
all-groups bound choose the first such row. A nonzero request lacks
one with reached probability at most 2⁻¹²⁸/(1−.0032792826)
by [the root argument](../routes/paired.md#obtaining-one-active-group).
Zero input always yields zero.

## A kernel for mask pairs

Fix the earlier history through X₂ and every fresh L2 mask except
the row supplying this segment. Write Yₐ for the m by 128 raw values
at word a, including failed attempts. Let A be the words with
site mean of M(Yₐ) at least s, and α their fraction. Write Dₕ(z) =
cos(2πhz/256). For nonnegative coefficients aₕ, bₕ and slope u, put

    K(z) = Σₕ aₕ Dₕ(z),     T = K(0),
    L = min_z [2 Σₕ bₕ Dₕ(z+128) + u(s−M(z))] − Σₕ bₕ²/aₕ.

Take zero over zero as zero. Let C be the site mean of K(Yₐ−Yᵦ).
For two independent words from nonempty A, its expectation is at least L. At each site,
each expected cosine of the difference is the squared modulus of
the average character. This dominates the square of its real part
after translation by 128. Apply aₕ x² ≥ 2bₕ x − bₕ²/aₕ and average.
The square M itself needs no sign condition on its Fourier coefficients.

Let W be the sum of squared tap differences of two words. For each
first word the second has mass at W at most p(W), obtained by
summing the following contributions over overlaps j and opposite
sign counts k.

    W = 62−2j+4k
    p contribution = choose(31,j) choose(97,31−j) choose(j,k) 2^(31−j) / 2^129.

This extends second supports to the full shell while keeping the
[colex denominator](../../StockSampler.lean). Set ε = 1/4096,
p = Σ_{W<d} p(W) and β = L−εT > 0 for a chosen cutoff d.
If α > p/ε, pairs from A with W < d have conditional mass at most
ε. On the remaining pairs the conditional mean of C is at least
β since C ≤ T. Exponential Jensen then gives, in both cases,

    α² ≤ (p/ε)² + E_{fresh a,b} 1[W≥d] exp(2m(C−β))/(1−ε).

The right side depends on the selected T₁ product alone. All other
rows cancel before averaging over that product.

## The two-site exponential moment

On the full digit grid, each cell uses 128 independent uniform
digits in [−8,7]. The cells are independent because the grid gives
independent digits even in different planes of the same word.
For a fixed mask pair let Zᵢ denote its raw difference at site i of
one cell. The tap vectors acting on the packed cell
at i and i+64 are signed half-turns of each other. The index wraps
modulo 128. On each opposite pair the second vector is (v,−u)
up to sign when the first is (u,v).

The transpose of [pack](../../StockSource.lean) transforms a vector
with squared norm W to one with squared norm D. It weights squares
once in slots 0 through 15 and 64 through 79, twice elsewhere.
Indeed the other slots are disjoint sum and difference pairs.
These weights agree at opposite slots. Thus the two transformed
vectors stay orthogonal with equal squared norm D ∈ [W,2W].
Averaged over i with weights wᵢ/224, D equals 7W/4. Each tap visits
the singleton slots for one quarter of the weight, since both runs
of 16 contain each residue modulo four equally often.

Expand exp(K(z)) = Σ_{h=0}^{128} cₕ Dₕ(z). The coefficients are
nonnegative by the exponential series and cosine multiplication.
For h,k ≥ 0 the digit coefficients in hZᵢ ± kZᵢ₊₆₄ have absolute
values at most 4(h+k) and squared sum D(h²+k²). For n < 256 choose a common rate rₙ such that for 1 ≤ j ≤ n,

    |E exp(2πijU/256)| ≤ exp(−rₙ j²)

for one uniform digit U. Use zero for n ≥ 256 and n = 0.
Multiplying the digit bounds and expanding the cosine product gives

    E exp(K(Zᵢ)+K(Zᵢ₊₆₄)) ≤ B(D)
    B(D) = Σ_{h,k} cₕ cₖ exp(−r_{4(h+k)} D(h²+k²)).

Hölder across sites bounds the moment of the weighted geometric
mean by the weighted geometric mean of these bounds. The half-turn
preserves site weights, so this prices twice the cell mean of K.
The logarithm of B is convex by Hölder. Use its chord on [W,2W]
and the mean 7W/4. Multiplying over the independent cells gives

    E_grid exp(2m C) ≤ [B(W) B(2W)³]^(m/4).

This keeps the same two masks throughout. No site independence
or uniformity modulo 256 enters.

## Reproduction and limits

Run `python3 -I -B d.py`. The [checker](d.py) uses coefficients
in ten-thousandths and slopes in units of 1/200000. It checks L
over all residues, bounds the exponential spectrum by direct
inversion, and finds the digit rates by outward bounds from
[certificate.py](../../l3/certificate.py). The numerical search
for coefficients supplies no hypothesis. The argument is written
mathematics with rational checks.

Drop the earlier passage indicators on the nonnegative right side
of the α² bound. Restore density (2³²/4294967197)²⁰⁴⁸ on the grid
moment, average over W with p(W), and take the square root by
Cauchy. Divide by 1−.0047198061 for [first passing](../../OutputLaw.lean)
using [second_admission](../../EarlyAdmission.lean). The checker
includes the root exception in each segment bound. The all-groups
column allows two half-segment charges. The same costs bound the
[exhaustion](../../Challenge.lean) and [bill](../../RetainedBudget.lean)
restricted to the stated events. A small mean in one group still
leaves the other groups and the [two orientations](../routes/interface.md)
uncontrolled.

The local searches included [bounds for dependent sums](https://arxiv.org/abs/1811.01404).
The IACR results gave no applicable two-site estimate. No paper
bound enters the calculation.
