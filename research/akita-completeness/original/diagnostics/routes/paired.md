# A realized low-digit bound from comparing two L2 masks

For every fixed input and query the reached probability that **all
eight groups have mean low-digit square at least 38 is below 2⁻⁸⁸**.
The maximum square is 64. The probability that all have mean at
least 54 is below 2⁻¹²⁵. This uses the original earlier folds, any
setup rank, and the actual L2 nonce. These are written estimates.

Use the [eight cohorts](../../universal/mask.md) of 128 raw response
cells with indices (448+128a+j) mod 1024 for j < 128 and a = 0,…,7.
Their means use weights wᵢ/224 within each cell, where wᵢ is one on
multiples of four and two elsewhere. Thus 224 times a mean gives
the average energy of those packed low cells. [Scattering](../../columns.md)
does not preserve adjacency. No assumption on the other cells in
the same physical columns enters this argument.

| Threshold | All eight high, any request | One specified active group without wrap |
| ---: | ---: | ---: |
| 32 | 2⁻⁵ | 2⁻¹⁶ |
| 34 | 2⁻²¹ | 2⁻⁴⁹ |
| 36 | 2⁻⁵¹ | 2⁻⁸⁹ |
| 38 | 2⁻⁸⁸ | 2⁻⁸⁹ |
| 45 | 2⁻⁸⁸ | 2⁻¹²⁰ |
| 47 | 2⁻¹¹⁹ | 2⁻¹²⁰ |
| 54 | 2⁻¹²⁵ | 2⁻¹²⁶ |

The third column applies at each returned root mask with a nonzero
fixed X₁ row t < 60 in that group, a = t mod 8. The test includes
the earlier pass indicators. The second column also bounds the
event that the average over all 1024 cells is at least (7·64+s)/8
at row s. In particular the realized total at mean 60.75 or higher
has mass below 2⁻⁸⁸. The same costs bound the exhaustion and cap-40
bill **on these events only**, since each is bounded by one.
Failing the high-energy test does not imply acceptance. The other
seven groups could be large and both the other digits and the
suffix still contribute.

## Obtaining one active group

For f = 0 every fold has zero response and the event is empty.
For f ≠ 0 at least one [native](../../StockSource.lean) degree-2048
cell is nonzero by radix recomposition. It is a unit over the field
by the short-cell argument in [grouped](../../universal/grouped.md).
Hold the other root masks fixed. A zero root response in this
cell's column determines the one remaining expanded mask uniquely
by reduction modulo q. The [root sampler](../../StockSampler.lean)
is injective on its 128-bit words. The two disjoint support sets
and signs recover the word by colex ranking, since the support count
is at least 2⁸⁷. The resulting probability of reaching X₁ with zero
response is at most 2⁻¹²⁸/(1−.0032792826) by [root_admission](../../EarlyNative.lean).

Otherwise choose the first nonzero X₁ row among 0 through 59.
These 60 rows are exactly the 2560·6 response cells of degree 2048,
fixed before reading the setup. Passing is inside the six-digit
range. As in [marginal](../../universal/marginal.md), T₁[t] is
uniform in its 2048 words since the multiplier contains a unit.
Its 128 packed cells in X₂ start at 15808+128t. Use all m = 128
cells unless they cross an X₂ row boundary, in which case treat the
two m = 64 halves separately. A large full mean implies a large
mean in at least one half. Each segment uses a single L2 mask.
No conditioning on the other image readings is allowed when
using the uniform law.

## Eliminating the unknown simultaneous translations

Fix the earlier history through X₂ and every fresh L2 mask but
the chosen row. For this row's word a, let Yₐ be the raw response
on the m cells, modulo 16, extended even to failing proposals.
Write Eᵢ for the weighted site average, including the uniform
average over cells. Put K(z) = ((z mod 16)−8)². Then the low
square is K(Yₐ+8). For d = 4 or 8 put

    L(z) = average of K over z + dℤ modulo 16,
    H = K−L,   U = max L,   B = H(0).

The pairs (U,B) are (24,40) and (32,32) respectively. H is
positive definite. Indeed the cyclic second difference
2K(z)−K(z−1)−K(z+1) equals 32·1[z=0]−2. The nonconstant Fourier
coefficients are positive by division by the positive eigenvalues.
Subtracting the coset mean deletes a subset of coefficients
including the constant. Hence H(x−y) is an inner product of two
vectors of squared norm B, using the square roots of the remaining
Fourier coefficients. Use their weighted direct sum over sites.

Let A denote the words with Eᵢ K(Yₐ+8) ≥ s and α their fraction.
Taking the inner product of the unnormalized mean over A with the
vector at constant −8, Cauchy gives, for s > U,

    α² (s−U)²/B ≤ Eₐ,ᵦ 1[a,b ∈ A] Eᵢ H(Yₐ−Yᵦ).

The entire unknown shift cancels. The difference is the product
of the mask difference with each packed cell of T₁[t]. This is
why segments crossing a row boundary were split.

When d = 4 call pairs with identical support diagonal, of mass
p = 2⁻⁹⁸ at each a. When d = 8 take only identical words,
p = 2⁻¹²⁹. Bound the diagonal contribution by Bpα.
Let e be the fraction of all ordered pairs off the diagonal with
Eᵢ H(Yₐ−Yᵦ) > β. For β = (s−U)²/B−g > 0, the right side is at
most Bpα + βα² + Be. Solving the resulting quadratic yields

    α ≤ Bp/g + √(Be/g).

[Routes.paired_mass](Routes.lean) verifies the averaging implication
given gα² ≤ Bpα + Be and B E e ≤ g r², with d in the Lean lemma
equal to Bp/g. Its conclusion is E α ≤ Bp/g + r. The pair inequality,
its application to the stock mask law and the tail calculation below
are written arguments.

The pointwise bound holds for every value of all the other masks. The last term
depends only on T₁[t]. We may drop earlier L1 success restrictions
on the upper bound, take the true setup mean, and apply Jensen to
the square root. To bound the first passing L2 output multiply by
at most 1/(1−.0047198061) using [second_admission](../../EarlyAdmission.lean).
We took the high-mean test on fresh words before conditioning on
passage. No L2 independence after selection is used.

## Bounding the exceptional pairs

For a fixed off-diagonal pair work in R = (ℤ/16)[X]/(X¹²⁸+1).
Every polynomial c with nonzero reduction modulo 2 has cR ⊇ 2R.
Indeed put T = X−1. Modulo 2 the ring is the truncated polynomial
ring with T¹²⁸ = 0. If c mod 2 starts at degree k < 128, it has the
form Tᵏu + 2v in R with u a unit. Also T¹²⁸ = 2w for a unit w
by the binomial expansion, since the constant of w is −1. Then
T¹²⁸⁻ᵏ c = 2(wu + T¹²⁸⁻ᵏ v), twice a unit. A nonzero constant
modulo (2,T) suffices for invertibility by the finite geometric
series, since (2,T) is nilpotent.

On the full digit grid each cell before packing is uniform
modulo 16. Packing has image containing 2R by the determinant-two
pairs and singletons. For different supports the difference mask
has nonzero reduction modulo 2, so the product image contains 4R.
For distinct words on the same support the difference is twice
such a polynomial and the image contains 8R. Therefore conditional
on a coset of dR the output is independent uniform by coordinate
within that coset. The original grid costs a single density factor
(2³²/q)²⁰⁴⁸ by [representative](../../StockSource.lean). This
comparison only sees the one T₁ product after the cancellation.

At tilt t define M(w) as the largest average of exp(t w H(z))
over a residue class modulo d. Exponential Markov gives

    E e ≤ (2³²/q)²⁰⁴⁸ [exp(−224 t β) M(1)³² M(2)⁹⁶]ᵐ.

[paired.py](paired.py) evaluates this with outward integer rounding,
including the final square root. For the seven rows it uses d = 4
for the first four and 8 thereafter, t times 10000 equal to
14, 22, 31, 42, 28, 37 and 43, and g = .1 except g = 7 for
the final row. At 45 use also the bound at 38 by inclusion.
The all-groups column pays once for the root exception and uses
the worse of a full group and two halves. No union over choices
of the first active row is needed.

Run `python3 -I -B paired.py`. A separate degree-two enumeration
checks the coset invariance on all 72 pairs of distinct ternary
masks and all 256 inputs. It does not replace the degree-128 proof.
The estimates concern realized low cells. They do not supply the
joint admission bound with middle, high, and image cells.
