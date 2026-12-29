# A low response moment for the original L₂ masks

The target is [equation (18)](relations.md#what-still-has-to-be-proved),
using [the projected moment (27)](residual.md#a-smaller-sufficient-moment-on-the-actual-proposals).
Each pair in that test contains four low cells, four middle
cells and four high cells. This calculation bounds **one complete
low factor** under the original setup and fresh proposals without
assuming any joint rank of the contributing rows. It does not
multiply four marginal bounds.

## Which randomness can be used

Fix the request, root proposal and points before reading the tape.
At position t in the L₂ response, write xᵣ for the packed 128-entry
input in row r. The low vector on passage is the balanced residue of

    z = ∑ᵣ Mᵣ xᵣ  in R = (ℤ/16)[X]/(X¹²⁸+1).

This follows from [response and digit](../StockSource.lean),
[foldParts](../StockFold.lean) and [admits](../StockSampler.lean).
Use that residue also on failure. The Mᵣ are independent fresh masks
with 31 taps, sign symmetric, independent of every xᵣ. Earlier pass
and coverage flags can be retained when reducing a nonnegative
integral or dropped in upper bounds. They must not be used to
resample a uniform tape.

Take d = 1, 2 or 4 distinct rows fixed before the tape. For each
chosen row suppose that, on a common event G determined before the
L₂ proposal, its logical digits before packing have subprobability
mass at each vector at most Δ·16⁻¹²⁸. For a raw T₁ cell from an
eligible product among 0 through 108 take Δ = (2³²/q)¹²⁸,
q = 2³²−99. Use [the marginal estimate](../universal/marginal.md)
on the 128 words giving that plane. Take G to exclude its bad
leaves, over all the marginal comparisons at once, at prior cost
less than 2⁻³²⁰. A good-leaf inequality remains an upper bound
after further restriction to G. This uses no uniform law conditional
on the intersection. The source estimate determines which products
are eligible after fixing the root proposal. Structural zeros do
not qualify. No optimization over rows from the observed digits
is allowed in this step.

For a general affine marginal of scalar rank r, retain r independent
word coordinates. The same argument with Δ = 16^(128−r)(2³²/q)^r
works at every rank, including zero. One can always cap a bound
by the maximum possible charge. A zero rank or no available row
need not give a useful comparison.

Let J contain all 128 coordinates or omit one of the sixteen
successive groups of eight in (27). It has n single weights and
3n double weights. For β = 1+1/h put

    L(z) = ∑_{i∈J} wᵢ [zᵢ]²,      wᵢ = 1 if 4 divides i, else 2,
    Zₙ = (E β^(U²))ⁿ (E β^(2U²))^(3n)

for a uniform balanced digit U. [The integer checker](mask_moment.py)
gives the following upper bounds on E[1_G β^L]/Zₙ at the raw Δ.

| n | d | h | Upper bound |
|---:|---:|---:|---:|
| 32 | 4 | 76 | 1.919 |
| 32 | 4 | 80 | 1.574 |
| 30 | 4 | 80 | 1.543 |
| 30 | 2 | 80 | 8515.029 |
| 30 | 2 | 92 | 1.407 |
| 30 | 1 | 210 | 1.080 |

For example with four eligible rows the probability on G of
L = 14336 for one full cell is below 2⁻¹⁵⁷ at h = 76. Taking all
1024 positions **which have four eligible rows** costs at most
2⁻¹⁴⁷ in total, plus the common exception. More generally these
moments cover all energy levels at once.

## Why four dependent rows suffice for this factor

Translate the test β^L by the all-eight vector. Its Fourier
coefficients c(k), normalized using uniform measure on R, are
nonnegative. Indeed each included coordinate has the even cyclic
sequence β^(w(8−|j|)²) for −8 ≤ j ≤ 8. Its second difference is
nonnegative away from zero by convexity and symmetry at 8. The
second differences sum to zero. Their real Fourier transform is
nonpositive by subtracting the zero-frequency sum, since every
cosine is at most one. The second-difference multiplier is strictly
negative at every nonzero frequency. Excluded coordinates are
constant. Multiplication over coordinates proves the assertion,
and c(0) = Zₙ.

With χₖ the additive character at k, write φₖ(x) = E_M χₖ(Mx).
Conditional on all the input cells, take absolute values of the
Fourier summands. Independence of masks permits dropping unselected
rows, since their factors have modulus at most one. For d = 2 or 4,

    |E[1_G χₖ(z)]| ≤ E[1_G ∏ᵣ |φₖ(xᵣ)|]
                      ≤ (1/d) ∑ᵣ E[1_G |φₖ(xᵣ)|^d].             (28)

The right side uses one marginal at a time. At fixed x, the even
power is the characteristic function of Ax where A is the sum of d
independent masks. This follows by sign symmetry. The power is
nonnegative, so we can first enlarge that row to the logical grid
at cost Δ. On the grid its expectation equals the probability of

    Pᵀ Aᵀ k = 0 modulo 16,                                     (29)

by character orthogonality, with P the packing map. The transpose
of multiplication by A acts by X ↦ X⁻¹ on A, preserving its
valuation. Thus the bound is Δ times the probability of (29).
For d = 1 use Cauchy-Schwarz with two fresh copies of that row's
mask, obtaining the square root of this bound. These copies are
only a device for evaluating a moment.

The reduced check uses two sites modulo four, a shared packing
pair, one signed tap per row and all possible offsets. All 4096
input and offset tests satisfy the two-row comparison after summing
the shifted test over the masks. Taking the two raw vectors equal
gives numerator 8528896 against 2253312 for independent vectors
with the same marginals and denominator. Direct independent
replacement would underestimate this moment.

## Frequency bounds from the actual packing map

Use the [valuation v at π = X+1](relations.md#two-complementary-counts),
with v(0) = 512. The kernel of Pᵀ is generated by eᵢ·8 + eⱼ·8 for
the 48 paired positions. Each difference of indices is 32, 64
or 96. Over 𝔽₂ the pair polynomial is divisible by π³².
Since 8 has valuation 384, (29) requires

    v(A) + v(k) ≥ 416.                                         (30)

For v(A) ≤ 16 this forces k = 8b with b divisible by π¹⁶
over 𝔽₂. Thus b has even parity in each residue class modulo
16, by reducing its polynomial modulo X¹⁶+1. Define

    m(w,s) = mean of β^(w u²) for u = −8,−8+s,…,8−s,
    C(s) = (m(1,s) m(2,s)³)ⁿ / Zₙ,
    b₀ = max_{w=1,2} (m(w,2)/m(w,1) − 1).

The ratio of the one-letter Fourier coefficient at 8 to that at
zero is at most b₀. The normalized mass of the above parity
patterns is at most C₀ = (((1+b₀)⁸+(1−b₀)⁸)/2)¹⁶. Omitting
coordinates restricts to a subset of these patterns. For general
s dividing 16, summing c(k)/Zₙ over vectors with all entries
multiples of 16/s gives C(s) by orthogonality. Translation by
eight preserves the average of each such class containing zero
for s ≤ 8. For s = 16 it gives the peak value.

Partition the possible valuations of A as follows. In each row
we enlarge the possible frequencies using (30).

| v(A) | Bound on frequency mass | Bound on mask probability |
|---|---:|---:|
| 0 to 16 | C₀ | 1 |
| 17 to 32 | C(2) | p₁₆ |
| 33 to 127 | C(4) | p₃₂ |
| 128 to 255 | C(8) | 2⁻⁹⁸ |
| 256 to 512 | C(16) | p* |

To require v(A) ≥ j for j = 16 or 32, fix all but one mask.
The remaining support must hit a prescribed parity pattern modulo
j. With l = 128/j and 0 < x ≤ 1 the even polynomial
Eₗ(x) = ((1+x)ˡ+(1−x)ˡ)/2 dominates its odd counterpart. Include
every 31-subset in the count but divide by the true 2⁹⁸ possible
ranks. Thus pⱼ = Eₗ(x)^j / (2⁹⁸ x³¹) suffices. The checker uses
x = .325 and .382 respectively. At v(A) ≥ 128 the final support
is entirely determined, which costs at most 2⁻⁹⁸.

At v(A) ≥ 256 all sums are zero modulo four. For two masks this
requires exact opposites, so p* = 2⁻¹²⁹. For four masks at a
single site the signed configurations have generating function
1+12x²+8x⁴ by total number of taps. Forgetting the four separate
row counts but retaining 124 taps gives

    p* = (1+12x²+8x⁴)¹²⁸ / (2⁵¹⁶ x¹²⁴),   x = .262.

This is less than 2⁻¹⁶¹. Each estimate counts actual signed choices
against the original truncated colex denominator. The sets counted
need not themselves lie inside the prefix.

Sum the products of the middle column and Δ times the last column.
For one row take the square root of each probability bound times
Δ inside the root, using subadditivity of the square root before
summing frequencies. This proves the table. The two-row bound at
h = 80 is expensive because the opposite-mask term alone exceeds
8192 after multiplying by C(16). That is a cost of this upper
bound, not a lower bound on the true moment.

## Remaining dependence in (27)

At h = 80 and n = 30 the four-row estimate removes the need to
postulate a marginal tilt bound for an eligible low cell. The other
three low factors, four middle factors and all the high digits
are evaluated with the **same** masks and tape. No product bound
follows from (28) for them. The maximum-cost term at deficient
rank and the prior cost of histories outside (25) still matter.
The grid and Fourier deductions here are written proofs with
integer checks. They do not discharge an unrestricted retained
estimate.
