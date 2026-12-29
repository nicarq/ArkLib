# Bounding the contribution from the last six L3 rows

Fix any input and query. Use one shared tape, the original points and
one fresh proposal per stage through L2, with success indicator S for
all three. At the physical output x let Rᵢ(a) and Yᵢ(b) be the first
and last six rows' contributions to coordinate i. The vector x⁰ sets
the first six rows to zero for this calculation only. Put

    B₀(x) = Eᵦ N(x⁰,b) = ∑ᵢ Prᵦ[Yᵢ outside I],    I = [−528,495].

**Uniform estimate.** On each affine part of the earlier setup, compute
the ceiling C below before reading any new T₂ values. Then

    E[S 1{B₀ > C}] < 2⁻¹⁴⁰.

This is a written proof using [integer checks](image_budget.py) and the
[uncapped range estimates](../l3/rotation.md). It holds with arbitrary
rank loss. **C itself can be large.** For instance rank zero can make
the unrefined bound larger than one. The estimate removes a separate
tail hypothesis for the suffix with this particular ceiling. It does
not imply that the entire grouped price is small.

## How much of the grouped estimate remains

For any test A on a, chosen from the earlier history, let g be its
probability on a fresh proposal. The signed increase in its cost is

    Δ = ∑ᵢ Eₐ [1_A (Prᵦ[Yᵢ + Rᵢ(a) outside I] − Prᵦ[Yᵢ outside I])]
      = B − g B₀.

Keep the same test for all coordinates. With [the joint charge B](balance.md)
the grouped saving is at least g−B, hence at least g(1−C)−Δ whenever
B₀ ≤ C. When the ceiling fails, charge one. Consequently it suffices to
prove, for every request and some choice of test on each history,

    E[S max(0, 1 − 40 max(0, g(1−C) − Δ))] ≤ 2.5167 × 2⁻¹³⁶.        (1)

[Overflow.response_le_shift and response_of_shift](../OverflowLaw.lean)
prove the pointwise and integrated comparisons in Lean for arbitrary
ceilings and tests, conditional on both estimates. They use the same
setup in all three folds, including the opening point of L2, and charge
zero on a failed fresh draw. The two bounds add to 2.5792 × 2⁻¹³⁶.
[Overflow.challenge_of_response](../OverflowLaw.lean) then keeps the
original first-passing transition and its three later hypotheses. No
low-admission history is deleted. The proof uses no new nonce filter.

It is also valid to lower C on any histories to B₀ when B₀ is smaller.
This leaves the exceptional event unchanged and recovers the exact
test charge there. Thus a large ceiling on an affine part need not be
charged as certain failure. Equation (1) is a sufficient residual
estimate with a fixed reserve. The exact [optimal-test equivalence](forced.md)
remains available without the reserve.

## Uniform proof of the ceiling

### Conditional distribution

Fix the independent proposal words and points first. Follow the
[adaptive linear observation order](../images.md) through X₂. For
example, in [Stock.foldParts](../StockFold.lean) read images and the
formal products needed for the upper outputs modulo q. Read the
outer products after decomposition and the compression products after
their bit inputs are fixed. All new readings are affine on each part
of the preceding partition. All digit and bit operations factor through
the recorded residues. The pass decisions need no additional tape
values. Conditioning on a transcript therefore leaves a uniform affine
subspace of the original tape. This holds for any fixed request.

On S, X₂, the L2 response and opening are now fixed. The 128 field
words of any **one** of the 300 T₂ products are affine functions of the
remaining tape by [Stock.images](../StockSource.lean). Choose r independent
scalar coordinates of that product on the translation space, allowing
r = 0. The chosen values are uniform on the field grid by equality of
fiber sizes. No rank is required across different products. The
opening caps, ranks and pivot choices used below must be chosen on
this part before reading the new values.

### A simultaneous energy envelope

Write d = 128−r. A logical letter u contributes w u² to its packed
energy, with 32 weights one and 96 weights two. Each omitted scalar
contributes at most 64w on every plane, with no independence assumption.
Compare the r chosen words to the 32-bit grid at density cost at most
(2³²/q)ʳ. The legal representatives omit exactly 99 digit strings.
On the enlarged grid all eight planes of each word are independent,
with letters uniform in {−8,…,7}.

For a common upper distribution, omit the largest d weights. Indeed,
exchanging an omitted singleton with a retained double changes
64 + 2u² into 128 + u², a pointwise increase. Reassign the independent
letter together with its entire word. This is simultaneous over all
planes. A dominating one-plane energy E now consists of min(32,r)
uniform squares of weight one, max(0,r−32) of weight two and the
omitted weights at their caps. The eight such E are independent on
this one product's comparison grid.

Let h(e) = floor(−log₂ Pr[E ≥ e]) on the support. Then
Pr[h(E) ≥ k] ≤ 2⁻ᵏ by taking the least such energy. Set H(k) equal to
the largest energy with h(e) ≤ k. The checker computes the integer
counts by multiplying the one-letter polynomials and obtains H by
bit lengths and exact comparisons. Outside an event of grid mass

    8·2⁻¹⁵² + C(198,7)·2⁻¹⁹¹

all eight energies are bounded by H(kᵢ) for some 0 ≤ kᵢ ≤ 151 with
sum at most 190. In fact, if the sum of the h values reaches 191,
some eight nonnegative integers summing to 191 are coordinatewise
at most those values. Each fixed allocation has probability at most
2⁻¹⁹¹. There are C(198,7) allocations. The first term pays for the
single-plane cutoff. Apply the density bound to each product and
sum over 300 products. The total is below .054328 × 2⁻¹³⁶ < 2⁻¹⁴⁰.
This holds on every earlier part for its own ranks. Integrating over
the parts with their actual probabilities proves the same uniform
exception bound for the simultaneous energy envelopes used by the
integer allocation method below.

### Turning the envelopes into C

Use the twelve-row range calculation with the six response rows zero.
One zero row qualifies for the small-cell table. The sum of coordinate
tails in a column of energy v is bounded by the [direct11](../l3/direct11.txt)
price at ceil(v/50), divided by 512·10⁹. This uses the scalar estimate
*before* capping the rejection of a whole column. The code verifies
that the column cap is never reached through the needed 86,016
energy units. The elementary zero range also holds for the count.

Let P be the convex, nondecreasing majorant in table units produced by
`price_table`. At knot j it takes the maximum of affine lines including
one through table value j+1 at j. The script checks domination and
convexity before interpolation. At integer arguments it rounds the
interpolated values upward **after** the next inequality.

Split physical columns into 64 groups of eight. Each group uses the
same n image products on its eight planes. Let o bound the other
energy per column of this group, including bits, excluding responses.
For a column with image energies e₁,…,eₙ, Jensen's inequality gives

    P(o + ∑ eᵢ) ≤ (1/n) ∑ P(o + n eᵢ).

### Summing the eight plane costs

Let T(e) be the upward-rounded value P(o+n e). Truncate at e* = H(151).
The chance that any of the eight energies exceeds e* is at most
8·2⁻¹⁵². Compare three methods on the same one-plane distribution and
the same allowance of 2⁻¹⁴⁰ over all products.

* **Order statistics.** For the m-th largest energy with 2 ≤ m ≤ 8,
  take the least k with C(8,m) 2^(−m(k+1)) ≤ 2⁻¹⁵⁴. Exceeding H(k)
  requires m specified exceedances for one of C(8,m) choices. Sum the
  T bounds for these seven ranks and the largest at e*.
* **Integer allocation.** The dynamic program `pack` maximizes
  ∑ T(H(kᵢ)) under the eight-plane envelope proved above.
* **Discrete convolution.** Use 1,024 equal subdivisions of [0,T(e*)].
  For each e ≤ e* round T(e) up to a subdivision endpoint. Retain its
  original grid mass without renormalizing. Round the bin masses up
  to multiples of 2⁻¹⁸⁴. Square the polynomial three times, rounding
  every coefficient up in the same units after each square.
  Nonnegativity preserves domination throughout. At each multiplication
  the sum of the input integers is below 2¹⁸⁵, so every convolution
  coefficient fits the 384-bit radix. Sum the bins from the top down.
  At the first bin where the cumulative mass exceeds 2⁻¹⁵⁰, charge
  its index times T(e*)/1024, rounded up. The mass strictly above
  that bin is at most 2⁻¹⁵⁰. Repeat with 256 subdivisions as a control.

The last method has total exception at most

    300 (2³²/q)¹²⁸ (8·2⁻¹⁵² + 2⁻¹⁵⁰) < .054932 × 2⁻¹³⁶ < 2⁻¹⁴⁰.

Each product has one physical group, so only one choice of n and o per
product is needed before observing the new values. The alternatives
also meet the allowance separately. Use 1,024 bins throughout without
intersecting separately priced events.

Average the product ceilings over the n products of each group, sum
over groups and divide by 512·10⁹ to obtain C. This works for unequal
ranks. Constant products can instead use their actual eight energies
directly. The bits can depend on the very same images and setup.

The [physical layout](../StockFold.lean) gives the following inputs.
The last column assumes the packed opening energy is at most 224
in each applicable column. The middle choice needs no opening test.

| Columns | Groups | n | General o | Small-opening o |
| --- | ---: | ---: | ---: | ---: |
| 0–79 | 10 | 5 | 14,336 | 224 |
| 80–239 | 20 | 4 | 14,560 | 448 |
| 240–511 | 34 | 5 | 224 | 224 |

Padding in the last group of columns is also covered by the binary
allowance. The quantities o+nE never exceed 86,016. This completes
the proof of the uniform estimate for C.

## Quantitative checks and limit of the method

The checker gives the following ceilings rounded up. A common rank
lower bound means one may select exactly that many pivots in each
product, even when different products coincide.

The first four columns of results allow arbitrary opening energy.
The last uses 1,024 subdivisions with the smaller opening allowance.

| Rank | Order statistics | Allocation | 256 bins | 1,024 bins | Small opening |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | .455081 | .296675 | .278171 | .274843 | .090934 |
| 112 | .928973 | .541863 | .496334 | .490899 | .178959 |
| 104 | 1.298039 | .727844 | .663192 | .655621 | .242712 |
| 97 | 1.717564 | .948740 | .866383 | .857479 | .315120 |
| 96 | 1.786119 | .985662 | .900665 | .892540 | .326995 |
| 94 | 1.929426 | 1.063586 | .977952 | .968859 | .351839 |
| 93 | 2.003808 | 1.104177 | 1.019306 | 1.009991 | .364548 |
| 88 | 2.412781 | 1.343434 | 1.257969 | 1.248255 | .437706 |

In particular the [shift-independent lower bound](forced.md) cannot
exceed .975 on the rank-94 event except within the stated error,
since even the zero shift gives an upper bound on that minimum. A
ceiling above .975 at rank 93 gives no converse. These ranks need
not hold for arbitrary inputs.

On the [dense replay](balance.md) only opening column 200 exceeds 224.
Using its whole group at the general cap gives C = 6022523061 / 64000000000.
The certified joint cost bounds Δ from above because B₀ is nonnegative.
Thus g(1−C)−Δ exceeds .02777, enough even with the reserve. This checks
numerical compatibility on that output, without integrating the shifts
on the rest of the affine part. The [partial setup example](forced.md)
shows why C cannot simply be assumed small for every possible exposure.

The remaining obstacle in (1) is the upper tail of the **sum of signed
changes of scalar probabilities under one common test**, jointly with
the profile of lost ranks and opening sizes. A possible next step is
to use the same eight-plane envelopes for those changes. For a fixed
shift s and suffix value y the signed indicator is the difference
of two interval indicators. For s>0 it counts the upper boundary
(495−s,495] positively and the lower boundary [−528−s,−528) negatively.
For s<0 interchange the entering and leaving sides. This identity
also handles overlapping boundary intervals. The common test preserves the overlap gain. Keeping the signed
difference also avoids paying twice for unshifted overflows.
The sum must be integrated with S under the original shared setup.
A separate worst-case claim about each observed image pattern is
already ruled out. No estimate of (1) or of true protocol failure
follows from the obstruction alone.

Run `python3 -B replay.py /tmp/akita-grouped-check --section grouped_shortfall --section direct_rotations`
in the parent directory with a fresh output path. The checks include
reduced exhaustive comparisons of the allocation recurrence, rounded
convolution and omitted-weight distributions, exact grid counts, the integer Fourier
calculation and the physical replays. The direct rotations section
regenerates both scalar tables and checks them against the stored files.
