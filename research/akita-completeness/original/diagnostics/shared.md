# Why conditioning on the entire setup can lose the L3 bound

**The sum of the exact coordinate rejection probabilities cannot pay for
L3 at every reached L2 state.** This holds even after averaging over the
fresh L2 proposal, keeping its pass indicator and capping the charge at one.
Thus replacing the numerical range tables with exact marginal tails would
still leave a dependence problem.

This is a written proof with finite arithmetic and witness checks. It
rules out one way of proving the unrestricted third estimate in
[Retained.Estimates](../RetainedBudget.lean). It **does not** rule out
that estimate. In particular the example gives no lower bound on actual
exhaustion. It keeps the [original coins](../Challenge.lean) and changes
no protocol parameter.

## What is being tested

At a physical L3 witness x, let N be the number of coefficients outside
[−528,495] on a fresh L3 proposal and let λ(x) be its exact mean. By
linearity this is the sum of 65,536 marginal probabilities, with all
correlations preserved. The best lower bound obtained by subtracting
that sum from one and using nonnegativity is (1−λ)₊. Its shortfall price is

    U(x) = (1 − 40(1−λ(x))₊)₊.

Fix a request, shared tape, earlier successful proposals and all points.
Write X₂ for the actual state going into L2. Let S denote passage of one
new L2 proposal and use X₃ only on S. There is a choice of all the fixed data
above for which

    E[1_S U(X₃) | fixed data] > 2⁻¹⁷.

The inner expression is the local `freshStep r 2 price` of
[OverflowLaw](../OverflowLaw.lean). Its proof checks the upper comparison
with the true shortfall and transfers a first-moment lower bound to the
displayed obstruction. The geometry, scalar probability bound and
instantiation of its first-moment hypothesis are below.

Because λ≤65,536, pointwise λ≤39/40+65,536U. It therefore suffices to
find a finite distribution of tapes giving the same prior data except for
the tape itself and satisfying E[1_S λ(X₃)]≥3/2. The probability law used
for **finding** such a tape need not be the protocol's law. Every tape in
its support must be a possible outcome of the original setup. No frequency
of these tapes in a uniform draw is inferred from this calculation.

## A prefix allowing every T₂ assignment

The thirteen triples (g,s,h) in [shared.py](shared.py) specify one table.
For each, set the coefficient at 2048(512g+⌊s/5⌋)+h to 128^(s mod 5).
All other coefficients and the ordinary query are zero. The native input
has one unit monomial per listed slot, seven nonzero blocks and no
contribution to the root opening. The chosen masks are decoded from
actual words by [physical.py](physical.py). Inactive blocks may use any
valid word. The root and L1 masks are used first, as permitted by the
first-passing rule. Their respective response ranges are [−2,2] and
[−116,103]. The L2 mask in the replay demonstrates a passing proposal
but is not fixed for the first-moment calculation.

[shared.cpp](shared.cpp) starts with a concrete tape and points. It sets
the five indicated runs of eleven degree-2048 slots in that tape to zero.
They are the occupied outer-image columns at the root. All these are
admissible choices made for the existence proof. The checker rebuilds
both folds using [physical.hpp](physical.hpp). It records all degree-2048
tape slots read against nonzero multipliers through X₂ except during the
formal L1 outer opening product D₁. It also fixes the first 32 slots.
All earlier reads in the remainder of this argument use this same tape.

The ten bands of [Stock.images](../StockSource.lean) each read 1,024
degree-128 cells. On each band take columns outside the fixed slots, and
in band 3 also avoid every D₁ slot. In each case the 30 rows of X₂ have
a 30-column minor with unit pivots in the ring modulo X¹²⁸+1.
[polynomial.py](polynomial.py) checks each inverse by multiplication,
so no irreducibility assumption is needed. This gives arbitrary changes
to all thirty products of the band. Polynomial products use base 2⁸⁰
integer convolution. Each coefficient is bounded by 2¹⁶(q−1)²<2⁸⁰
for q=2³²−99.

First make the changes in bands other than 3. At this point D₁ could
change. Correct it in the first two degree-256 slots of big slot 194 in
band 3, outside all fixed slots. Their opening multipliers v,w have
degree 255, and v has a verified inverse modulo w. For the negative change
r in the full formal product take a=(r v⁻¹ mod w) and b=(r−av)/w.
The degrees of a,b are at most 254,255 since deg r≤510. Thus adding
a,b restores both the reduced value and its upper part. Finally correct
band 3 on its minor without touching D₁. The entire L1 suffix is restored,
including its binary compressions. Holding the earlier readings by order
of evaluation proves the original X₂ is unchanged. The construction uses
the original points and the same setup in every fold, and does not use
the new L2 mask. The L2 opening is now fixed as well.

## A lower bound before sampling L2

Select j<80 or 272≤j<512, omitting j≡7 modulo 8 in both intervals.
There are 280 such columns. Each contains five T₂ cells and no binary
cell. Independently for each of the 38,400 words prescribe independent
fair digits in {−8,7} on planes zero through six and {−7,7} on plane seven.

Every such digit tuple represents a legal field word. Its integer is
at least −8(16⁸−1)/15+16⁷ and at most 7(16⁸−1)/15, within the exact
representative interval. Lift each assignment as above. The new L2 mask
and all L3 masks are independent of this assignment. Pass S depends
only on X₂ and the L2 mask.

In cell k of the L2 response, look at the 30 corresponding input cells.
For each row and i=0,1,2 let b be its count of entries divisible by 2ⁱ
but not 2ⁱ⁺¹. At any fixed rotation, the probability that none of the 31
taps in that row sees this class is at most

    min(1, binom(128−b,31)/2⁹⁸).

This counts even supports outside the colex prefix. Take the product
over rows, then the sum over classes. With this sum denoted by eₖ, the
probability of hitting all classes is at least (1−eₖ)₊. On this event
select one hit per class by support alone. Holding the other signs fixed,
the three independent signs give all eight residues of one parity modulo
16 equally. In comparing two choices of signs, the least class that
changed makes the difference nonzero modulo 16. The mean squared low
digit is at least 21 under either parity.

Each cell's logical weights from packing are 32 copies of 1 and 96 of
2. The prospective low energy at cell k thus has mean at least
21·224·(1−eₖ)₊. Sum the two bounds for k=171j mod 512 and k+512 using
the [actual addresses](../columns.md). Their average over the 280
columns exceeds 8,850. The low digit can be defined periodically off
passage. By [Stock.early_score](../EarlyStock.lean) and the deterministic
cap of 28,672, restriction to S leaves an unnormalized mean above 8,700.
This step uses the L2 probability bound only on an actual reached X₂.


## Exact scalar law and its first moment

Fix a selected physical column, an output rotation, the L2 mask and
the fresh L3 masks. Let u be the signed contribution of the nonimage
cells. The five image cells contribute 155 signed taps in total. Pull
them back to the logical letters through [Stock.pack](../StockSource.lean).
Write L for the number at singleton positions, W=310−L, m for the number
of packed pairs hit twice and B for the signed sum of all resulting
coefficients. Each pair hit twice gives a coefficient of magnitude two
and one zero. A pair hit once gives two unit coefficients. A singleton
gives one. Thus n=W−4m coefficients have magnitude one.

Let Rₙ and Rₘ be independent sums of n and m fair signs. Averaging the
prescribed T₂ digits, twice the response plus 33 has distribution

    2δ + 15(Rₙ+2Rₘ),    2δ=2u+33−B.

The exact failure threshold in absolute value is 1025. With t=W−271.25,
the conditional probability q of a failure at this coordinate satisfies

    10⁶ q ≥ −11.2 + 2.98t − .03t² + .02608δ².

[overflow.py](overflow.py) verifies this integer inequality. It computes
the tails from the coefficients of (1+X)ⁿ(1+X²)ᵐ by logarithmic
differentiation. It enumerates 155≤W≤310, 0≤2m≤W−155 and |2δ|≤1500
with the parity forced by B≡W modulo two. Above 1500 the larger tail
alone at 1500 suffices using |2δ|≤7500 in the polynomial. Neither a
normal approximation nor independence of rotations is used.


The mean of t over rotations is zero. The mean of t² under the masks
is below 192. Indeed on full uniform supports the singleton count has
variance 5·31·(1/4)·(3/4)·97/127 by sampling without replacement.
The five actual supports have density at most
(binom(128,31)/2⁹⁸)⁵ relative to those uniform supports. This comparison
uses the nonnegative square about the full-support mean.

At each selected column u and B use disjoint L3 mask rows. Averaging
the independent signs eliminates all cross terms and leaves the constant
16.5², the nonnegative contribution of B and the sum of selected
nonimage squares. Averaging over the 128 rotations gives a factor
31/128 on the energy in the nonimage cells. Retain just the two low
cells. The unnormalized mean of δ² on S is therefore at least

    (31/128) · 8700 + (1−.0047198061) · 16.5².

Apply the scalar inequality with the pass indicator. Use the full
negative constant and full negative second-moment cost. Multiplying by
280·128/10⁶ gives more than 3/2 for the expected count on S. All omitted
columns are nonnegative. [Overflow.obstruction](../OverflowLaw.lean)
now applies to the finite uniform distribution of the 307,200 fair
choices of logical digits, with one tape per assignment.

## What remains

The local obstruction applies also to any charge dominating U pointwise.
It leaves open an estimate of the union by exploiting the overlap of
coefficient failures. Even with the same union bound it leaves open an
average over the actual setup. Under the true **uniform** measure on an
affine set of tapes through this prefix with the displayed readings fixed,
T₂ is uniform, by the surjection and equal sizes of fibers. The artificial
choice of the 307,200 fair signs has a very different law. For instance
the entire set of its image values has uniform probability
2³⁰⁷²⁰⁰/q³⁸⁴⁰⁰ on that affine set, less than 2⁻⁸⁸³²⁰⁰ since q>2³¹.


The missing unrestricted input is the weighted mass of the remaining
shortfall across *all* reached prefixes. Full rank on the seven-block
example does not give full rank on other requests. Pricing the conditional
union bound uniformly over the tape is too strong. Proving the
[retained estimate](../reachability.md) averaged over the original tape
would still suffice for the L3 part, with the same three later obligations.

## Replay and sampling

From the original directory run

```sh
python3 -B diagnostics/shared.py --samples 2048
```

The default replay omits the sample. It checks the pivot and energy
certificates and rebuilds three complete witnesses through L2. For an
additional experimental comparison the command above applies the same
2,048 seeded L3 proposals to each. They illustrate the difference between
the first moment of the number of overflows and the probability of at
least one overflow. These draws estimate neither the reach probability
nor an unconditional tail.

| T₂ target | Direct sum with binary allowance | Sampled rejections |
| --- | ---: | ---: |
| Zero | .306556817 | 0 |
| Repeated −8 with plane 2 set to −7 | 14,337.365815167 | 469 |
| Varied signs as in the construction | 7,607.922071201 | 2,048 |

The table sums [direct prices](../l3/rotation.md) converted from billionths.
Divide it by 512 and cap at one for the rejection upper bound. The
previous two witnesses, L2 proposal, L2 response and opening are identical
across these three tapes. The binary suffix is recomputed in each case.
The existence proof does not identify its tape with any particular sample.
