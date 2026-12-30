# Eliminating low energies without residual rank

Take the fresh prior of `Overflow.response_mean`, with one shared
tape, the original points and one attempt at each of L₀ through
L₂. Retain the actual payment event D, minimum count M and direct
table W from [(51)](band_rows.md). Keep the separate (33). For
each request the following bound holds, even when the remaining
image law given the observations through X₂ has rank zero.

    E[1_D M] ≤ 2⁻¹⁴³ + E[1_{D outside C} M].                       (55)

Here C is the test below on the original X₂, image, bit ceiling,
opening and the four upper response energies per column. It
does not read the low output digits. This removes a part of
the restricted moment estimate in (45) by the strict comparison
in [(49)–(51)](band_fit.md). No bound on the frequency of C
is needed for (55). **The integral outside C is still open.**
One can also remove the set of (54) at its own charge by a union
bound. Neither test changes coverage, first-passing selection,
the challenge filter or the retained costs for L₄ through L₆.

## The price test

Write G for the nine groups of positions t in [0,1024) cut at
64,192,…,960. Each group has n = 64 or 128 positions. For each
position let Lₜ be the packed energy of its lowest response digit,
and put dₜ = (Lₜ−4928)₊ / 9408. We will compute a cap A on
∑ₜ dₜ² outside a paid exception. Use zⱼ as in [(54)](joint_grid.md),
including separate upward rounding of gⱼ and Bⱼ to multiples of
50. Here Bⱼ includes **both middle and both high** cells. Use
the saturated direct12 table Vⱼ on j < 80 and direct11 otherwise.
The test C is that for some u ≥ 0,

    ∑ⱼ max_{0≤l≤28672} [Vⱼ(ceil((zⱼ+l)/50))
                        − u ((l−9856)₊/18816)²] + u A/2 ≤ 499200000000.   (56)

The maximum takes integer l. Only l = 0 and l ≡ 1 mod 50 need
checking since the price is constant until the next change and
the subtracted term is nondecreasing. The choice of u can use
all the displayed data. It has no statistical charge.

On a passing history put t = 171j mod 512 and l = Lₜ + Lₜ₊₅₁₂.
The table entry dominates Wⱼ(ceil(Rⱼ/50)) by subadditivity of
the ceiling. The penalty is at most u(dₜ²+dₜ₊₅₁₂²)/2. Thus the
test forces the original direct price below or at its limit
when the cap holds. The miss required on D is impossible.
The remaining task here is to justify A. All L₂ masks in that
argument are fresh before imposing passage. The low letters
extend to every proposal by reduction modulo 16.

## A comparison for just one raw input

Fix a native request and a passing root attempt before the shared
setup. Use the [separate marginal argument](../universal/marginal.md)
for raw T₁ products indexed by v < 109. Outside a common exception
of mass below 2⁻³²⁰ each product is structurally zero or has a
uniform comparison on its own good leaves. Use a whole product
except at

    v ∈ {67,74,78,85,89,96,100,107},

where it suffices to use 128 words at a time. Dropping the other
good restrictions increases any nonnegative integral on this
submeasure. In particular we **never assert conditional uniformity
on the intersection**. Dropping L₁ passage is legitimate here.
These raw T₁ products are computed from X₁ independently of
its proposal. The remaining entries of X₂ can depend on that
proposal and on the same tape.

Each raw product starts at physical address 15808 + 128v in X₂.
Within a group its positions use a single fresh mask row r and
cover that group. Split products crossing the 1024 boundary
between groups. There are 123 incidences (G,r), counting even
the ineligible ones from structural zeros. In the eight partial
cases split each consecutive 16 positions into the two sets of
eight alternating positions. Each set then reads all eight
planes of just 128 field words by `Stock.decompose`. The density
price of replacing a uniform projection by the complete radix
grid is at most (2³²/q)²⁰⁴⁸ < 1.001 with q = 2³²−99.

For n positions, possibly a piece of size eight, work modulo
16. With wᵢ = 1 for 4 dividing i and 2 otherwise define

    g(j) = (j−8)² − 43/2 − (−1)ʲ/2,    0 ≤ j < 16,
    Z(y) = ∑ᵢ wᵢ g(yᵢ),
    F(y) = (1/n) ∑ₜ (Z(yₜ)/9408)².

Use the periodic extension of g. Then 0 ≤ F ≤ 1, F(0) = 1,
and F(Y+8) dominates the average of dₜ² at actual response Y.
Indeed ∑ wᵢ = 224, each subtracted constant is at most 22 and
the translated square is exactly the low letter square.

The kernel K(x,y) = F(y−x) is a sum of products of the same
real features at x and y. One explicit factorization uses
f(j) = 2 floor((j mod 16)/2) − 7 and the identity

    g(b−a) = (1/8) ∑_{j=0}^{15} f(j+a) f(j+b).

Factorizations are closed under nonnegative sums, products and
natural powers. In particular K and every power of K are
positive semidefinite. This gives two useful comparisons
without a complex character calculation. For independent draws
X,X′ from one law and Y,Y′ from another,

    2 E K(X,Y) ≤ E K(X,X′) + E K(Y,Y′).

This follows by squaring the difference of the mean feature
vectors. The average of F on any subgroup therefore dominates
that on any of its translates. Apply the inequality with uniform
draws from the subgroup and the translate. The same holds for
F raised to a natural power, so shrinking a uniform subgroup
can only increase these moments.

For one eligible incidence let X be its packed raw input and m
its fresh mask. Put

    q(X) = max_h Pr_m[F(m X − h) > a].

The maximum includes every translate, so h may depend on X and
on all other mask rows. Here multiplication is negacyclic and
uses one mask for all n positions. On good histories take the
indicator w(m) for a maximizing translate. Off the common good
event set q and w to zero. With m′ an independent copy, Cauchy
for the feature vectors and the unit diagonal give

    a² q² ≤ E[w(m)w(m′) F((m−m′)X)] ≤ κ q + e,
    e = E[w(m)w(m′) c],  c = 1{supports differ} F((m−m′)X).

Set c = 0 off the good event. The support of
[`Stock.laterMask`](../StockSampler.lean) matches a specified
one with probability κ = 2⁻⁹⁸ by colex injectivity. The 31 sign
bits are unrestricted. Only the weighted diagonal term costs
κ q. An unweighted κ would use up the budget.

Now average over the earlier law and suppose R = E q² ≥ p²,
where p = 2^(−b/2). Then E q ≤ R/p and E e ≥ R s for
s = a²−κ/p > 0. Multiply the tangent inequality

    96 s⁹⁵ c ≤ c⁹⁶ + 95 s⁹⁶

by w(m)w(m′) and take means. This gives E c⁹⁶ ≥ p² s⁹⁶.
On the other hand for fixed different supports, the difference
has valuation below 128 for π = 1+X in the degree-128 negacyclic
ring modulo 16. The [packing calculation](../universal/valuation.md)
shows the raw grid image contains π⁹⁶. Thus on the comparison
grid, position outputs are independent uniform subgroup elements
with each subgroup containing π²²⁴. Use the subgroup inequality
above and the marginal density to get

    E c⁹⁶ ≤ 1.001 law(n,2)[96] / (n · 9408²)⁹⁶ < 2⁻ᵇ s⁹⁶.

The [integer calculation](joint_masks.py) checks the strict
inequalities using [geom.py](../universal/geom.py). To sample
π²²⁴ choose independently for each residue class modulo 32 a
uniform p₀ in {0,2}. Its four entries are then independent
uniform members of p₀+4ℤ modulo 16. This follows from
π¹²⁸ being twice a unit and π⁹⁶ modulo two generating all
period-32 vectors. The moment calculation sums the four entries
at their common weight, then combines the 32 classes and the
n positions by binomial convolution.

| n | a | b |
|---:|---:|---:|
| 128 | 0.116 | 176 |
| 64 | 0.136 | 176 |
| 8 | 0.342 | 184 |

This proves E q² < 2⁻ᵇ. For a partial product, a group mean
above 0.342 requires at least one of its at most sixteen pieces
above 0.342. By the finite sum square inequality and the union
bound, its full q has second moment at most 16² 2⁻¹⁸⁴ = 2⁻¹⁷⁶.

## Which two masks may be averaged in sequence?

Call row r invariant on a group if at each position the entire
input vector modulo 16 is constant 0 or constant 8. The constant
may vary by position. The odd support size then makes its
contribution fixed modulo 16, including negacyclic signs.

At the actual prefix retain in each group the non-invariant
incidences with the smallest a above, called donors. These
cannot be structural zeros. With none take a = 1 and no donors.
Join two groups if both have donors and some donor of one is
invariant in the other. This graph on nine groups is used only
for the low digits. It does not replace the graph on 512
columns in (51).

For a joined pair let r be a donor of the first group and s
one of the second which is invariant in the first, exchanging
the groups if needed. These are different rows. After fixing
the prefix and all other masks, the first event F > a does
not use mask s. For each value of mask r integrate s first
in the second event. The resulting bound is at most qₛ
regardless of the contribution of r. Then integrate r on the
first event to get qᵣ qₛ. Averaging over the prefix costs at
most 2⁻¹⁷⁶ by the two second moments, even with arbitrary
dependence of the earlier products. Apply this reasoning to each
fixed ordered choice on the part where it is used. The choices
depend on the prefix, so pay a union over at most 123² choices.

Consequently outside this exception all groups exceeding their
a form an independent set I. Take the following cap, maximizing
over the at most 512 subsets of the nine groups.

    A = ∑_G n_G a_G + max_{I independent} ∑_{G∈I} n_G (1−a_G).

The reduced check uses all packable pairs modulo four and four
signed monomial masks in degree two. It tests 17040 combinations
of translated hit sets with one invariant row. Without that
condition use the same packed (3,1) in each row of both groups.
A translate of the origin then gives four simultaneous hits
out of sixteen, whereas each single mask has maximum translated
atom 1/4. A product bound would count just one hit.

## A stronger cap when earlier rows are available

For a group with four nonzero fixed X₁ rows v < 65 and two
rows 65 ≤ v < 109 each containing a complete active T₀ packet,
all at the physical incidences of this group, use a = 0.084
for n = 128 and 0.090 for n = 64 even if the independent set
included this group. Select the rows by the native input and
root attempt alone. In particular this condition does not
require four independent fixed rows. One earlier and one late
row have the [joint comparison](../universal/orbits.md#input-only-conditions-any-native-rank).
Observe the touching native products and the earlier product.
On either sign, with rank r of the complete active packets,
the bad span has dimension at most r+3. Pay

    8^(2048(r+3)) / q^(1024(r+1)) < 2⁻⁴⁰⁹⁵⁹,    1 ≤ r ≤ 24,

for each sign and choice. Use the joint grid on the remaining
leaves, dropping the successful span indicator before
integrating the earlier product. The price for all comparisons
is at most 2 · 65 · 44 · 2⁻⁴⁰⁹⁵⁹. The joint grid density is
below 1.001 for at most 4096 field words.

Here is why these pairwise comparisons suffice for this cap.
At fixed X₂ split the six selected fresh masks into two triples
of two earlier and one late mask. Fix all other masks. Apply
the two-sample inequality to F raised to power i with the first
triple on one side and the negative of the second plus the
translation on the other. This bounds the moment by the
average of two moments with differences of independent copies
of each triple. In each such moment, averaging the kernel over
the late mask difference still gives a factored kernel. Indeed
replace each feature by its average under translation by one
late mask contribution. Use the inequality again on the two
earlier differences. The terms now use four signed masks on
**one** earlier input and two on **one** late input. These
signs preserve the original law. It is legitimate at this
point to integrate the corresponding pair of raw inputs.

For the resulting mask sums, if either valuation is below 128
use the π²²⁴ comparison. Both valuations reaching 128 costs
at most 2⁻¹⁹⁶ by fixing the last support of each sum. If either
is below 256 use the π³⁵² subgroup, with p₀ uniform in {0,4}
and the four entries independent in p₀+8ℤ modulo 16. Both
reaching 256 costs at most 2⁻²⁹⁰. Indeed a pair must cancel
exactly, of probability 2⁻¹²⁹. For the four masks the [signed
support count](mask_moment.py) bounds coefficientwise
divisibility by four by

    (1 + 12 x² + 8 x⁴)¹²⁸ / (2⁵¹⁶ x¹²⁴) < 2⁻¹⁶¹,   x = 262/1000.

The checker uses i = 34 for n = 128 and 35 for n = 64.
It computes the two moments of F by binomial convolution,
weights the coarser one by 2⁻¹⁹⁶ and adds 2⁻²⁹⁰. After density
and division by aⁱ the result is below 2⁻¹⁶⁸ per group.
Combining with the preceding comparisons proves (55), since

    512 · 511 · (2⁻³²⁰ + 2 · 65 · 44 · 2⁻⁴⁰⁹⁵⁹
                 + 123² · 2⁻¹⁷⁶ + 9 · 2⁻¹⁶⁸) < 2⁻¹⁴³.

The combined cap takes the smaller bound on each group before
maximizing over independent sets. Without the extra rows the
first formula always applies, even with no eligible donor.

## What the price can certify

[The replays](band_rows.py) read the actual prefix and six
response cells per column. The rank-zero trace has the extra
rows in every group by its distinct monomial positions and
active native packets. Only the graph cap is used for the
other three inputs. These tests concern the observed histories,
with no inference from their sampled frequencies.

| Trace | Group edges | 1000 A | u / 10⁶ | Ceiling in (56) |
|---|---:|---:|---:|---:|
| Counted pair | 6 | 684544 | 60 | 91995015388 |
| Rank zero, graph alone | 18 | 742400 | 3180 | 1634172153076 |
| Rank zero, joint comparison | 18 | 86784 | 5770 | 372989004169 |
| Dense | 21 | 402944 | 820 | 296034692754 |
| Shift | 35 | 289792 | 6 | 2008766687 |

For constant zⱼ, the integer test with the following fixed
rates succeeds at z and fails at z+50. The second test says
nothing about success at a different rate or an actual failure
of the protocol.

| 1000 A | z | u / 10⁶ |
|---:|---:|---:|
| 86784 | 39000 | 5991 |
| 289792 | 33300 | 3016 |
| 402944 | 31300 | 2287 |
| 684544 | 28050 | 1399 |
| 742400 | 27550 | 1291 |
| 1024000 | 25750 | 0 |

## Verification boundary and remaining obligation

The [private Lean scope](JointMaskScope.lean.in) proves the
factorization `factor_energy`, the two-sample inequality
`two_samples`, and `conditional_square_estimate` from the
abstract support loss, event and grid moment bounds. It proves
`ordered_masks` given the two conditional means and `full_price`
given the pointwise envelopes, cap and total price test. The
application to the physical layout, finite fields, mask law,
graph, exceptional sets and integer evaluations is a written
proof with executable arithmetic. It is not a Lean proof of
a stock tail. Run `replay.py` with a new output directory and
`--section band_pair`.

The remaining integral requires the **joint** price miss and
minimum count outside C, including histories with little raw
activity. The offsets z include the actual shared setup and
upper response digits. There is no license to treat those
digits as independent of the prefix, or to charge all failures
of (56) as genuine price misses. Equation (33) and the four
estimates of `Retained.Estimates` remain open.
