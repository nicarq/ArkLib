# Joint affine response with arbitrary masks

The target is [equation (8)](entropy.md#a-single-entropy-test-after-allowing-refinement)
on the original uncovered histories. Use the [pointwise formulation](joint.md#the-pointwise-restriction).
An upper bound for an event here removes at most its original
probability from the exact price. The strict inequality on the rest
must still be proved. All calculations concern the three fresh trials
of [Overflow.outcome](../OverflowLaw.lean). In particular these are
not conditionally uniform selected nonces.

## Carrying the whole affine relation

Fix the request, points and proposal words. Keep the single tape.
Condition on the earlier linear readings determining X₁ before T₁.
Given X₁, each T₁ word is affine on the remaining tape. To use
the law on a whole response, also fix the other X₂ contributions.
For example, the response and opening of X₁ are fixed given its
mask and point. The additional suffix readings of the tape with
T₁ digits as multipliers need care. One can expose all T₁ inputs to
those nonlinear readings, allowing zero remaining rank, or keep the
unknown contributions as residuals. Never assume that conditioning on
a nonlinear observation preserves an affine law. For a test on the
contribution of selected raw rows alone, no such exposure is needed.

The relevant data from [StockSource](../StockSource.lean) and
[Stock.foldParts](../StockFold.lean) are packets of 128 field words.
Their eight balanced base-16 planes occupy alternate cells of a
16-cell block of X₂. For any list of aligned packets take the affine
law of their concatenated field words

    X = B U + b  over F_q,     U uniform on F_q^d,   q = 2³²−99.

Here B has d independent columns. The choice of coordinates and
integer lifts of B and b is free before observing U. Let L be the
integer matrix from logical letters to physical L₂ response entries.
It includes packing P and the actual signed negacyclic multiplications
by any proposed masks. L may take any selected rows of the result.
For a fixed offset hⱼ the integer response on plane j is

    zⱼ = L Dⱼ(X) + hⱼ.

Here Dⱼ is Stock.digit on the chosen representatives. In an admitted
L₂ response the low digit of zⱼ is its balanced residue modulo 16.
The middle and high digits use the actual integer value.

Use the interval I of q representatives ending at 7(16⁸−1)/15.
The full balanced grid G extends it by 99 words on the left. Write
u for the representative of U, x for that of X, and choose the
unique integer wrap vector w for which x = Bu+b−qw belongs to I.
For any possible w, process the digits uⱼ of u from low to high.

    c₀ = b−qw
    tⱼ = B uⱼ + cⱼ
    xⱼ = balanced(tⱼ mod 16)
    cⱼ₊₁ = (tⱼ−xⱼ)/16

The identity after j steps is

    B ∑_{k<j}16ᵏuₖ + b−qw = ∑_{k<j}16ᵏxₖ + 16ʲcⱼ.

Consequently retaining u and the recomposed x in I and c₈ = 0
counts every true response exactly once. This gives an exact
finite sum for **any** function of all three response planes.
It works even at d = 0, when only a fixed response remains.
No independence between different projections of a common U
is introduced.

For an upper bound on nonnegative tests, sum over a cover of W
possible wraps, extend u to G and drop the terminal tests. Do not
condition the grid on the guessed wrap. At fixed wrap and previous
digits, the fresh uⱼ is uniform on (ℤ/16)ᵈ, so zⱼ modulo 16 is uniform
on a **translate** of the image of LB modulo 16. The shift can depend
on all previous digits. Put ρ = 2³²/q. For any single prescribed
eight-plane target, including offsets fixed by the exposure,

    Pr[hit | leaf, proposals] ≤ min(1, ρᵈ W / |im(LB mod 16)|⁸).       (13)

The same bound times the number of targets holds for a fixed list.
A direct grid bound on m source words would have paid q^(m−d)
before extending the grid. Here the cost W is only for wraps,
once across all planes. Both bounds can be capped at one.

More generally reveal output coordinates in a fixed order in each
plane. Given preceding coordinates, the next one is uniform on a
coset of sᵢℤ/16 for sᵢ in {1,2,4,8,16}. Compute sᵢ by the gcd of
16 and the next-coordinate entries of generators for the remaining
subgroup. Clear that coordinate using a generator with value sᵢ,
keeping 16/sᵢ times the generator as well. The latter is necessary
for a nonunit pivot. This generates the entire kernel by reducing
the coefficient of the pivot modulo 16/sᵢ. In particular the
product of 16/sᵢ is the image size. For any nonnegative sequential
tests with conditional means at most one under **each** such coset,
the expectation of their product is at most ρᵈ W on the true law.
This replaces an exact equality test by energy or likelihood tests
and allows dependence on already read coordinates.

[The enumerator](mask_relations.py) checks all 256 two by two
matrices modulo four, including the generator (2,1) where dropping
the residual generator would give the wrong second step. It checks
the exact terminal-filtered response histogram against direct
enumeration for 1500 affine cases over 13 with radix four, two planes,
four masks and ranks zero through two. The upper atom bound is
strict in 915 cases. Some cases violate it if W is omitted.

## Two complementary counts

Here is one application replacing the equal-proposal restriction
in [equation (12)](joint.md#what-the-true-affine-law-buys-including-a-constant-sum).
For two packets let M,N denote arbitrary later masks and write
R = (ℤ/16)[T]/(T¹²⁸+1), π = T+1. Each mask is a unit since it has
31 taps by [unrank_spec](../EarlyColex.lean). The nonzero ideal
generated by a polynomial of valuation v has size 2^(512−v).
Take v = 512 at zero. Indeed π¹²⁸ is twice a unit by the binomial
expansion. After substituting T = π−1 the constant term in the
factor multiplying two is odd, and π is nilpotent. Reduction
modulo π gives F₂. Every element outside (π) is invertible and
every nonzero element is a unit times a power of π. There are
512 successive factors of size two since π⁵¹² = 0 and |R| = 2⁵¹².

First suppose the packets X,Y have a common scalar direction

    X = a U + b,   Y = e U + f,    U uniform on F_q^128,           (14)

with at least one coefficient nonzero. The offsets are arbitrary.
There need only be such a direction after conditioning on complementary
affine coordinates. Choose a coprime lift of the direction with
|a|+|e| ≤ 92682. The integer diamond of radius 46341 contains
1+2·46341·46342 > q points. Two have the same value under a field
linear form with the required one-dimensional kernel. Their difference
is nonzero modulo q. Divide by the gcd and rescale U. As one lifted
word varies monotonically through I, the two wrap coordinates change
at most |a|+|e| times in total. Thus W ≤ 92683¹²⁸. This argument
counts joint wrap labels, without multiplying separate ranges.

For C = aM + eN of valuation v, LB = CP. Packing has 32 singles
and 48 independent pairs of determinant two, so its image has index
2⁴⁸. Mapping by C loses at most this index. From (13), at any
fixed target the price is at most

    ρ¹²⁸ 92683¹²⁸ / 2^(8(464−v)).                              (15)

For v ≥ 128 both a and e must be odd and the masks must have equal
support. The two independent support ranks coincide with probability
2⁻⁹⁸, including the truncation of the combinatorial decoder.
For v ≥ 189 choose δ = ±1 such that a+δe vanishes modulo four.
Then N−δM has valuation at least min(v,256), since e is a unit
and a+δe is a multiple of π²⁵⁶.

The other count applies on **any** affine packet law. Write
v' for the valuation of N−δM, t for the rank of X+δY.
Guess the contribution of (N−δM)P Dⱼ(Y) in its image on each
plane, then invert M. Each packed preimage has at most 2⁴⁸
choices. Each resulting logical residue of a digit sum or difference
has at most two integer lifts. Recompose the eight planes. This
gives

    Pr[hit | leaf, proposals] ≤ min(1, 2^(8(512−v'+48+128)) / qᵗ).   (16)

One can project to just the t independent sum coordinates and
use 2ᵗ instead of 2¹²⁸ per plane. At fixed integer sums retain
the larger individual rank on the surviving fiber as in (12).
For a prescribed logical sum digit h the number of choices of
the first digit is the number of pairs in [−8,7]² with x+δy=h.
Within a fixed residue sequence the different lifts recompose
to distinct field sums. The difference is a multiple of 16 of
absolute value below 2q. A nonzero multiple of q is impossible,
and the top differing lift dominates all lower ones. Thus for
a fixed logical target on single positions the second factor
of (12) uses the actual product of the eight maximal fiber counts
on each remaining pivot. This handles arbitrary target residues,
including ones with a trivial bound.

### Keeping both factors of (12) with several masks

Here is an alternative to (16) when simply counting all corrections
loses too much. It also covers more than two packets. Fix the
target of the response modulo 16 after subtracting known offsets.
Take a unit mask M as reference, and arbitrary integer coefficients
cᵢ, chosen before revealing the affine packet words Xᵢ. Let J
project a packed vector to the selected logical **single** positions
in their packed order. Thus J P reads those unpaired coordinates.
After multiplying the target on each plane by M⁻¹ and applying J,
the constraint is on

    ∑ᵢ cᵢ J P Dⱼ(Xᵢ) + rⱼ,      rⱼ ∈ C,
    C = im [ J M⁻¹ (Mᵢ − cᵢ M) P ]ᵢ   modulo 16.

The brackets concatenate the matrices horizontally. The image of
this block matrix accounts for coincident corrections. A cover of
the actual projected correction paths smaller than C⁸ is also valid.
Do not condition the packet distribution on those corrections.

For each candidate path r subtract it from the transformed target.
At a selected position l let Uₗ(r) be the set of tuples of field
words (xᵢ) satisfying all eight resulting digit constraints at l.
Compute two integers on this **one-position** set.

* Aₗ(r) counts possible field values of s = ∑ᵢ cᵢxᵢ.
* Bᵢₗ(r) is the maximum, over fixed s, of the number of distinct
  xᵢ in that fiber. Use zero on an empty set.

On the actual affine law let S be the vector of field sums on
the selected positions. Take a basis I of coordinate readings of
S, and a basis K of packet coordinates (i,l) on the kernel of S.
The latter is a basis of the readings restricted to the remaining
translation space. Both may be chosen separately for each r, with
no search over the observed values. Then

    Pr[hit] ≤ min(1, ∑_{r ∈ C⁸} ∏_{l ∈ I} Aₗ(r)/q
                                 · ∏_{(i,l) ∈ K} Bᵢₗ(r)/q).     (16a)

For each guessed path, ignore its consistency condition. The first
independent uniform coordinates must all land in their sum sets.
Their realized values determine **all** S. Conditional on them, the
second coordinates are jointly uniform on the remaining fiber,
hence the product of the second bounds. This remains valid if
several of those coordinates belong to one position. Sum these
unconditional bounds over the cover. Empty products are one.
An incompatible path can be dropped even at rank zero.

For equal masks and c = (1,1), C is zero. At the all-eight target
A ≤ 256 and B ≤ 9⁸. A row of rank a supplies at least a−rank(S)
remaining independent readings, recovering (12). For arbitrary masks
and arbitrary rank there is no guarantee that (16a) is below one.
It eliminates the equal-mask restriction on the two-factor count,
without assuming scalar direction (14).

[path_count](EntropyScope.lean.in) proves this finite counting
step for any cover and a separate reindexing of the same uniform
sample for each path. Use the field powers indexed by I and K as
its first two spaces. Completing their independent linear forms
to a basis parametrizes the unused coordinates and gives the
reindexing, including empty pivot sets. Use the Cartesian products
of allowed values as the two finite sets. The second set may
depend on the first. For impossible sum tuples take an empty
second set. The formation of the affine bases, the mask image
and these Cartesian products on the stock law is a written
argument, outside this Lean counting lemma.

The [enumeration](mask_relations.py) takes two single positions,
two or three packets over 13 and two radix-four digits. Use the
negacyclic ring of degree two. In the three-packet case the field
packets are (u,v), (au−1+2v,bv+2+u) and (2v,u), with c = (1,1,−1).
In the two-packet cases omit the last packet and its summand in
the second packet, and use c = (1,±1). Vary a,b in {−1,0,1} and
free the first zero, one or two of u,v. Start with scalar masks
cᵢ and optionally add 2(1+T) to the second mask. The correction
in one plane is either (0,0) or (2,2) modulo four. For each
free variable the sum is a pivot if its coefficient is nonzero,
otherwise use the corresponding first-packet coordinate. All 4691
observed target counts satisfy (16a). Keeping only the zero path
fails 37 checks. Among the three-packet cases with a nonzero
correction matrix, 501 bounds are below one. These finite counts
test the deduction and supply no stock frequency estimate.

### Simultaneous stock cost

Under (14) with slope other than ±1, t = 128 for either sign.
At v ≤ 127 the bound (15) is below 2⁻⁵⁸³. At 128 ≤ v ≤ 188 it
is below 2⁻⁹⁵. At v ≥ 189 use (16) with v' ≥ 189, below 2⁻¹⁰³.
The last two ranges together cost at most the larger bound times
2⁻⁹⁸. The target may be fixed separately for each mask pair,
before U. These conclusions include a zero coefficient.

For slope ±1 use X itself as U, so a = 1, e = ±1. Only Y can
wrap, in at most two ways per word, so W ≤ 2¹²⁸. Unless C = 0,
v ≤ 255 because all integer coefficients have absolute value at
most two. Use (13) with this smaller W. At C = 0 apply the
signed (12) on the 32 single positions for the all-eight target.
An odd mask preserves that vector modulo 16. The signed sum is
fixed, and at most nine choices per digit remain. This costs
at most (9⁸/q)³² even before charging mask equality. For a
different target in this cancellation case use its actual fibers.

Union over at most 55680 pairs of rows and aligned packet locations
gives less than **2⁻¹⁷⁸** for the all-eight pair contribution on
leaves satisfying (14). This includes perfectly dependent rows.
The count is for the specified pair contribution, not the full
response when other rows contribute. Nor does an arbitrary
rank-128 affine subspace have to contain (14). Bounds (13) and
(16) remain valid without (14), including rank zero. Neither
alone gives a small price on all leaves.

## A joint energy test at any rank

The following comparison removes the requirement of a large image
or an independent response projection on each leaf. **The residual
energy still has a price.** The comparison is a written deduction.
The Lean and numerical checks below cover specific parts of it.

### The part of the stock response that is affine before taking digits

Number cells of 128 words from zero. On [level one](../StockSource.lean),
[foldParts](../StockFold.lean) starts the T₁ digit cells at
12288 + 3520 = 15808. They end at 29888 exclusive. In row 29
of X₂ this is column 192. Consistency takes 32 more cells and
aQuotient 128 more. The rest ends at 3908608/128 = 30536, column
840. This last interval [352,840) can involve products of tape
entries with digits of readings of that same tape.

For every physical column j of X₃ choose

    k = 171j mod 512,     t = k if k < 352, otherwise k + 512.

Then 3t mod 512 = j. The entire set of t avoids [352,840) and
consists of complete eight-plane packets at stride two. After
the earlier readings determining X₁, both the response and opening
of X₁ are fixed. Consistency is fixed. The two terms of aQuotient
are linear in the remaining tape given X₁ and the proposals, so
expose them modulo q before taking their digits. All nonconstant
contributions to the chosen low cells 3t are now covered by the
affine carry law. No exposure of the nonlinear interval is required
for these cells. This layout argument works for every request and
all proposed masks. It gives no lower rank bound.

Fix a partition into c nonempty groups of physical columns on this
early exposure. Each comparison uses k = 0, 1 or 2 selected low
cells per column (here k is a count). For two, first justify the
law on both sides, for example by fixing the relevant T₁ words
on which nonlinear multipliers depend and then their linear
readings. One can always use a fully fixed side. A group may use
its own further linear exposure, generators, wrap cover and reveal
order. Only its **marginal** integral will be used. Choose the
comparison before revealing the digits to be scored. Never choose
the best of several tests from the observed score without paying
for the search.

### How much of a dependent digit can be kept

For step d and residue a, the fresh square has law
(−8+a+di)², i uniform from 0 to 16/d−1, 0 ≤ a < d.
Use the step-two grid as the reference. Clip the square **before**
multiplying by its packing weight.

| Conditional step d | 1 | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|
| Cap C(d) | 64 | 64 | 50 | 38 | 22 |
| Maximum excess per unit weight | 0 | 0 | 14 | 26 | 42 |

For every increasing convex F on [0,64] the mean of F on the
clipped law is at most its mean on the reference squares. This
is [low_comparison](EntropyScope.lean.in). On integers through
64, write F as a constant plus a nonnegative combination of the
64 functions (x−i)₊ for 0 ≤ i < 64, by taking successive slope
differences with initial slope zero. The kernel checks every
hinge at each of the 31 cosets by repeating each class to length
16. The [integer check](affine_profile.py) also checks failure
one higher at each nontrivial cap. Thus these are maximal integer
caps for **this** comparison. At rank zero a fixed square still
gets up to 22, the reference mean.

For the unclipped variants below with reference step s, require
d dividing s. Such a class is a mixture of step-s classes. The
shift r from the reference class in [−8,7] interpolates each
digit between successive reference digits with the same weights
1−r/s and r/s. The last right endpoint is 8, with the same square
as −8. Convexity proves domination after averaging. This includes
the degenerate grid at −8 for s = 16.

Write Lⱼ for the sum of retained low squares in column j with
weights 1 on positions divisible by four and 2 elsewhere. These
are the exact energy weights of [Stock.pack](../StockSource.lean)
since the two paired outputs have squares summing to twice the
sum of the input squares. Put all clipping excess in Hⱼ.
At a fixed guessed wrap and past digits, the conditional steps
from (13) work for every shift, regardless of other masks. A
backwards induction over the coordinates and planes therefore
compares every nonnegative, separately increasing convex test of
the Lⱼ with the independent reference grid, at cost ρ^dim W.
Here dim ≤ 110 · 2048 counts free T₁ field words. In the induction
the reference average over future coordinates preserves monotonicity
and convexity in the current coordinate. One may expose the entire
past input plane between planes. Within a plane reveal only the
preceding output letters, before clipping. The cap depends on the
fixed subgroup, never on the sampled shift.

### The second exposure on the same tape

Expose the remaining earlier folded data through X₂ by successive
linear readings as in [the image calculation](joint.md#removing-the-other-image-readings-on-affine-leaves).
The multipliers are fixed before each reading. At this point T₂
is affine. There are 300 products in cells [3312,5712), with
nⱼ = 4 image cells if 80 ≤ j < 240 and 5 elsewhere. In one group
choose any independent subset of their scalar field readings
on the translation space. This choice may use the X₂ leaf. Use
the same subset for all digit planes of a word. Retain the
following weighted image energy Yⱼ.

* For a chosen field word retain the actual squares of its digits.
* For every other word retain min(square,43/2) per digit and
  put the excess in Hⱼ. This includes constants and repeated
  words. For a bound known before these readings, charge at most
  85/2 times the weight per omitted digit in Hⱼ.

For a nonnegative increasing convex test, first replace every
omitted square by 43/2 pointwise. This is the mean square of
a uniform balanced digit. Jensen permits replacement by
independent grid squares, even if the omitted readings were
determined by the chosen ones. Compare just the chosen field
words to the grid, at cost at most ρ³⁸⁴⁰⁰. There is no rank
hypothesis, including at rank zero. Dropping the excess from
the bill as well would be invalid.

An alternative when words repeat is to split the image words in
each cell into two halves of 16 single and 48 double weights,
consistently across the planes. Use an independent subset and
the same clipping rule within each half. The sum of retained
energies equals the average of the two energies with doubled
image weights. Convexity of the test in the **vector** of
column energies bounds the expectation by the average of the
two comparisons. They can be identical random variables.
The choice between the whole and half grids is made on the
early exposure. Neither proof needs independent groups.

### Combining both exposures

Let Eⱼ = Lⱼ + Yⱼ. The rest Hⱼ includes unselected response
cells, middle and high digits, non-image openings, both clipping
excesses and up to 224 for a bit cell on [80,272). On a pass
the corresponding full energy is at most Eⱼ + Hⱼ. This equality
of low residues with actual low digits only needs to hold on
passes. On other paths define the score using the same residues
of the proposed response, regardless of admission.

On the independent low and image grids, round each cell energy
up in units of 50 and sum the resulting integers Rⱼ. In the
half comparison double image weights before rounding. At the
knots 50i use the lower convex hull Gⱼ of the values

    floor(−6 log₂ Pr[Rⱼ ≥ i]).

Linearly interpolate. The hull is nondecreasing. Keep rational
heights until the deterministic transfer below. Since the actual
grid energy is at most 50Rⱼ, the fourth-root telescope in
[tail_score](EntropyScope.lean.in) gives an exponential moment at
most 4 for 2^(Gⱼ/8) on that grid. All columns of this reference
grid are independent. The product test is jointly convex as
an exponential of a sum of convex functions.

For a group g of m columns choose ℓ ≥ ceil(log₂ W) and put

    S_g = ∑_{j in g} Gⱼ(Eⱼ)
    Z_g = 2^(S_g/8 − 2m − 2 − ℓ).

Given X₂, the mean of Z_g is bounded by its comparison with
fresh image grids at the observed Lⱼ, times ρ³⁸⁴⁰⁰. This is the
predictor. Its dependence on L is increasing convex and only
the early exposure determines its grid. Now apply the low
comparison to the predictor on that earlier exposure. Since
ρ^(225280+38400) < 4, the mean of Z_g is at most one, even
after averaging the true exposure probabilities. In particular
the choice of image basis later incurs no search penalty.

Pad to 512 scores by zeros. Outside an event of prior probability
at most 512 · 2⁻¹⁷⁶ = 2⁻¹⁶⁷, Markov and a union bound give

    ∑_g S_g ≤ K = 8 (2·512 + 178c + ∑_g ℓ_g).                  (17)

Together with the earlier charges in [the joint comparison](joint.md)
and the 2⁻¹⁷⁸ pair bound, this stays below ε = 2⁻¹⁶⁰ by exact
rational arithmetic in [mask_relations.py](mask_relations.py).
Conditioning the prior on passing, having a particular rank, or
being uncovered before applying that sum could invalidate it.

### What still has to be proved

Use [the same direct tables and saturation](joint.md#deterministic-transfer),
with D = 512 · 10⁹. Put bⱼ(0) = 0 and
bⱼ(i) = floor Gⱼ(50(i−1)) for 1 ≤ i ≤ ceil((nⱼ+k)14336/50).
For i = ceil(Eⱼ/50) this is a lower bound even for fractional
retained energies. For any of the checked nonnegative rates t put
u = 125000t. Define

    A(H) = min_t [uK + ∑ⱼ max_i (Vⱼ(ceil(Hⱼ/50)+i) − u bⱼ(i))].

Using the realized indices and (17) proves the unsaturated count
bound A(H)/D or saturation at one. All rates use the same event.
This step requires no law for H, which can depend on all the
scored digits. The remaining sufficient inequality is

    E_P[1{passing, uncovered} min(1,(40 A(H)/D−39)₊)]
        < 2.45 · 2⁻¹³⁶ − 2⁻¹⁶⁰.                               (18)

One can instead retain the exact grouped price wherever it is
smaller by applying the pointwise restriction (10) directly.
The energy test need not be sharp there. [equation_eight_of_joint](EntropyScope.lean.in)
checks the two averages, union charge and implication to (8)
**conditional** on the prior allowance, score comparisons,
count bound and strict profile budget. The stock affine exposure,
grid comparison and direct-table application above are written
arguments. The Lean kernel separately checks the carry identities,
the convex low-square comparison, the abstract averaging induction
and the transfer. It does not yet check a stock instance of (18).
The link from (8) to later estimates remains [the original one](joint.md#the-pointwise-restriction).

## Numerical separation and the remaining obstruction

The [profile checker](affine_profile.py) uses exact integer histogram
convolution. The byte width suffices for every
coefficient since each is at most the product of the total masses.
The knot score uses the integer bit length of the quotient of sixth
powers. Rational slopes give the lower hull. Each reported ceiling
passes A ≤ 499200000000 and the next multiple of 50 fails, for the
fixed list of rates. These are thresholds of this test only.

| Reference grid | 1 group | 8 groups | 32 groups |
|---|---:|---:|---:|
| Image only | 30100 | 29100 | 26100 |
| One low, step 2 | 25000 | 23700 | 18900 |
| One low, step 4 | 24500 | 23200 | 18200 |
| One low, step 8 | 22550 | 21300 | 16750 |
| One low, step 16 | 15750 | 14750 | 11750 |
| Two low, step 2 | 19900 | 18250 | 9950 |
| One low, step 2, image halves | 24400 | 21850 | 11600 |

These entries use ℓ = 0 and bound the **remaining** H, so adding
a low cell also removes its retained energy from H. With one low,
step two and one group, 128, 2048 or 8192 bits of wrap cost reduce
25000 to 24850, 23000 or 15800. A coarse wrap cover can be worse
than clipping fixed squares after exposing the contributing words.

For a rank comparison, omit t double-weight words in each of the 64
eight-column image tiles, keeping a joint independent projection on
the rest. Clipping adds at most 85t per column to H. Compare with
using the full grid and paying q per missing word, bounded above by
adding 32 · 64t to ℓ. Either bound works for any affine offsets. The
table shows how much uniform residual energy can precede this extra
charge, on the same 50-unit mesh with one low, step two and one group.

| t | 0 | 1 | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| Clip omitted words | 25000 | 24900 | 24800 | 24650 | 24300 | 23600 |
| Pay for dimension | 25000 | 23000 | 20750 | 15800 | 6850 | none |

At rank zero the worst possible image excess alone is
5 · 224 · 85/2 = 47600 on a five-cell column. Thus replacing all
excesses by their deterministic maxima does not finish (18).
Actual zero products have zero excess. The two situations must
remain distinguishable in a proof.

### Stock fixture checks

The [two earlier fixtures](dense.md) have the same X₁. For these
fixtures only, eight degree-2048 setup slots supply independent
T₁ words to the chosen side.

    (X₁ row, slot) = (80,237), (89,227), (74,214), (67,235),
                     (76,239), (77,243), (78,225), (79,233).

The checker reads all 110 entries of each slot in X₁. Each has
just the constant 1 in the indicated row. The slots miss the
native inputs. On the root they also miss all nonzero outer
multipliers in all eight slices. The opening and compressed bits
vanish as checked in the original fixture. Varying the slots thus
preserves X₁. In aQuotient at level one their two formal products
cancel modulo q, since multiplying the unit column by the expanded
mask gives that mask. They need not preserve the nonlinear suffix.

Fix the other slots for the **low comparison only**. The raw images
in these eight rows are then independent translated field words.
Use the images themselves as coordinates, so W = 1. Since the row
indices represent all classes modulo eight, exactly one of these
rows supplies each source column. Each mask is a unit and packing
contains all even increments, hence all conditional steps divide two.
For the image comparison use the exposure through X₂ from
[dense.directions](dense.py), which has the verified pivots at the
two realized prefixes. The predictor for the low comparison depends
only on the retained low energies, so it can be integrated using
a different slot exposure afterwards. These partitions need not
refine one another. Use the same fixed step-two test on the
entire X₁ leaf with this slot structure.
The availability of all image pivots at other X₂ prefixes is
unnecessary because missing words are clipped.

| Trace | max H | upper bound on S | A(H) | direct numerator |
|---|---:|---:|---:|---:|
| Dense | 51898 | 26 | 2507947358492 | 285667130122 |
| Shift | 10795 | 0 | 40677331153 | 168949851 |

The score bound uses the upper knot before convexification.
Both are below K = 9616. The shift profile clears the threshold.
Dense illustrates the loss from maximizing over the unknown images.
Its direct numerator already gives zero shortfall, while (18)
charges one before pass and coverage indicators. The earlier source
test also excludes this dense replay. These are checks of the
comparison, with no estimate of frequency or assertion that
dense survives the union of exceptions.

### Can averaging the direct table on its own fix the gap?

There is a quantitative obstruction for this strategy. It applies
before the coverage test and allows any image rank. On each X₂
leaf let Rⱼ be the actual energy in [0,3312) in column j, before
including any images or suffix bits. Let mⱼ be the number of
dependent scalar readings among the 128nⱼ words of its image
products, equal to their number minus their rank. Choose the
independent projections separately for different columns. Define

    aⱼ = max(0, 3500 nⱼ − 9000 − 128 mⱼ),
    L = ∑ⱼ Vⱼ(ceil((Rⱼ+aⱼ)/50)).

**Except with conditional probability less than 2⁻²⁹⁶, the full
direct numerator is at least L.** This lower bound is on an upper
estimate. It gives no lower bound on actual failure.

Indeed on one column compare only its independent field readings
to the grid and add independent grid digits for every omitted word.
If the true image energy is below aⱼ with aⱼ positive, the selected
energy alone is below it. Every grid completion then has energy
below 3500nⱼ−9000 because a missing word adds at most 128 to that
column. Every projected field tuple has the full grid comparison
at cost at most ρ^(128nⱼ). If aⱼ is zero the bad event is empty.
Let R⁰ₙ count the n independent grid cell energies individually
rounded up in units of 50 and summed. At energy strictly below
3500n−9000 one has R⁰ₙ < (3500n−9000)/50 + n. The checker verifies

    ∑_{n=4,5} count(n) ρ^(128n) Pr[R⁰ₙ < (3500n−9000)/50 + n]
         < 2⁻²⁹⁶,    count(4) = 160, count(5) = 352.

Use a union bound on the original leaf. Suffix bits can only
increase the numerator. This proof never multiplies probabilities
of the different projections.

For the **same earlier observation and L₂ proposal** as dense,
L = 804696877521 on the verified full-rank slice. Even the
hypothetical bound mⱼ ≤ 23 would give L ≥ 515955678606 > D.
Therefore on this slice the conditional mean of the clipped
direct price is above 1−2⁻²⁹⁶. The exceptional recorded draw is
compatible with that conclusion. Simply replacing the maximum
over unknown images by an average of this particular table is
insufficient on the slice. At the shifted observation L is only
317772351 at full rank. None of the numbers estimates how likely
the earlier observations are.

More generally let F be the set L ≥ D. On F the direct price
saturates apart from the event just bounded. Outside the group
exception (17), A(H) dominates the full direct numerator.
Consequently (18) **requires**

    P[passing, uncovered, F] < 2.45 · 2⁻¹³⁶ − 2⁻¹⁶⁰ + 2⁻¹⁶⁷ + 2⁻²⁹⁶.

This remains true if coverage depends on the images, since the
two unconditional exceptional masses were subtracted before any
conditioning. It is not a necessary condition for (8). The dense
prefix is already exceptional in the earlier source test, so its
existence does not refute even this necessary condition for (18).

**Next obligation.** Keep the actual integer contribution on each
carry step, including the corresponding middle and high digits.
Price F under the earlier law first. On expensive profiles where
a small prior mass cannot be proved, retain the exact grouped
shortfall in (10), which accounts for overlapping overflows.
Averaging the direct count alone can lose this gain even with
every image free. Arbitrary affine offsets, the nonlinear suffix
and the joint prior mass of the remaining profiles are still
uncontrolled. No unrestricted field of Retained.Estimates is
discharged.
