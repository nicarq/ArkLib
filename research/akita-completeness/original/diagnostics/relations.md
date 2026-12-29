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

### Simultaneous stock cost

Under (14) with slope other than ±1, t = 128 for either sign.
At v ≤ 127 the bound (15) is below 2⁻⁵⁸³. At 128 ≤ v ≤ 188 it
is below 2⁻⁹⁵. At v ≥ 189 use (16) with v' ≥ 189, below 2⁻¹⁰³.
The last two ranges together cost at most the larger bound times
2⁻⁹⁸. The target may be fixed separately for each mask pair,
before U. These conclusions include a zero coefficient.

For slope ±1 take a = 1, e = ±1 and W ≤ 2¹²⁸. Unless C = 0,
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
