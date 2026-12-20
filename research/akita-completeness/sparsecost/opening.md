# A four-variable bound for arbitrary sparse opening data

Use the [selected-prefix experiment](../shortspan/openings.md) and
[trace maps](../moving/points.hpp). Assume that at least
one of the 1,024 packed entries in the block is zero. Thus the full affine
opening matrix has column rank equal to that of the four stacked maps
on all rows, including all differences with the zero row. Drop columns
of this matrix that vanish identically. Their actual scalar value is
zero, since even the affine offset is zero. This only increases the
upper estimate for the energy on a pass.

## Eight positions at a time

For each fixed residue k modulo 16, the trace maps preserve the eight
positions k+16a, 0≤a<8. In this order they act as multiplication by
1 and by Y^b+Y^(-b) for b=1,2,3 modulo Y^8+1. The remaining columns
in these eight positions split into two independent sets, each of
size at most four.

To see this, first work over the rationals. Put E=Q[Y]/(Y^8+1), a
field by Eisenstein after translation, and K its real subfield under
bar(Y)=Y^(-1). Its fixed space has the four indicated basis elements.
Take a rational linear combination v in E of the rows restricted to
these eight slots, choosing it so no coordinate active on any of the
four maps is lost on all four maps. This avoids a finite union of proper
subspaces. If all coordinates vanish there is nothing to show.
Otherwise the stacked row span contains vK. For the usual coefficient
dot product the orthogonal complement of vK is Y^4 vK. Indeed the
constant coefficient of a conjugate product gives the dot product,
and Y^4 times a real element is anti-invariant. Both spaces have
dimension four.

If projection of vK at any coordinate a vanishes, Y^a belongs to
Y^4 vK and vK is a monomial multiple of K. In that case the seven
active coordinates are one singleton and three pairs with coordinates
equal up to sign. Split the pairs and put the singleton in the first
set.

Otherwise all coordinates are active. Projection onto any three has
rank at least two. For if its rank is one, the orthogonal complement
contains two independent vectors supported there. Their two by three
matrix has all two by two minors nonzero since its kernel on those
positions is spanned by a vector with every entry nonzero. Write the
two vectors as x,y in Y^4 vK. Then x bar(y) - bar(x) y = 0. Expanding,
each pair contributes its nonzero minor times Y^d - Y^(-d) up to
sign, where d is cyclic distance in 1..4. These four elements are
linearly independent, including 2Y^4 at distance four. Of three pairs
at least one distance occurs exactly once, since a regular triangle
cannot lie in an octagon. This is a contradiction.

For a set A the rank of vK projected there is
|A|−4 plus the rank of Y^4 vK projected on the complement, by
rank-nullity. The latter is a translated projection of vK. Thus
sets of size five have rank at least three and sets of size seven
have rank four. Inclusion proves that all sets have at least half
their size in rank. The two-independent-set criterion of the matroid
partition theorem now gives the desired split for vK, and therefore
for the stacked rows.

This split transfers to the actual field. Every nonzero minor needed
has size at most four in the original stack, with entries of magnitude
at most 32 because a packed input has magnitude at most 16. Its
absolute value is at most 16·32^4 < q. The argument does not require
the rationally chosen v to reduce to a nonzero vector.

## Fourth power on a pass

Within each set use the sum of centered digit squares, multiplied by
56. Average these 32 variables with weights w_k/56 each, using both
sets at every k, where w_k=1 on multiples of four and 2 elsewhere.
These weights sum to one. This gives exactly the retained opening
contribution. Empty sets cost zero. For the full signed fourth power,
Jensen bounds the result by the same mixture with each set separately
added to the mask contribution. Each set has at most four independent
projected coordinates, so the standard single-projection estimate
of [the shared opening](../shortspan/openings.md#why-four-columns-work) suffices. This reasoning uses the pass
inequality before the full fourth power and before Jensen. No
independence between the 32 sets is needed.

For each of the four moments use the independent scalar digit
absolute moment bounds (absolute value after expectation)
2·99·42.5/q, 378.25+2·99·42.5²/q, 5151+2·99·42.5³/q and
331263.0625+2·99·42.5⁴/q. Convolve up to four copies, multiply
by 56^r and add 9·(224·1200)^r/q^4. Upper bounds in orders 1..4
are .001, 4·56²·380, 4·56³·5154 and
56⁴(4·331600+36·380²). Insert these in the opening expansion
of [the signed moments](../fiveactive/moments.md), with the signed first-moment refinement below.
The full signed deterministic cap there remains 51,000.

For the [27-column support](README.md), blocks 12 and 13 have
many all-zero S1 rows, hence at least one zero packed entry. The
argument applies to either block regardless of E0. This covers in
particular an E0-only block 13 and an interval crossing
the boundary between rows 31 and 32.

## Using the sign of the third opening moment

Pad each short set to four with independent artificial uniformly
distributed balanced digits. They contribute independent centered
squares with mean zero, so Jensen over them preserves the previous
upper bound. Every resulting conditional third moment lies between
4·56³·5150 and 4·56³·5154. To see this, the errors of the first
three scalar moments around 0, 378.25 and 5151 are below
.000002, .000084 and .00354 before the projection error. In the
four-variable cube there are four diagonal terms, 36 terms with
one repeated index and 24 terms with three distinct indices. The
last 60 terms have combined absolute value below .028. Include the
same Fourier error as above after multiplying by 56³. All four
coordinates use their own weight 56 even after padding.

Write M=4·56³·5154 and H=4·56³·4. For the averaged signed mask
variable X+Y use the first signed estimate S₁ from
[the signed moments](../fiveactive/moments.md) on the constant coefficient M and the first
absolute bound F₁ on the error. Thus the cubic opening term costs at
most 4 M S₁ + 4 H F₁ on each prefix event. All other opening terms
retain their preceding bounds. The linear opening term uses the
absolute fourth-moment envelope to bound the absolute third power
of X+Y. For the ordinary opening columns the independent third
moment is below 4,300,000 in magnitude, including the projection
error, by direct convolution in [controls.py](controls.py).
