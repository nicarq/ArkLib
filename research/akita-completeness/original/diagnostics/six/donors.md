# Low energy over all 128 rotations and middle frequencies through 48

Fix **any** request. Use the 109 image products and groups of [10](10.md)
with the [marginal comparison](../../universal/marginal.md). Ignore
identically zero products. Outside reached mass **below 2⁻¹⁵⁵** at L2,
at most three cells per group fail the following simultaneous tests.
This is a separate exception count from 10, with its own constants.
The argument needs no joint uniformity of different products.
[donors.py](donors.py) checks the arithmetic.

Call a source c covered if at least one passing cell occurs in it.
The tests refer to a single cell and its own fresh L2 mask. They imply
the following for the full raw vector Y at source c with all 30 fresh
masks. Use the actual colex distribution and all signs before checking
the range. For ℓ(y)=(y+8) mod 16 − 8 put

    g(y) = ℓ(y)² − 21.5 − .5(−1)^y
    G = ∑ᵢ wᵢ g(Yᵢ)/224.

Then |E G| ≤ .0084 and **E G² < 3.7**. In particular the packed low
energy is at most 224(22+G) on passage. At every site and for
Dₐ(y) = cos(πay/128), also

    |E D₅(Yᵢ)| ≤ .045,    |E Dₐ(Yᵢ)| ≤ .018   for a=6,…,48.

No conditioning on passing, on the other digits or on another source is
allowed here. The bounds apply at each qualifying earlier history with
its own offsets, including rank-deficient histories.

## Single-site test

Write x for the cell's 128 logical digits, P for [pack](../../StockSource.lean)
and mᵢ for a fresh signed mask rotated with wrap and reversal so the
contribution to site i is ⟨mᵢ,Px⟩. Use the grid of independent uniform
logical digits to count failing cells. As in [10](10.md), require each
nonconstant Fourier coefficient modulo 16 at each site to have magnitude
≤1/5000 except parity, where the limit is 1/25. Markov on the squared
modulus, then union over rotations and frequencies, costs `_single()`.

In the normalized Fourier series of g, the constant and parity vanish.
The other coefficients have absolute values 1/(2 sin²(πk/16)), with
sum 42. Indeed the cyclic second difference of the low square is 2
except at residue 8 where it is −30. All its nonconstant coefficients
align at residue 8. The parity means of g² are 420 and 336.
Its nonparity coefficients are bounded by its mean 378. Thus the
absolute mean of g is at most 42/5000, and the diagonal second moment
is at most 378+42/25+14·378/5000. Any translations contributed by the
other 29 mask rows preserve these bounds.

## Two rotations of the very same mask

For i ≠ j and k,l outside {0,8} let A be the conditional mean over this
one mask of

    exp(2πi ⟨k mᵢ + l mⱼ, Px⟩/16).

The grid mean of |A|² is the probability that the transposed packed map
annihilates the corresponding combination of **differences of two
independent masks**, modulo 16. Divide k,l and the modulus by their
common power of two. The remaining modulus is at least four. Since
2(Pᵀ)⁻¹ is integral, the combination before Pᵀ must be even. If one
multiplier is odd and one even, the supports coincide. If both are odd,
their symmetric difference is invariant under cyclic shift by j−i.
Wrap signs disappear modulo two. This necessary condition holds in both
cases and is independent of all the other cells.

Let t = 128/gcd(128,j−i). The symmetric difference is a union of cycles
of size t. If it has size 2d, there are at most

    binom(128/t,2d/t) binom(2d,d) binom(128−2d,31−d)

ordered support pairs, zero unless t divides 2d. This counts all
supports in the numerator. Divide their sum by 2¹⁹⁶ for the actual
colex ranks. Denote the result by pₜ.

The second test requires the sum over ordered i ≠ j and k,l of

    wᵢwⱼ |ĝ(k) ĝ(l) A| / 224²

to be at most 1/2. By the triangle inequality in grid L² its norm
is at most 42² times the weighted sum of √pₜ over i ≠ j. Squared
Markov gives `_off_diagonal()`. Importantly only one displacement has
t=2. Charging its count on every displacement loses most of the bound.
Conditional on the other mask rows, the extra phases have modulus one.
The test therefore controls the entire off-diagonal contribution to
E G². Adding the diagonal times 416/224² proves the claim.

## Middle test

For each a=5,…,48 let C(v)=|cos(πav/128)|. Conditional on support, sign
averaging gives a product of these factors. Enlarge the nonnegative
sum to all supports and apply elementary symmetric averaging. At every
rotation the magnitude is at most

    binom(128,31) 2⁻⁹⁸ (∑ᵢ C((Px)ᵢ)/128)³¹.

Require the average inside parentheses to be at most the rational
cutoff found by `_middle(a)`. To count exceptions use exponential
Markov on the grid sum. It splits into 32 independent singles C(v)
and 48 independent pairs C(v+w)+C(v−w). The checker uses upper cosine
and exponential endpoints throughout. Other mask rows contribute
factors of magnitude at most one.

## Earlier measure

Sum the three failure probabilities for one grid cell to get p.
Distinct logical cells of one group are independent on the grid,
including the eight-cell groups where they use different planes of
the same 128 field words. Union over four failures. Dominate each group
separately by the field density before summing. With q=2³²−99 the cost is

    2⁻³²⁰ + (2³²/q)²⁰⁴⁸ (109 binom(128,4) + 128 binom(8,4)) p⁴ < 2⁻¹⁵⁵.

The first returned root mask is independent of the setup. These image
tests are determined before L1 selection, so later reach indicators can
only decrease the exceptional mass. A source with no such cell, including
one touched only by zero products, needs separate pricing. Product 109
is unused. No estimate here implies that every source is covered.
