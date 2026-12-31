# A realized middle bound from several active rows

For every input with **at least 2477 active native columns and 933
active native blocks**, the reached probability that the middle
square averages at least 42 over all 1024 raw response cells is
**below 2⁻¹⁴**. The probability that even one of the eight groups
averages at least 42 is below 2⁻¹¹. These are bounds for the returned
L2 mask at any rank. The setup readings may be dependent. Use
[the middle square and weights](d.md), charging zero on stops.

The table gives the cost of reaching a mean of at least s on a
specified group with m full products. A product must qualify by
[the marginal comparison](../../universal/marginal.md) before
reading the setup. For an arbitrary input include the indicator
of such coverage. Where all groups qualify, the same table applies
to the overall mean.

| m | Thresholds s | Corresponding upper bounds |
| ---: | --- | --- |
| 2 | 46, 50, 54 | 2⁻⁴, 2⁻¹⁶, 2⁻³⁷ |
| 4 | 40, 44 | 2⁻², 2⁻⁷ |
| 6 | 38, 42 | 2⁻³, 2⁻⁹ |
| 8 | 38, 42, 46, 50 | 2⁻⁷, 2⁻¹⁴, 2⁻²², 2⁻³² |

## Counting full products

Count active columns and blocks as in [the coverage test](e.md).
Each line gives sufficient counts for the stated number of full
products in **each** group. Add the two guarantees.

| Guaranteed products | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Active columns | 2267 | 2309 | 2351 | 2393 | 2435 | 2477 | 2519 |
| Active blocks | 909 | 933 | 956 | 979 | 1002 | | |

Under [foldParts](../../StockFold.lean), assign column j to row
t if all six slots starting at 6j lie in that row of width 256.
There are 42 assigned columns per row t below 60. Pick one active
column per occupied row. By [root injectivity](../routes/paired.md#obtaining-one-active-group)
the reached cost for any of these at most 60 responses to vanish
is at most 60·2⁻¹²⁸/(1−.0032792826). Otherwise these fixed rows
supply full products. Assign each block b to the row containing
the majority of its eleven slots starting at 16768+11b. Keep rows
65 through 108. Each assigned active block contributes at least
six slots, so the row has a full comparison outside the marginal
exceptions. The total cost of these exceptional leaves is below
2⁻³²⁰. To miss the k-th product in one group, all but k−1 rows
there must lack assigned activity. Minimize the required inactive
count by leaving the largest k−1 rows occupied.

A weaker activity test suffices if **all eight means** must reach
the threshold together. At least 377 active columns or 205 active
blocks force nine occupied rows since at most 40 columns and 12
blocks were left unassigned and each row holds at most 42 columns
or 24 blocks. Pick a group with at least two such rows before
reading setup. Thus the cost at threshold 54 falls from
[2⁻²](d.md) to **2⁻³⁷** on these requests.

## The same grid with m fresh masks

Fix the returned root mask. Split each qualified group into two
64-cell segments so that a given product uses one mask throughout
a segment, including in the wrapping group. Within each segment
the m products use distinct [L2 masks](../../StockSampler.lean).
Use nonnegative coefficients for

    K(z) = Σₕ aₕ cos(2πhz/256),
    β = min_z [K(z+128) + u(s−M(z))],   u ≥ 0.

Test the exponential of 128 times the site mean of K(Y+128)
on the fresh raw response Y. If the middle mean reaches s this
test is at least exp(128β). By convexity the group or overall
test costs at most the average of the segment tests. This avoids
a union over the two halves.

Use [the replica comparison](../../universal/mask.md#a-replica-bound-for-realized-low-digits)
with separate full products. The exponential before translation
has nonnegative Fourier coefficients by the power series. On each
frequency take absolute values, dropping the shift and all other
rows. At fixed earlier data the remaining factors are the moduli
of the m row characteristics by independence of the fresh masks.
Bound their product by the average of their m-th powers. Each
characteristic is real by sign symmetry, and m is even. Drop L1
passage on these nonnegative terms. The full digit grid costs
(2³²/q)²⁰⁴⁸ for each marginal, hence the same factor for their
average. Inverting the series now gives the untranslated test
on one packed grid acted on by the sum of m independent masks.

Let W be the squared norm of that mask sum. The [half-turn
calculation](d.md#the-two-site-exponential-moment) applies verbatim
with the per-digit coefficient bound 2m(h+k) in place of 4(h+k).
Indeed each summed tap has magnitude at most m. With the same
spectrum c and digit rates r as there, set

    B(v) = Σₕ,ₖ cₕ cₖ exp(−r_{2m(h+k)} v(h²+k²)).
    F(W) = [B(W) B(2W)³]¹⁶.

Thus the grid cost at fixed masks is at most F(W). This function
is a nonnegative linear combination of exp(−tW) for t ≥ 0.

## A one-dimensional law for the mask comparison

For m = 2 use [the overlap count](d.md). For larger m, extend the
support choices to all 31-subsets of the first 127 sites. The
original prefix lies there, so pay (choose(127,31)/2⁹⁸)ᵐ.

For a Laplace term take independent normal angles θⱼ of variance
2t and mean zero. Their characteristic function represents
exp(−tW) as the mean character of the summed taps. After averaging
signs, bound each cosine by xⱼ = |cos θⱼ|. Put p = 31/127.
For one uniform support S,

    E ∏_{j∈S} xⱼ ≤ ∏ⱼ (1−p+p xⱼ).

Indeed expand the product of xⱼ+(1−xⱼ)1[j absent]. Any prescribed
k sites are absent with probability at most (1−p)ᵏ by successive
sampling. Raise to power m and integrate the independent angles.

For one angle expand the m-th power by a binomial J with parameters
m,p. If J is even take L = J. If odd take L = J±1 equiprobably,
using xᴶ ≤ (xᴶ⁻¹+xᴶ⁺¹)/2. Now xᴸ = cosᴸ θ and its integral equals
the Laplace transform at t of (L−2I)² with I binomial of parameters
L,1/2. Consequently the sum of 127 independent copies of this
square upper bounds the expectation of F by substitution, including
the support factor above. The comparison is for Laplace mixtures
only. It gives no pointwise ordering of the true mask norms.

Run `python3 -I -B g.py`. The [checker](g.py) takes aₕ in
ten-thousandths and u in millionths, uses outward intervals from
[d.py](d.py), and rounds the comparison probabilities up in units
of 10⁻⁷². Capping the sum at 50m increases F. The checker includes
the density, exp(−128β), [first passage](../../OutputLaw.lean)
at cost 1/(1−.0047198061) by [second_admission](../../EarlyAdmission.lean),
and the two exceptions above.

The search on [moments of functions of independent variables](https://arxiv.org/abs/math/0503651)
concerned an independence assumption unavailable across setup
readings. No external probability bound enters this calculation.
The estimate controls the [exhaustion](../../Challenge.lean) and
[cap-40 bill](../../RetainedBudget.lean) restricted to these events.
Sparse requests may have only one full product. Even complete
coverage leaves the [joint orientation event](../routes/interface.md)
and the different physical column assignments open.
