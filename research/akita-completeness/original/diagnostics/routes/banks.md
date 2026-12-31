# Which earlier facts remove the energy example?

For the [local example](j.md), the first raw L1 output polynomial has
all 128 coefficients in residue class 0 modulo 16 equal to −2184.
This follows from the three singleton digits −8 at every such site.
We can bound this event under the actual earlier folds by 2⁻¹⁸⁸.
But an example with **every L1 high digit zero** still saturates
the direct price if we omit the earlier equations. The decisive
extra information for both families comes from T₁.

## Actual L1 linear tests

Take any of the 256 L1 output polynomials and any of its 16 banks
of 128 raw coefficients at indices b+16i. Extend the bank Y with
Y(i+128) = −Y(i). For any odd a from 1 through 127 and any
0 ≤ s < 256 test the mean of Y(ai+s) over 0 ≤ i < 128.
The following are upper bounds on the probability of reaching L2
with **any** of these 2²⁶ tests exceeding or equalling the threshold.

| Threshold | All tests | Tilt |
| ---: | ---: | ---: |
| 1912 | 2⁻¹¹⁸ | .000823 |
| 2048 | 2⁻¹³⁹ | .000884 |
| 2184 | 2⁻¹⁶² | .000946 |

Fix the earlier history. The [L1 masks](../../StockSampler.lean)
rotate by multiples of 16 by [expanded](../../StockSource.lean).
For one input bank x in [−4,3] and a tap t, the coefficient of
its sign in the sum is H(t) = Σᵢ x(ai+s−t), extended as for Y.
The exponential moment in the bank is convex in x. Enlarge to
[−4,4] and maximize at vertices. Put t = au modulo 256.
As u increases the sum changes by ±8 since one term leaves the
window and its negative enters. It changes sign after 128 steps.
Each H is a multiple of eight. Its absolute values run over the
same multiset as at the 128 possible taps since a is odd.

For m = 1,…,64 at least 2m−1 of these absolute values are below
8m. Either all are smaller or a path from ≥8m to ≤−8m visits all
interior levels. Thus the sorted absolute values are bounded
coordinatewise by the sorted list |512−8i|. The colex average of
the product of coshes is largest when the largest factors are in
the earliest positions. Swap inverted positions, pairing supports
containing exactly one of them whenever both choices occur.
The prefix property leaves unmatched supports only on the earlier
side. All remaining factors are nonnegative.

[The checker](banks.py) sums the resulting moment M(t) by elementary
symmetric coefficients over the [colex cylinders](../../l3/certificate.py).
For threshold h apply exp(−128ht) M(t)¹¹⁰ to one fresh L1 draw.
Multiply by at most 1/(1−1.5·10⁻⁹) for [first passing](../../EarlyAdmission.lean).
The union bound gives the table. For the first bank at shift 128
and a = 1 alone, the cost at 2184 is below 2⁻¹⁸⁸.

## A different local family

Repeat the [joint price construction](j.md) with these choices.
In column c the plane for row r < 12 is (64r + ⌊c/16⌋) mod 3.
Use the odd type only in row 0 unless that plane is high, in which
case use row 1. Use the even type elsewhere. Leave every high
response cell unchanged at zero. Every raw L1 coefficient is now
in [−136,0], so every preceding test passes deterministically.

Reserve 31 columns below 192 with c mod 16 < 14 and odd row 0.
Leave the first unchanged. For each row r use one distinct remaining
reserved column and flip its first pair in that row, avoiding high
planes for r < 12. [The explicit choices](banks.py) give the same
diagonal of monomials on taking differences, so all 300 T₂ products
are jointly uniform on a fresh tape at every fixed choice.

In the 865 other columns with c mod 16 < 14, choose independent
fair bits as before on rows 0 through 28 except the four high
response cells. All other entries are at their initial settings.
There are three types of columns and 25 randomized cells in each.
No high plane of an eight-digit word is used. No padding changes.

At each rotation and type, the same hit calculation as in [j](j.md)
gives a combined cost 3·128·4¹¹⁷ B²⁵ < 2⁻¹⁴⁸ for fewer than 117
hits anywhere. With 117 kept bits the shifted binomial moment at
29/30 is below .622. The cost of middle energy below 4000·512
is below 2⁻¹⁴⁵ by the 865 independent columns. With the same image
bound and L2 first-passing rule the total exception remains below
2⁻¹⁴⁵ by exact addition before rounding. Thus for some fixed
locally valid X₂, the joint direct price is at least 1.00624 with
probability above 1−2⁻¹⁴⁵, even after imposing the L1 bank tests.

## What actually excludes both examples

Each construction puts a nonzero pivot change into X₂ row 16 at
a column below 64. This lies in T₁[4], which starts at cell
15808 + 4·128 = 16320. In both families every one of its 2048
words has all eight logical digits in {−8,0}. At least one is
nonzero. Its source belongs to the fixed root response, so
[T₁[4] is uniform or zero](../../universal/marginal.md) at each
returned root mask. The zero branch is impossible for this event.
Its reached mass is at most (256/q)²⁰⁴⁸ < 2⁻⁴⁷¹⁰⁴, without any
later conditioning. This excludes the entire two families together.

Run `python3 -I -B banks.py`. It also enumerates signed vertices
and all invertible strides on lengths 4, 6 and 8 as a check of
the ordered bound. These are written proofs and exact numerical
checks. No lower bound on actual rejection or proof of the L3
budget follows. The relevant next step is to use the T₁ law for
arbitrary inputs instead of excluding individual families.
