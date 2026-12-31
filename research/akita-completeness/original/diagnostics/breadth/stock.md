# Which small methods survive the original dimension?

These checks use the original [L3 response](../../StockSource.lean) and
[mask law](../../StockSampler.lean) at the two earlier fold outputs in
[the six-site calculation](../six/integration.md). The benchmark's
coordinates and cutoffs are not used here. The two saved X₃ arrays
are reached examples, with no claim about their mass. Fixing just the
support ranks leaves 372 independent signs, each used at all
65,536 physical sites. The actual passing interval is [−528,495].
At h=3, [bits, laterMask and masks](../../StockSampler.lean) use
12 independent 129-bit words with no filtering. Each rank is uniform
on [0,2⁹⁸), a strict subset of the C(128,31) support ranks. The
remaining 31 independent sign bits are independent of the rank.
Filtering from h=4 onward is unchanged.

## Every support, including degenerate cases

The following are written bounds with integer checks in [stock.py](stock.py).
They concern a method of certifying acceptance.

| Object fitting inside the passing set | First X₃ | Dense X₃ |
| --- | ---: | ---: |
| Largest possible number of free coordinates of a face, upper bound | 137 | 127 |
| Largest dimension of an affine family of bits, upper bound | 259 | 248 |

For a face, fix some signs and allow all assignments of the others.
At each site let m be the sum of the absolute coefficients of the free
signs. The extreme values of their contribution are ±m. With a common
fixed offset these two possibilities must fit in an interval of width
1023, so m≤511.

For the second row, allow **any** dependent completion for each
assignment on a subset of sign coordinates. If the absolute coefficient
sum on the remaining positions is d, we can align the first subset
positively at any one site, so m−d≤495. Every affine family of dimension
r over the binary field has r coordinates of full projection by pivoting.
This argument also covers arbitrary functions of r free bits when those
r signs are retained. It limits the projection dimension. A general set
need not have cardinality two raised to that dimension.

For each physical column j sum the constraints over 128 rotations.
Each tap of block b contributes exactly the same absolute mass
T[b,j] of its whole cell, regardless of tap position and wrap sign.
Choose nonnegative integer column weights w. There are 31 copies of
each value v[b]=∑ⱼ w[j]T[b,j]. Sort all 372 values in increasing order.
If r positions can be varied, the sum S of the cheapest r satisfies

    S ≤ 511 · 128 ∑ⱼ w[j]                     for a face
    2S ≤ 495 · 128 ∑ⱼ w[j] + 31 ∑ᵦ v[b]      for a full projection.

The saved sparse weights certify the table for **all support draws**
without a union over supports. I found them by relaxing the free counts
per block to [0,31] and maximizing their sum with these inequalities
for individual columns. Verification needs only integer dot products
and sorting. [Slabs.lean](Slabs.lean) checks the two interval arguments
and the weighted projection algebra. Its proof of the latter uses the
tighter positive endpoint, improving the preliminary counts of 111 and
123 dependent positions to 113 and 124.

A union of N such faces has mass at most N·2⁻²³⁵ or N·2⁻²⁴⁵ respectively.
For affine families the corresponding exponents are 113 and 124.
Even with support-specific choices this rules out a short explicit list
of accepting faces or affine families as a certificate of 1/40 admission
on these histories. It puts no upper bound on admission itself. A method
that counts a large union implicitly is still possible.

## A fixed support

Use the first 12 independent 129-bit words from Random(15491), ignoring
their sign bits for the following calculations. These are checks of
one admissible support tuple per history.

| Check | First | Dense |
| --- | ---: | ---: |
| Independent tap vectors detected on 512 sites | 372 | 187 |
| Largest sign count at a single site | 346 | 296 |
| Expected count of violations, lower bound | .073615288 | 7.247037125 |
| Expected count of violations, upper bound | .073615364 | 7.247037171 |
| Union charge after deleting identical columns | .073615364 | 4.976486049 |
| Charge conditioning on common blocks | .073615364 | 4.517277160 |
| Charge from recursive sign conditioning | .073615296 | 2.401237009 |

The first row uses exact elimination modulo the checked prime 65521.
The site projection is coordinate zero in every physical column.
Independence there implies independence over the integers before
projection. In the first case an exact partial-sum dictionary like d01
cannot merge any two distinct assignments on the same subset. On the
second, the detected rank is a lower bound. Even at that rank a full
image table needs at least 2¹⁸⁷ entries. Neither conclusion applies
to a cache of inequivalent residual inequalities after pruning.

The [integer checker](overlap.cpp) computes conditional probabilities
without enumerating all sign strings. For each rotation separately:

1. Remove identical full columns. Split off the rows common to all
   remaining columns. They supply the same shift B. For each column,
   conditional on B the residual has independent scalar sign terms
   with magnitudes a. The law is that of twice a random subset sum
   minus ∑a. Halve and add shifted histograms, rounding down in units
   of 2⁻⁵⁴. Missing mass gets cost one for an upper bound or zero
   for a lower bound. The passing interval uses cumulative counts
   through 495−B minus cumulative counts through −529−B.
2. Compare the unmerged sum, the distinct column sum, and the latter
   capped at one **conditional on B**. No residual independence across
   columns is assumed.
3. Also build a tree at the sign level. Expose all coefficients common
   within the current group. Split the remaining inequalities on one
   coefficient, preferring a split with many equal nonzero entries.
   Conditional on the accumulated shift, add child upper bounds and
   cap at one. Average this table backwards over the common signs,
   rounding each halving upward. Signs used in multiple branches have
   the same original law. Each child conditions only on its ancestors.
   Wrap signs are common at a fixed rotation and can be absorbed by
   sign reversal. [Slabs.common](Slabs.lean) checks this conditional union
   step. Sum over rotations last.

The integral bounds use 64-bit histogram counts and 128-bit products.
At most 65536 terms of size 2¹⁰⁸ are summed. Final rounding first reduces
the denominator to 2⁴⁹, then to 10⁹, in the stated direction.
Zero and constant arrays are independently checked against exact
binomial counts. All reported union charges above one are vacuous as
probability bounds. They measure loss on the way to the bound.

## Fresh supports and signs, descriptive only

In 256 draws with the same seed, the first replay had 237 passes,
21 violations and 2 unordered pairs of violations within draws. The dense
replay had 219 passes, 438 violations and 13317 such pairs. One dense
draw had 119 violations. This sample averages supports as well as signs.
It has a different scope from the conditional table above. It cannot
certify admission or the rare history probability.

With the [environment](README.md) active, run `python3 -I -B stock.py` to rebuild both witnesses.
Supplying a directory containing the two hashed fixtures at
`0/third.i8` and `1/third.i8` skips fixture generation.

## Additional split controls

I also tried three deterministic split heuristics in a scratch build.
They change only the partition, at every internal node on the dense
fixture. Here is the complete substitution for the loop filling
`buckets` in [overlap.cpp](overlap.cpp) for reproduction. In three
separate builds replace `DISTANCE` by the indicated expression.
Compile through [stock.py](stock.py) in a temporary copy of this
directory, using only the dense case and reading the last output
integer before the fixed-output assertion. No row in the 220 ledger
counts these tuning runs.

```cpp
auto distance = [&](const Form* a, const Form* b) {
    int value = 0;
    for (int j : next) {
        int x = (*a)[j], y = (*b)[j];
        if (x != y) value += DISTANCE;
    }
    return value;
};
auto farthest = [&](const Form* a) {
    int top = 0;
    auto result = a;
    for (auto row : rows) {
        int d = distance(row,a);
        if (d > top) {
            result = row;
            top = d;
        }
    }
    return result;
};
auto a = farthest(rows.front());
auto b = farthest(a);
for (auto row : rows) buckets[distance(row,a)<distance(row,b)].push_back(row);
```

| Distance term when coefficients differ | Rotation sum |
| --- | ---: |
| `x*x+y*y` | 2.448821069 |
| `(x-y)*(x-y)` | 2.525606835 |
| `std::abs(x-y)` | 2.556255349 |

With two unequal rows either rule gives the same two singletons.
These sums remain vacuous and do not establish a floor for all
possible partitions.
