# Cross-check on 1,756 passing histories

I ran the 110 fixed-matrix candidates a01–e22 on **all** the passing
L2 histories of the second [benchmark](design.md). [transfer.tsv](transfer.tsv)
counts overstatements of admission, exact matches and claims of at least
seven successes out of 256. The final column sums (256−40m)₊ using the
method's lower count m. Divide by 524288 for the fresh charge. There are
1,349 histories above the cutoff. A false positive below the cutoff can
make the charge look better. I excluded every method with any overstatement.

| Information used | Candidate | Charge numerator | Histories certified above cutoff |
| --- | --- | ---: | ---: |
| Exact event | b14, b17, d01–d22 | 60952 | 1349 |
| Conflicting flips | a08 | 64128 | 1313 |
| Sign law | e09 | 75480 | 1286 |
| Nonexact overlaps | b18 | 232352 | 814 |
| Analytic tail | c10 | 313856 | 530 |

The three failed shortcuts b12, e21 and e22 overstate the true passing
count on 836, 815 and 482 histories, respectively. The first two even
appear to beat truth on total charge. On some of these additional
histories fitting an unrestricted polynomial by linear programming in
c failed. I retried with coefficient bounds and evaluated the worst
rational deficit over the entire grid in either case. Solver success
never establishes a bound by itself.

## Why the leading construction fails to scale

Use either X₃ in the [stock comparison](stock.md). Fix any admissible
support. In a08 an independent flip set contains at most one harmful
increment per orientation at every site. A nonzero coefficient is
harmful in exactly one orientation. There can therefore be at most two
selected nonzero coefficients per site.

Let N[b,j] count nonzero entries of cell (b,j). Summing the preceding
limit over rotations of physical column j costs 256. Each selected flip
of block b contributes exactly N[b,j], by permutation. For nonnegative
column weights w the cheapest k+1 entries of the list of 31 copies
of each (Nw)[b] already exceed 256∑w at k=2 and k=4 respectively.
The integer checks, including the weights, are in
[stock.py](stock.py) under `_anchors`. Thus **each anchor** covers at
most ∑ᵢ₌₀ᵏ C(372,i), namely 69,379 or 793,695,884 signs. These fractions
are smaller than 2⁻³⁵⁵ and 2⁻³⁴². This rules out short lists even when
both the list and its ordering adapt to the support.

There is a more general obstruction for a01, a02, a03, a08 and any
family closed under taking subsets of flips about an anchor. For each
admitted flip set F, all subsets of F give an admitted face. Apply the
width bound of [stock.md](stock.md) with its face weights w. Write

    c[b] = floor(32 · (Tw)[b] / (128 ∑w)).

Then ∑ᵢ∈F c[bᵢ] ≤ 511·32. About a fixed anchor a uniform target has
independent fair flips. For 0 < r < 1, Markov on r raised to the
random sum bounds the covered fraction by

    r^(−511·32) ∏ᵦ ((1+r^c[b])/2)^31.

For r=995/1000 and 994/1000 the respective bounds are strictly below
2⁻³² and 2⁻⁴⁸ by rational arithmetic. All these bounds use the actual
shared signs and need no rank hypothesis. Cancellations requiring
several simultaneous flips are outside the downward-closed argument.

These are limits on specific certificates for two outputs over all
supports. They neither upper-bound actual admission nor estimate how
often those outputs arise. A proof can ignore a class of histories
if it pays for their earlier mass. No unrestricted hypothesis is
discharged here.

## Reproduction

Run in this directory with the environment in [README.md](README.md).

```sh
{
    printf 'id\toverstates\texact\tat_least_seven\tcharge_numerator\n'
    for t in a b c d e; do python3 -B transfer.py "$t" || exit 1; done
} > /tmp/transfer.tsv
diff -u transfer.tsv /tmp/transfer.tsv
```
