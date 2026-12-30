# Which middle-digit information changes the answer to the price test?

The [drift estimate](mask_drift.md) retains a common component of
the L₂ response. This test asks whether upper bounds on the varying
energy and much more detailed sums suffice for the remaining count
in [(45)](mask_bands.md). The obstruction below concerns a pointwise
maximization. The sufficient test following it holds at every rank.

## An exact limitation at stock values of the summaries

Use the original [rank-zero observation](residual.md) and the second
proposal from [the low-load replay](joint_load.md), with Random(69).
The following data are taken from that actual proposal.

* Retain the true opening, image energy and bit ceilings.
* At each of 1024 positions retain all 128 signed low and high
  response digits. Use the actual weighted raw squared norm at
  **each position** as an upper bound there.
* For each disjoint pair of positions 2p,2p+1 retain the exact
  sum of the two raw vectors before decomposition. This also
  fixes their middle digit sums, their means and every sum of
  whole pairs. The centered energy in each pair may only decrease.

Maximizing over admitted digit arrays with these constraints cannot
prove the direct price limit, even with the complete set of graph
choices. Here are exact values from [the checker](mask_middle.py).
The primary column is a lower bound using just response, opening
and bit allowance in H for the one-group, no selected image
comparison of [(18)](relations.md). The direct limit is 499200000000
and the primary saturation value is 512000000000.

| Array | Direct U | Primary lower bound | All ordered hits | Minimum enabled hits |
|---|---:|---:|---:|---:|
| Stock | 75208853047 | 120830564923 | 0 | 0 |
| Relaxed | 509391923255 | 680833008568 | 64364 | 59473 |

In the second row the raw norm decreases strictly in 1008 cells
and never increases. For fixed vector sum the pair's squared
difference equals twice the sum of squared norms minus the squared
norm of that sum. Apply this in the same weighted inner product.
Thus the centered upper bounds also hold. The minimum count uses
[the row algorithm](band_rows.md), matching a lower bound to a
graph checked on every one of the 1168 arguments.

The relaxed array has **no asserted realization by the common
masks**. The construction discards the convolution identities
after extracting the summaries. In particular the two rows are
not two possible continuations of a fixed full mask assignment.
No claim about coverage, prior mass on D or protocol failure follows.
This rules out a zero-cost price certificate from those summaries
at these values. Even the stock observation has very small prior
mass. A proof could still pay for such observations in aggregate.

### Constructing the second row

For one coordinate in a pair write the raw coefficients as
a+16x and b+16y. The fixed low and high digits determine a,b.
With s=x+y the extreme assignments use the two endpoints
max(−8,s−7), min(7,s+8), in either order. Start with the larger
absolute value on a chosen side at every coordinate. If a raw
budget fails, try interchanging the endpoints one coordinate at
a time. With p,q the raw square savings on the failing side and
the other side, keep p positive and sort by decreasing

    floor(10⁶ (10p + r q) / max(1, |x²−y²|)).

Use the first side if both fail. Stop on meeting both budgets or
return the actual pair if none of these choices works. Combine
the pair with its translate by 512, try both orientations at
r in {8,10,12,14,20}, and keep the largest direct price on the
two affected columns. This is a search for a witness. No optimality
of that search is required. The final checker re-evaluates all
constraints on the resulting integer array.

## A sufficient test with overlapping sums

On each consecutive group of four physical positions, at each
letter keep s=x+y, t=z+w for the four middle digits x,y,z,w.
Additionally bound y+z between a and b. On a passing history these
are linear raw sums with the exact low and high contributions
subtracted and division by 16. Write

    I(r) = [max(−8,r−7), min(7,r+8)].

The allowed y lie in I(s) intersected with [a−max I(t), b−min I(t)].
Interchange s,t for z. For either pair, bound each square and the
sum of the two squares by its maximum over the two endpoints of
the resulting interval. These are convex quadratics. Multiply by
the physical weights and sum across letters and the copy shifted
by 512. This gives bounds A,B on the two middle energies and C
on their sum. They refer to columns i=(6p+1) mod 512 and
j=(6p+4) mod 512 for the pair at 2p and 2p+1, p from 0 to 255.
These column pairs partition the 512 columns.

Let fᵢ(v) be the direct table charge at the original pre-mask offset
and response energy equal to the two low and two high energies
of column i plus v. A valid upper bound on the pair price is

    max_{integer 0 ≤ v ≤ A} fᵢ(v) + fⱼ(min(B,C−v)),

where the maximization covers the sum. This uses monotonicity
in the second argument. The second charge decreases weakly, so
test zero and the first integer at each change of the first price.
The integer table has a 50-unit step with a fixed offset.

If the sum of these bounds is at most the direct limit, the given
history cannot be in D. It therefore contributes zero to the
residual in [the drift estimate](mask_drift.md) without any
distributional or rank assumptions. This removes the need to
retain the individual middle digits for that test. It is an
upper bound on U. A poor value gives no lower bound on U.
The original passing predicate, earlier measure, (33), first
passing selection and L₄–L₆ accounting are unchanged.

## Which values of the extra sum are useful?

Partition z+y in [−16,14] by the leading bits of z+y+16, using
the resulting interval. For a comparison at the same number of
bits, use z+y modulo a power of two. Intersect that residue with
the sum interval I(s)+I(t), and use its first and last possible
values. Each calculation below uses the **stock** row. The size
of the table and rate of the actual protocol do not change.

| Bits per extra sum | Leading bits | Residue |
|---:|---:|---:|
| 0 | 746138311639 | 746138311639 |
| 1 | 644485467131 | 743811536357 |
| 2 | 537774175709 | 731383497080 |
| 3 | 437054502299 | 669542690792 |
| 4 | 374468514071 | 425399458880 |
| 5 | 341909740638 | 341909740638 |

Here three leading bits or four residue bits suffice. This
compares the two particular summaries and the displayed interval
bound. It does not prove a minimum amount of information for
arbitrary tests. In a separate test use the full extra sum for
some groups and no extra sum for the rest, combining each group
with its translate by 512. With the largest savings first, 69
of the 128 groups leave 500069359691 and 70 give 497201425502.
With the first 78 groups in physical order the result is
496575574222. The adaptive choice uses all the savings and makes
no claim of observing only 70 groups.

Run `python3 -B diagnostics/mask_middle.py` from original. The
script rebuilds the fixed trace in a temporary directory, checks
its digests, and enumerates all 256 two-letter and 65536 four-letter
strings for the interval bounds. The [Lean scope](MaskMiddleScope.lean.in)
checks the alternating difference, the two interval inclusions,
the square and sum-of-squares inequalities and the aggregate
monotone tariff implication. The actual pricing tables, layout
and witness arithmetic are external checks.

The experiment distinguishes loss from retaining only disjoint
sums from slack of a particular tariff bound. Even perfect tariff
optimization on the first set of summaries cannot remove the
relaxed row. For the remaining statistical estimate I would
prioritize the joint law of the sums in a four-position group,
retaining carries when coarse intervals are used. The middle
sums are still functions of the same proposal and earlier tape.
There is no bound here on how often the overlapping test fails,
and no field of Retained.Estimates is discharged.

The incremental verification after adding these checks found all
prepared local inputs unchanged, rebuilt OverflowLaw and EntropyLaw
and passed the frozen comparator controls with the target open.
The combined scope produced 114 dependency reports, using only
propext, Classical.choice and Quot.sound. The original-module sweep
covered 2854 declarations in 125 modules with no sorry or nonstandard
axiom dependencies.
