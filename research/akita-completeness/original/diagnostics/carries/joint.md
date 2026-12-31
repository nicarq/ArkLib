# The two carries under the same sign reversal

For every request and any rank, the reached mean number of standalone
response-half overflows is at most .420436548/(1−.0047198061).
Before L2 selection the bound improves from .475858661 to .420436548.
This is a written argument with integer checks.

Let G and D be the probabilities in the [two orientations](../routes/interface.md)
on a fresh L3 draw. Count previous stops as zero. The same calculation
with the new cost gives

    E G ≥ .30144,
    L3 exhaustion and the reached cap-40 bill ≤ .69857 + E D.

Thus E D ≤ .29143 would save one percent. D requires two violations
at distinct sites and its probability is open. Neither the L3
allocation nor a later hypothesis follows.

For the whole honest experiment, using [one free band](../routes/sparse.md)
with q = 4294967197 gives the stronger but still negligible bound

    exhaustion and reached bill ≤ 1 − q^(−1179688)/19.

The rank improvements there continue to apply. These estimates
preserve the full first-passing law and the later selection costs.

## One fresh L2 attempt

Fix all earlier data, including X₂. Write n for an upper bound
on its active rows. Use [the original layout](../../columns.md),
and the middle variables and estimates from [the half-turn proof](../routes/e.md).
Choose a middle cell uniformly from the two going to a given physical
column. Sample an index with probability wᵢ/224. Take the raw letters
y,z there and 64 positions away modulo 128. Independently select
a high cell and an index by the same rule, and take the two raw
letters Y,Z at that half-turn pair. The four letters are functions
of **one** L2 mask tuple. The selected middle and high cells need
not come from the same raw column.

Use the periodic middle digit m and the extended magnitude

    H(Y) = min(8, |floor((Y+136)/256)|).

On passage the latter is the absolute high digit. For x ≥ 0 the
two magnitudes H(x), H(−x) increase to j at 256j−136 and 256j−119
respectively for j = 1,…,8. These are the 16 breakpoints in
[joint.py](joint.py). Outside passage extend the magnitudes and
drop the pass indicator only on the positive majorant.

Let F be the convex [guide](../routes/e.py) for the chosen direct
table and offset. Bound the low energy by 28672. Jensen prices
the actual response cells, including the fresh pass indicator,
by the unrestricted expectation of

    F(m(y)² + m(z)² + H(Y)² + H(Z)²).

Indeed multiplying the mean argument by 224 recovers the middle
and high energies on passage. Pair each mask with its simultaneous
sign reversal. For each letter we know both possible squares.
The average of the two F values is largest with all larger squares
on the same side. This follows by moving the two arguments apart
at fixed sum. For the middle pair choose absolute residues in
0,…,128. For high letters choose their two breakpoint indices.
Use the smaller raw magnitude at each breakpoint to lower bound
the nonnegative increasing charges below. These operations account
for the unequal carry thresholds. They relax relative orientations
but assume no independent rotations or independent extremes.

## A joint exponential estimate for high letters

For nonnegative s,t define

    J = ((cosh(sY) cosh(tZ) + cosh(tY) cosh(sZ))/2 − 1)/(exp(B)−1).

For s = 0 use B = 56 n · .246 (cosh(16t)−1), as in the
[high-site estimate](../direct_baseline.md). Otherwise take

    B = (21/160) n · 14336 · (s²+t²).

In either case E J ≤ 1. For the second bound, expand each product
into the half-sum of coshes of the two signed linear combinations.
The two complete tap vectors are orthogonal by negacyclic half turn
and have equal squared norm at most n·14336. Apply
[support_transform](../../Prefix.lean) separately to the independent
rows with [the colex inclusion bound](../../l3/shape.md#the-truncated-support).
The signs within each chosen support are fresh. Multiplying the
exponential bounds gives exp(B) even at rank zero.

For the middle pair use the following eight quantities in order
with the notation M,T of [the earlier calculation](../routes/e.md).

    M₂−M₁, M₃−M₂, −M₃, M₄−M₃,
    T₁₁−M₁, −T₁₂, T₁₃−M₁, T₂₂−M₁.

All have expectation at most zero except entries 5, 7 and 8
which cost at most 1/56. They are unchanged by reversing either
letter. The checker takes a nonnegative combination and adds the
J charges, with s and t in ten-thousandths. It computes a sufficient
intercept for the pointwise majorization at every pair of middle
residues and every pair of high states, keeping the least charge
when costs coincide. All values use outward rounding. Numerical
linear programming suggested the coefficients and supplies no
hypothesis. Adding the moment costs proves the table in billionths.

| n | Table | Offset | Intercept | Fresh cost |
| ---: | ---: | ---: | ---: | ---: |
| 30 | 11 | 0 | 327401302 | 420436548 |
| 30 | 12 | 6200 | 791843869 | 965285002 |
| 17 | 11 | 0 | 295919910 | 339550216 |
| 17 | 11 | 224 | 306366515 | 351261272 |
| 17 | 11 | 14336 | 1976924727 | 2182299636 |
| 17 | 11 | 14560 | 2030305957 | 2242950470 |
| 17 | 11 | 28672 | 9887823697 | 10648811427 |

Run `python3 -I -B joint.py`. For n = 30 with offset 6200 the
first-passing cost is at most .969862566. This suffices when every
remaining column contribution is at most 6200. Such coverage is
not assumed. With n = 17 the [one-band counts](../routes/sparse.py)
give fresh rejection at most 1206700671/1280000000. Division by
1−.0047198061 gives less than 18/19. The one-band conclusion follows
by charging at most one elsewhere.

For G use the factor .961 for |R| ≥ 513 in the [orientation proof](../routes/interface.md)
and [the suffix mean](../routes/b.md). This gives

    (1 − .961 · .420436548/(1−.0047198061)) (1 − .4925614 − 3·2⁻¹⁴⁹)
      > .30144.

The L2 pass weight multiplies the first half's cost only.
The second factor retains the L2 reach probability and charges
early stops. At fixed X₃ the fresh L3 halves use independent rows.
No conditioning on the rank of a realized tape occurs.
