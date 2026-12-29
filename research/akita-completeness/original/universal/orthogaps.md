# A low-plane tail with missing native packets

Use ortholow.md on the same original fresh submeasure, fixed input and ordinary query, with a passing root proposal fixed before setup. Only the number N of active native blocks is constrained. The support within every block and the native rank can be arbitrary. In particular these estimates require no active prescribed row among t<65.

The table gives an upper bound on P(D′−9632), the admissible middle limit R when B≤.370 in universal/spectralbase.md, and the failure price on the low part in units of 2⁻¹³⁶. Use a single line. No cost is included here for a failure of B or R.

| N at least | Exponent | d | R | Failure below |
|---:|---:|---:|---:|---:|
| 948 | 139 | .396463 | 728 | .1252 |
| 948 | 138 | .390268 | 752 | .2503 |
| 960 | 141 | .397888 | 722 | .0313 |
| 969 | 142 | .400246 | 713 | .0157 |
| 984 | 144 | .399429 | 716 | .0040 |
| 984 | 143 | .393526 | 739 | .0079 |
| 1008 | 146 | .399619 | 715 | .0010 |
| 1024 | 146 | .393304 | 740 | .0010 |
| 1024 | 143 | .376702 | 806 | .0079 |
| 1024 | 140 | .360919 | 870 | .0626 |
| 1024 | 138 | .350854 | 911 | .2503 |

## Unequal powers on the earlier masks

Use the 27 parts, four low rows per part, and the common good leaves of ortholow.md. A low row refers to w consecutive X₁ columns. Among all the 48−4w L1 mask rows having those slots in one native product, each possible starting slot u=0,…,11−w occurs four times. The number of top digit planes in the 8w aligned planes of this product is

    t = floor(((8u mod 11)+8w)/11).

For any even m≥8 the one-lane argument of universal/spacedlow.md bounds the integrated m-th power on that active row at order 16 or 8 by

    2^(16t) max(lazy(m/2),P_m(256))

before density. Indeed in the chosen stride lane there are 16 top digits per top plane. The individual bound at order 4 is at most 2⁻¹²¹ using P₈(128). The remaining orders still cost one.

For a proposed bit count b assign to each available row the reciprocal of the first even m from 8 through 58 for which the displayed bound is at most 2⁻ᵇ, using the downward-rounded exponent of the maximum. If there is none assign zero. When these reciprocals sum to at least one, choose nonnegative λᵢ below or equal to the assigned reciprocals, summing to one. Drop the zero-weight factors. At fixed setup, the product of the absolute L1 characteristics is bounded by

    ∏ᵢ (|φᵢ|^(1/λᵢ))^λᵢ ≤ Σᵢ λᵢ |φᵢ|^mᵢ.

This gives 2⁻ᵇ uniformly for the earlier high orders. Each summand still uses only one active T₀ product and the chosen late product. For an upper bound u on how many of the rows are unavailable, delete the u smallest top counts as these have the largest reciprocal budgets. This is score(w,u).

## Unequal prices on the four L2 masks

For a chosen r=2,3,4 keep the r low rows with the fewest missing sources. Keep only choices with individual bᵢ≥64. After the arithmetic-geometric mean on the l late products there is one late absolute characteristic to power l. With the good and L1 passage indicators call this nonnegative factor F. At fixed output frequency let gᵢ be the absolute L2 characteristic on low row i. Hölder gives

    E F ∏ᵢ gᵢ ≤ ∏ᵢ (E F gᵢʳ)^(1/r).

For odd r bound its individual expectation by the geometric mean at r−1 and r+1, keeping F in both. On each resulting even order z the proof of blocklow gives the common late price Lₗ(j) times the individual raw price

    min(1, 2^(−bᵢ) + 2⁻¹²¹ P_z(j−256) + P_z(j−128)).

The density is still common. Indeed L1 passage is dropped on the nonnegative individual powers, after the Hölder step. The late power is independent of the L1 masks at fixed setup. The same single pair comparison is used in each summand of the L1 estimate. No independent law across low rows or across different late products is assumed.

For j<385 use the common upper raw price with b=64 and z=2. At j≥385 put

    pᵢ(z)=2^(−bᵢ)+2⁻¹²¹ P_z(129)+P_z(257).

Let dᵢ be the integer floor of −log₂(pᵢ(r−r%2)pᵢ(r+r%2)). Then a valid raw price for these frequencies is 2^(−e), with e the floor of Σᵢ dᵢ/(2r). Select the largest e over eligible r. All choices depend only on the input layout. Use at least two late products for the parity bins and the extra binary counts. These steps leave the rest of ortholow unchanged.

## Counting missing packets

Fix a bound M for 1024−N. A late row is lost if none of its wholly contained packets is active. Each such row requires at least 22 inactive packets except row 65 which requires 11. The charged sets are disjoint, so at h lost rows there are at most

    m=M−max(0,22h−11)

inactive packets outside them. The table uses M≤76, hence h≤3. The original number of late products is at least five in every cohort, leaving at least two.

For each of the four low rows in a part, at most one candidate can belong to the packet set of a particular lost late row. Thus charge h missing candidates on each low row. Write y for the total occurrences in this part of the remaining inactive packets. Each packet occurs at most once per part. Enumerate every nondecreasing quadruple of nonnegative integers summing to y. Add h to each entry to get upper counts of missing candidates on corresponding low rows. For each quadruple compute the best e above, then take the least of those bounds. The checker requires e≥64 on every used case. The reduced characteristic prices are nonincreasing across the bins.

The checker prices each resulting part by the polynomial method of ortholow. For speed the contributions before j=385 and from j=385 onwards are computed separately, with 2^(−e) taken outside the latter. The four trial values of e in profiles() propose polynomials only. For each actual e the exact evaluation of the chosen polynomial and positivity at its own threshold are checked. This gives a bound fᵢ(l,y) on Wᵢ/4 for part i at surviving late count l.

Choose nonnegative integer weights v₁,v₂,v₃ according to part width. Let A be the largest total weight of all parts whose candidate lists contain one given packet. This is computed on the fixed layout alone. Thus Σᵢ v_{wᵢ} yᵢ ≤ A m. For any nonnegative integer rate λ the sum of the required thresholds is at most

    λ A m + Σᵢ max_{0≤y≤m} (fᵢ(lᵢ,y)−λ v_{wᵢ} y).

When consecutive y give the same e, only the first one is needed. The dynamic program maximizes the sum over the number of lost late products in each cohort, with total h. Within one cohort every part uses the same number of late products. The checker tries several fixed weight triples and searches for rates, using only the resulting valid upper bounds. For each h take the smallest of those bounds, then take the largest over h. Divide by 256·10⁹ as in ortholow.

Run orthogaps.py with universal on PYTHONPATH, after ortholow.py. By the tangent sum in ortholow, each line costs at most 1.001·2^(−bits)+2⁻³⁰⁰⁰⁰. The script prints the separate upward bounds on P for h=0,1,… in millionths, the largest usable R for the rounded maximum and the upper cost in ten-thousandths of 2⁻¹³⁶.
