# Keep the continuation on the selected law

Run `python3 -B i.py` in this directory. The [reduced law](design.md)
charges L3 exhaustion plus a diagnostic continuation on selected successes.
Its exact mean rounds to 0.474522974. The retained comparison costs
0.535231120. Two credit sums per setup lower this ceiling to 0.500060315.
Adding the counts of histories by leaking admission size gives 0.494481557.
These last two tests require a retained total and information on leaked
histories. They keep the cap at 40.

## Where the savings come from

Write n = 256, D = n⁴⁰⁹⁶ and w(m) = (1 − (1 − m/n)⁴⁰⁹⁶)/m for m > 0.
Each successful mask has mass w(m) after selection from m passing masks.
At zero no mask passes. Each reached history retains mass w(m₂)/8 where
m₂ counts its setup's L2 successes. Failed L2 histories contribute zero.

Fix one reached history. Write A for the passing L3 set, m for its size,
c for the integer residue in [0,16] and s = ∑_A (16 − c) for its credit.
The selected total equals 1 − w(m)s/16. This includes exhaustion, even
when m = 0. The retained total replaces w by min(w,40/n), since the bill
charges all discarded mass. Thus any lower bound on

    ∑ g(m) s       with g(m) = max(0, w(m) − 40/n)

saves that much divided by 16 under the same earlier weights. The sum
here runs within a setup. The script stores D times w as integers, using
a zero placeholder only when the credit vanishes at m = 0. It compares
both totals at 12 decimal places with [exact.py](exact.py). All inequality
checks use integers before reporting rounded decimals.

* **i18** counts only passing zero residues for the savings. Each gives
  16 units of credit. This recovers little if few outcomes are free.
* **i19** uses S = ∑s and T = ∑ms over histories with positive g and m.
  For S > 0 interpolate g at T/S between adjacent integers. Multiply by S.
  This lower bound follows from convexity of the linear interpolant on
  the integers. Indeed w is the sum of (1 − m/n)ʲ/n for j = 0 through
  4095. Each term is convex and taking the positive part preserves
  convexity. Zero S gives zero savings. T can count a credited pass and
  an independent pass at the **same** history. Averaging admission and
  credit separately loses that dependence.
* **i22** uses Nₘ histories of each leaking size. An affine function
  L(m) = a + bm gives the lower bound
  aS + bT + ∑ 16mNₘ min(0,g(m) − L(m)).
  This follows by bounding the credit at each size between 0 and 16mNₘ.
  Test secants through pairs of occupied sizes and keep the better of
  these and i19. The correction pays for every size where the secant is
  too high. This uses capacity constraints absent in Jensen's inequality.

The [conditional moment abstract](https://arxiv.org/abs/2401.00090)
suggested including both the conditioning event and the mixed moment in
the affine comparison. The local IACR search on rejection sampling,
including [2024/411](https://eprint.iacr.asia/2024/411), concerned
different sampling goals. No paper result enters the inequalities.

## What else survives exact checks

For i01 through i17 the script supplies exact m. It tests upper bounds
on ∑_A c before applying both selection weights. Each valid bound can
also use 16m. The two refuted estimates round down to integer sums.
If independence held, those sums would already be integers.

| Test | Information and deduction |
| --- | --- |
| i01 | Replacing the passing mean by the fresh mean undercharges 699 histories. |
| i02 | The sum z of the two response sites lies in [−30,26] on A. For coefficient row v it equals ∑v modulo twice the gcd of v. Use the largest feasible residue, with z = 0 for the zero row. |
| i03 | Convolve the two signed shifts of each coefficient modulo 17. Sum the largest m costs allowed by the fresh histogram, even if the associated masks cannot pass together. |
| i04 | Cauchy bounds the centered sum by √(m(n−m) Var(c)) with fresh variance. |
| i05 | The geometric mean of 2ᶜ on A is at most the fresh sum of 2ᶜ divided by m. Integer bit lengths round the resulting logarithm down. |
| i06 | Sum the centered fresh costs in sign order. Each cyclic run of admissions takes a difference of two prefix sums. Charge the prefix range per run. |
| i07 | Project c onto constants and the eight signs. Integrate the affine part by passing sign sums and use the largest residual on the cube. |
| i08 | Two passing antipodes have combined cost congruent to 6u modulo 17 and at most 32. Charge unmatched masks 16 each. |
| i09 | For passing histogram h, center it at m/17. Cauchy against the centered residues gives 8m + √(24(17∑h² − m²)). Equal-cost pairs supply ∑h². |
| i10 | Let x and y be the site residues with 3u added to the first before reduction. At least #{x ≥ t} + #{y ≥ 17 − t} − m pairs wrap. Use the largest cut and subtract 17 per forced wrap from ∑(x+y). |
| i11 | Without a wrap xy ≤ 64. Otherwise xy ≤ 256. Thus ∑xy forces at least (∑xy − 64m)/192 wraps, rounded up. |
| i12 | The sum is congruent to ∑z + 3um modulo 17. Use the greatest such integer at most 16m. |
| i13 | Majorize 16c by quadratic polynomials in z. Choose each intercept by a maximum over the whole passing interval. Only the first two passing moments and m enter evaluation. |
| i14 | Count crossings of 17j by z + 3u on A for j = −1,0,1,2. The quotient equals the number of crossings minus two. This recovers c exactly. |
| i15 | Expand c as a multilinear Boolean polynomial by subset differences. Pair each coefficient with the number of passing supersets. This exact transform still has 256 entries. |
| i16 | Group four-sign prefixes with the same accepted suffix set. Each resulting rectangle factors into two residue histograms. Sum the modular costs of their products. This exact method can need all prefix classes. |
| i17 | Multiplying the two passing site marginals as if independent undercharges 656 histories. |
| i20 | Drop exact m. Count M masks satisfying just the two site gates. Since w decreases, w(M)s lower-bounds selected credit. Zero M implies zero credit. |
| i21 | Also replace s by the positive part of the fresh credit sum minus each gate's failing credit sum. The union bound pays repeated violations repeatedly. |

## Transfer to the original question

The algebra of i19 works with a bounded continuation on the original
selected law. Extend w to zero by its geometric sum. A useful next test
is to choose an earlier measurable class of histories without knowing
which leak. Use the positive part g on that **whole** class, with zero
savings elsewhere. Bound the credit mass below and its admission-weighted
moment above. The convex bound increases with the former and decreases
with the latter because g is nonnegative and decreasing. This can use
two independent L3 proposals conditional on one earlier history. A class
whose credit-weighted admission exceeds the cap threshold can give zero.

The diagnostic residue has no established relation to L4 through L6.
The original proof would need certified continuation credit and moments
for every input and query with all shared setup dependence. A joint
estimate alone does not supply the separate hypotheses of
[Retained.Estimates](../../RetainedBudget.lean) or the fresh shortfall
hypothesis of `Retained.third_bound`. The protocol and those targets stay
unchanged. Sign counting and the paired transforms overlap the enumeration
methods elsewhere in this screen. Here the extra task is integrating the
cost of the selected response.
