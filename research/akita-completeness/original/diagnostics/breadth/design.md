# Which methods can distinguish a costly history?

Start at `e9eb9f83e`. Use the original [Challenge](../../Challenge.lean) and
[retained budget](../../RetainedBudget.lean). A bound on the 4096-attempt
exhaustion alone is incomplete unless it also preserves the selected
continuation. Keep all original parameters. The small experiments below
are deliberately synthetic. Only a proof over all original inputs can
close the theorem.

## Common experiments

* [Fixed histories](law.py) have 16 simultaneous inequalities in eight
  shared signs. The range is [−15,13]. All 256 assignments are enumerated
  in lexicographic order with −1 first. Zero, sparse, tied, shifted,
  regular, dense, edge and blocked are the fixed order throughout.
  They have respectively 256,169,132,84,157,0,4,12 passing assignments.
* [History experiment](law.py) starts at L2. One uniform setup u in
  {0,…,7} controls the grid, response offset and later charge. Four rows
  of four degree-four columns have fixed taps (0,1),(0,2),(0,3),(0,1)
  and independent signs per tap. Each signed negacyclic response must lie
  in [−150,126]. For each passing L2 mask decompose in three balanced
  base-16 planes, arrange the three cells of each source consecutively,
  append the setup offset and apply the pair packing. Use fresh signs
  at L3. The diagnostic continuation on a passing sign b equals
  (Z[u]+Z[15−u]+3u mod 17)/16 using that L3 response. It is a bounded
  test function and does not model the actual L4–L6 costs.
* [exact.py](exact.py) counts 1,756 passing L2 pairs (u,a) out of 2,048.
  Of these, 74 have no passing b and 333 have 0<p₃<1/40. Fresh shortfall
  sums to 60952/524288 with zeros on earlier failure. At both stages
  use 4,096 attempts. With m passing signs among n=256, the mass of
  each passing assignment at first success is
  (n⁴⁰⁹⁶−(n−m)⁴⁰⁹⁶)/(m n⁴⁰⁹⁶) for m>0. At m=0 no mass passes.
  The cap keeps at most 40/n per passing sign. All checks of these
  masses use integers. Run `python3 -B exact.py` in this directory.

I tried multiple alphabet sizes, offset scales and cutoffs before
freezing the history experiment. I kept radix 16, a common sign panel,
a nontrivial L2 stopping test and examples on both sides of the
shortfall cutoff. The setup mixture intentionally includes zero and
tied arrays. These choices stress the methods. They provide no frequency
estimate for the stock folds. Any evaluation using the exact answers
as an input measures the value of that information, and must still
explain how to obtain it at full size.

## Decision rule

Record the required information, measured result, polarity and obstacle
for each candidate. Compare results only within matching tasks. Count
parameter changes separately. Flag repeated proof mechanisms across
teams and earlier investigations. An exact count can be infeasible.
A useful upper bound must be one-sided, valid at deficient rank and
computable. Check any promising transfer on real inputs separately.
Do not promote a family on its performance on the small instances alone.
