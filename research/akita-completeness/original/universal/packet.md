# One isolated native product per interior row away from the anchor

This strengthens the test in disjoint.md for the same complete.md conclusion and the same <2⁻¹⁸² joint price. Use disjoint.md's attainable-image lift and isolation terminology. No full rank of T₀, no lower bound on the ranks of its other rows and no restriction on the query are required. It allows a set of **65** isolated native rows. The rest may be dependent and dense. The additional checks involve the **fixed** 65 products F on some short projections, and are made before sampling the tape. Run packet.py.

Choose one intact eleven-slot digit interval J(t) of one native row in each t=65,109,67,…,108. Choose these inside the corresponding windows of suffix.py and for t in I=67,…,108 also inside C of disjoint.md, with distinct left endpoints for these 42 intervals. Require the corresponding native indices and G(66,window(66)) isolated. For each of the eight B₀ slices require at least four intervals from I within big setup positions [256,1408) of that slice. That is, each such interval in the aggregate T₀ digit list is translated by −1408i in slice i. One explicit layout is left endpoint 150 at t=65, 40 at t=109, and

    32 + ((16768−256t−32) mod 77)

on I. This uses exactly 44+21 native indices and satisfies all the integer layout tests.

The fixed projection conditions on **each** big sign are as follows.

* At t=65 and 109 require J(t) freely projected on the kernel of F supported on window(t).
* At t in I, consider earlier v in I. Pick jᵥ as the left endpoint of J(v) when it starts before J(t), and its right endpoint otherwise. Require J(t) and these jᵥ jointly freely projected on the kernel of F supported on C. The positions are distinct: each chosen earlier endpoint lies strictly to the left or right of J(t), with distinct positions on either side. There are at most 52 positions, compared with at least 66 dimensions available on the sign. More generally any such disjoint matching of the earlier intervals outside the target interval works.

## Why these checks suffice

For a nonzero eight-slice B₀ dual let r be the largest of its individual Hankel ranks. Fix a slice attaining it and take 44 big positions from its four designated intervals. The other slice multipliers on these positions can all be fixed by isolation. There is no need to preserve the setup between 256 and 640 when proving the donor grid. As in disjoint.md, correct the earlier readings on the far tail and impose D₀. The rank on the selected raw digits is at least

    R=8·44r−floor(511r/256)  for r<128,
    R=8·44r−511              otherwise.

At each big position choose the spanning r coordinates in each of eight Hankel chunks. Only one of the eight planes can be a top, giving at most 44r top pivots. The digit price of complete.md is at least floor((8R−2·44r)/3) bits. The cumulative count of the eight individual duals through rank r is ≤4⁸q^(16r), including zero. The sum including grid density is <2⁻³⁷⁰. If several slices attain the maximum, use just the first for each fixed dual. The count already includes all eight-tuples.

For the test at interior t, take sections on C of the designated earlier positions, with zero values on J(t), on the sign kernel of F. The same leading-minor proof as disjoint.md shows that the earlier v in I are independently correctable on those sections. Each designated position belongs to its own isolated packet, so the counting proof applies even when other coefficients of its eleven-slot packet are also used. The bound on the probability of first singularity is 2·2⁻⁴⁰⁹⁶ per step and sign. At this point all eleven positions J(t) project freely. The two equations 65 and 109 lose at most two dimensions. Thus at least nine positions in J(t) still project freely. At t=65,109 there are no earlier interior equations and at most one earlier endpoint, giving at least as many free positions. All these assertions precede the d=2044 scalar constraints. The required variations of the current packet are valid by isolation, with no change in the other coefficients on the test windows, as in disjoint.md.

For the new product use **two separate sufficient sign tests**. On the section of nine free positions of a single sign impose all d scalar constraints. Every nonzero functional of this sign of the product gives at least 9·1024−d independent projected-coordinate pivots on its raw multipliers, before the union over that functional. The one-sign price in disjoint.md is

    floor((16(9·1024−d)−2·256·9)/3) − 32768 = 3946 bits.

When both tests succeed one may vary each sign separately, since each sign section consists of pure sign directions and each one separately obeys the scalar constraints. Their sum obeys those constraints too. Exterior corrections affect neither sign of T₁. Hence the two tests together suffice for the actual joint affine projection. This avoids paying for an arbitrary pair of duals at a single step.

Finally the anchor at t=66 uses its original 208 positions under isolation of its 21 native rows. Apply the unchanged A₁ and late B₁ estimates as in disjoint.md. Only the full late donor comparison is concluded here. In particular substituting all opening or image readings would require further estimates.
