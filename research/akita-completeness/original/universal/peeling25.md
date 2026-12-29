# Using inactive bands to correct F

Under the weak or damaged lift the following test gives both row-25 products of [lastpair.md](lastpair.md) through **every** other product simultaneously with the 126 of [outerbands.md](outerbands.md), at joint price below 2⁻¹⁷⁴. Keep all X₂, L2 selection, response and opening, the first four big slots and the actual D₂ reductions. This is before the B₂ comparison. It gives exactly the projections needed for [hashlaw.md](hashlaw.md), with its separate conclusion for the two integrals. There is no charge here for failing these sufficient tests.

Write p(S) for the sum of ranks of F on both big signs on setup positions S. For each subset R of {0,1,2,3} meeting {2,3}, find a band b in R and a prefix h from the table. Put

    J = [h,256) minus {12,27},
    B = J intersect [64b,64b+64),
    C = J outside every band in R, excluding [0,20) and [172,216).

Require p(B∪C)−p(C) no larger than the indicated cap. Every choice may be made before observing setup.

| h | cap at b=0 | cap at b>0 | n | m | d |
|---:|---:|---:|---:|---:|---:|
|4|57|69|59|2|23801|
|20|31|73|55|1|24184|
|32|10|74|54|1|23546|

One can simply remove passing bands one by one until neither of 2,3 remains. Each removal enlarges C. For example write P=p([0,256)). If P≥115 use the high donor of [full18.md](full18.md) instead. Otherwise it suffices that

* p([4,64) minus {12,27}) ≤ 57,
* p([64,128)) ≤ 74,
* p([20,128) minus {27}) ≥ P−73.

Indeed when 0 or 1 is active choose that band with h=4 or 32 respectively, and otherwise use h=20 with corrections on both. When neither low target band needs corrections the original [transverse.md](transverse.md) test still applies at p≤74 on each target band regardless of all other ranks. The union of the tests still need not cover every input.

## Proof

Follow the dual argument of transverse.md for the pair of targets, with R exactly the bands having nonzero product dual on row 25. All directions are in J. The two positions deleted from J contain the ordinary addresses 8·25+[0,8) and 240+8·25+[0,8) respectively. Thus on J the coefficients of D₂ do not involve the row-25 raw letters y, as in hashlaw.md. The point for this test can be fixed independently before L2 selection.

Include a 511-coordinate formal dual in Ψ for each B₁ slice touched by y on J. The addresses are 172+j at j<44 and j−44 otherwise, so their number of slices is m in the table. No other summand uses y. The image of Ψ on ker F is preserved as the 43 interior T₁ readings are imposed. For the details use the simultaneous quarter turn in transverse.md, valid for the two slices together because the y array still has only 64 positions. On each big sign the projected row space costs at most 64·1024 dimensions. Use J below 254 for varying the T₀ letters. All groups used there are internal. With touched rows first as in damaged.md the surplus at each reading is at least

    2·1024 (|J∩[4,254)|−max(22+5,42)−65−64)−32(1024+512+511m) ≥ 38000.

This gives a section using no y. Its lifted directions can meet all of J.

Start on B with directions whose F changes can be corrected on C. Their dimension in big signs is at least 2|B|−p(B∪C)+p(C)≥n. Use a linear correction on C before applying the section. This correction contributes nothing to Ψ because it meets neither an active band nor a y address in B₁. Impose on the lifted directions the two boundary T₁ readings, formal D₀ and D₁, upper product with Z₁, the 116 other-row low products and the remaining B₁ slices. Below h=32 also impose both first formal Y compressions and the unfrozen D₂ reductions. The two second compressions and first H readings use only the first four slots and preserved data. The resulting scalar cost is

    d=2·2048+2·511+2047+116·128+(4−m)·511+510 [h<32]+128 |{12,27}∩[h,256)|.

The last count uses that the first D₂ setup row ends at big slot 15 exclusive. All these coefficients are fixed as y varies on the complete.md comparison, including the first Y multipliers since their B readings are held on that pricing comparison. Corrections of root readings are exterior. The actual directions need keep only the four-slot prefix even when a specific test preserves more.

On B each interaction j with its B₁ address has constant nonzero shift in local coordinates, if present at all. The shifts for bands 0,2,3 are −44,+44,−20. Thus use the ordered filtration of transverse.md on B, with exactly its leading big-sign submodules before imposing the d constraints. A failed joint projection gives the indicated duals by factoring through the other observations before choosing the section. For s active small signs on b the resulting equations have the same ordered leading ranks, totaling at least 512sn−d. The one-sign count uses eight bits per projected pair pivot, the two-sign count four bits per scalar pivot. The surplus including the other three product duals and all m slice duals is at least

    (8/s)(512sn−d)−32(384+64s+511m) ≥ 1120.

These estimates are on the 45-product grid before imposing later observations. The outcomes of the point and selection laws require no extra union. Even 2²⁴ copies at 512 bits cover all supports, signs, sections' rank tests and densities. Adding the charges of complete.md, the exterior correction and outerbands.md gives the result. See [peeling25.py](peeling25.py).
