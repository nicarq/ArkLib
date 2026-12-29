# Reserve and final products on the 112-slot domain

Use the domain Q and sets P,J of latest.md. Run smallraw.py alongside latest.py, firstnew.py and their dependencies. Use the comparisons, variant, opening markers and notation of qproof.md. In particular, the upper product on the setup kernel is interchangeable with the actual aQuotient₁ after T₁. In the probability comparisons use the **actual quotient** as an independent reading. The result below completes the rank on Q after the incoming test of firstnew.md and the 36 response products of latest.md on P. It concerns linear increments at the actual multipliers. All later success indicators are discarded before estimating earlier failure probabilities.

## Four formal products, then the three copies of row 15

The check opening retains the five odd markers on each band and eleven odd slots on band 2 as in qproof.md. The reserve is

    J = {124,126,127,188,189,190,191,192,194,195,252,253}.

All its increments lift through the earlier readings by correction on P. Take the ten elements j below 216. For each slice starting at u in 0,27,55,82 the raw T₁ multiplier at j is big digit slot 8u+j. The checker verifies that these forty slots are distinct and fresh, have B₁ setup address j and do not occur in source 15. No raw T₁ digit occurs in the preceding products on P. Each slot has eight degree-256 positions. Thus the projection gives the H(80,0) test of tile.md, even holding 252 and 253 fixed. The four formal B₁ products fail to add rank at cost below 2⁻¹⁸⁸ before density. This test uses the T₁ grid alone.

In source 15 the last four big slots are T₁ digits of image 4. Their B₁ addresses 32 through 35 are outside Q. No copy at those local indices 60 through 63 occurs in P. For each nonempty sign list of active bands count the distinct represented local indices among those four in J and sum the counts over the lists to obtain m. Before imposing B₁, the joint contraction on these digits has rank 1024m. Indeed at each represented index on a sign one can vary the sixteen ordinary setup coordinates freely in an active band, and each ordinary sign gives 64 scalar equations by the field pairing. For two signs use both ordinary projections. The change from unpacked to packed digits is invertible. After imposing B₁ subtract 2044 scalar equations. If all active bands are 3, no deduction is needed since the ten other positions correct B₁ without using 252 or 253 and P has no copy there. The correction may affect other, fixed multipliers. For n active band-sign incidences the functional union costs 2048n bits. The function reserved checks a margin of at least 256 with four bits per pivot. This adds the three mixed products.

## Remaining 490 support designs

Add sources 29,23, then 16 through 28 excluding 23 in increasing order. For each use the 35 support patterns CASES of qproof.py. These represent all 63 nonempty ordered patterns up to interchanging signs. Use the T₁ grid and independent auxiliary readings as in fullrank.md. Earlier laws supplying their comparison are already priced before this rank strengthening. No earlier success is used as a conditional distribution for an input under test.

For source 29 the local intervals from Stock.foldParts, Stock.suffix and Stock.compressed in StockFold.lean are as follows, in big-slot units.

    [0,12)       raw T₁
    [12,14)      consistency
    [14,22)      actual quotient
    [22,26)      upper B₁
    [26,27)      upper D₁
    [27,43)      bits of B₁ reductions
    [43,47)      bits of D₁ reductions
    [47,52.5)    remaining compression data

The test uses only the first, third, fourth, sixth and seventh intervals. For this source freeze local slots 47 through 52 on **every active band**, so all downstream dependencies on the tested bits disappear from the contraction. Holding the two formal upper lists while varying reductions is permitted because the formal products split bijectively into reductions and upper coefficients. The missing final scalar of the quotient and each of the four upper B₁ products can remove at most 40 radix-16 pivot columns in total. Consistency uses no tested digit. In all sources freeze the B₁ setup address of every selected raw digit. For a raw big index i=64b+l−988, this is i−8u for the slice containing image floor(i/8). The checker verifies this formula, restricts raw digits to images 4 through 59 or 65 through 109, and constructs the resulting domain T. The earlier products therefore use no pivot there. In particular B₁ coefficients are fixed on T even when B₁ inputs in the new row are varied. After row 29 is completed its raw T₁ positions are disjoint from every later source.

Let S be the chosen local positions. Use latest.profile(T,AB,S,0) to project the weighted setup coordinates of qproof.md in the kernel of the 71 T₁ products. No opening constraints are needed in this projection step. The full, high and low dimension bounds and the top-pivot estimate are exactly those of latest.md with e=0. In particular for the low count a crude bound of 256 times the number of low slots on top pivots suffices even when the two signs have different pivots. The checker requires at least 1024 bits of margin after the normalized functional union. Its seeded search selects the first passing design for each support using only the geometry. No random data are inspected. Failed search candidates need no probability budget.

With i completed sources in this order the remaining constraints cost

    d = 128(48+3i) + 2047 + 511 + 2044.

These count the previous 45 response and opening products, the three mixed products, subsequent completed products, upper, D₁ and B₁. For each active sign count the distinct positions of S represented by at least one active band on T. Write m for the sum of these counts. The unrestricted contraction rank on the selected digits is 1024m by the same pairing, since each represented position now has a free weighted projection. Its restriction loses at most d dimensions. The full functional union costs 2048n as before. For sources 16 through 28 the saving is at least 4(1024m−d) bits. For row 29 put N=1024m−d−40. If a is the number of represented binary copies counted with multiplicity over active bands and signs, the binary columns have rank at most 1024a. Choose the radix-16 pivots first. The saving is at least

    N + 3 max(0,N−1024a).

The centered grids for radix 16 and binary are full independent grids within their respective auxiliary comparisons, so these are pivot counts in the same linear system. The grids are used separately for each bad event. All 490 designs retain at least 256 bits after the full functional union. This proves all 90 T₂ products on bands 1 through 3 jointly with the 71 T₁ products, upper, formal D₁ and the four formal B₁ outputs on Q.

## Accounting

The function accounting includes the fixed-mask calls over the whole smaller domain, firstnew.md, the B₁ reserve and all fifteen sources 15 through 29. There are at most three fixed-rank sets per design among 420+490 designs, unchanged by sign interchange. The initial bases and rank-one pools fit within 4000 sets in total. The rank-one charge uses six additional positions in each residue. The earlier variable tests for firstnew.md and these 490 designs fit within 3000·45·3·2048 tests at the 1024-bit margin, allowing sign interchange and the factor two in counting earlier kernels. The final incoming test is unioned over all 4096 prospective tuples. The reserve sum uses the projective count of tile.md. The comparison density factor two is included per event. The combined additional mass here is below **2⁻¹⁶⁸**.

Separately include the five-marker extension of qproof.md at 2⁻¹⁵⁵, the weighted projection and response calls of latest.py at 2⁻¹⁶², its additional opening tests at 2⁻¹⁶⁵, and the later halving tests there at 2⁻²⁹⁰. The earlier costs through wide.md and the later local and exterior tests are separate. The 120-slot projection theorem is not needed in addition to this 112-slot proof.
