# A 150-product comparison at every positive local general-position rank

Use the same 150 products, indices Gᵣ and prospective experiment as [whole150.md](whole150.md), with **one group per tile**. For each r=23,…,28, write g for the larger of the two native ranks on Gᵣ over the full tape. Here is a sufficient condition which can be used separately for each r.

* For 1≤g≤4 require a native nonzero packet occupying at least g+1 big slots in one middle T₁ donor, with donor index at least 66. All dependencies between packets are allowed.
* For g≥5 it suffices that every subset of g native rows in Gᵣ is independent on both signs. In fact only the two explicitly selected subsets per tile below need be independent. No hypothesis is needed on other dependencies or on the position of the native pivots.

Thus **every** positive rank g with every subset of g independent on both signs works, including arbitrary ranks from 2 through 80. Each Gᵣ has entire native packets inside middle donors at indices at least 66. For rank zero, rows 24,…,28 vanish and row 23 has just fixed-multiplier products in its nine generators, covered below. No lift assumption is needed.

Outside one common discard below **2⁻⁵⁰¹**, the nonstructural products admit independent uniform upper comparisons within each tile. Structural zeros are preserved. The statement concerns nonnegative tests with reach indicators as in whole150.md. It retains no further products or passages. [tilelaw.py](tilelaw.py) checks all layouts, integer rank budgets and prices.

## One tile

There is at most one target from 23,…,28. On its tile, raw partners from 16,…,22 have at most eighteen fixed T₁ generators E, and at most one partner from 12,13 has a fixed opening multiplier. All these bands and the target band b are distinct. At r=23 there is no opening. A low target b<4 has exactly one raw partner, which is high. Excluding the target and all raw partner bands leaves at least 192 of the 256 big setup slots of the prefix. For tiles with no target, or after removing the target, use [grouped.md](grouped.md) on the earlier readings as in whole150.md. This costs below 2⁻¹⁸⁰⁰⁰ per tile. If a partner has already been integrated out it is simply omitted.

Write T for T₀[Gᵣ], Y for the nine whole T₁ readings, numbered 0,…,8 locally. In the target band the two endpoints supply four whole big setup slots each, the other seven supply eight each. These counts include all sixteen 128-word cells per big slot. At fixed T all nine readings are big-ring linear on the setup, with directions depending only on T. The actual row uses one 1024-word half at each end and seven full products.

## Direct test on selected slots

Choose k members B of the nine, of total visible width h big slots. Let S denote the corresponding h setup positions in the target band. Suppose these k readings are jointly uniform on the original fiber at T, outside a charged exceptional T set. No claim is made after fixing E. Take directions that

1. vanish on the other target positions and on all raw partner bands,
2. preserve T and E.

Let d be the larger sign dimension of their projection on S. These are fixed linear maps. If d≥11, imposing all nine Y leaves at least two freely projected big slots on one pure sign. The same conclusion holds if h≥g+2 and b≥4 by taking directions on S alone through T, since the prefix is then unchanged. With h≥g+|E|+11 the first condition d≥11 holds by counting on S alone.

Now also impose the fixed opening partner, if present, at cost at most 128 scalar equations. All multipliers are fixed on the resulting affine fiber. For any nonzero scalar functional on the target with s active small signs, its annihilation on these directions imposes at least 1024s−128 independent scalar equations on the fresh logical digits. Indeed each free big slot on one pure big sign supplies eight free small setup cells in its first half. Multiplication against that functional has rank 64s per cell, and transposed packing is invertible. Directions outside S do not occur in the target. The rank test depends only on T and the selected Y values. In particular raw partner multipliers never enter the test.

Price this event at fixed good T before imposing any other readings. Extend the uniform words on B to the radix-16 grid at density below two. Each scalar pivot costs four bits and each active pattern has at most q^(64s) functional choices. The surplus is at least 1536 bits. Thus except for at most 6·2⁻¹⁵³⁶ extra probability the target is freely uniform while retaining all partner readings. In applying this test to just one free middle product, one needs only that product's original uniformity.

## Two local witnesses when g≥5

The checker function witness(r,b,g) returns B, a start j, and possibly n. For row 23 the choices for B are restricted to local indices 5,…,8, i.e. products 65,…,68. The first interval J=[j,j+g+k) lies in the raw part of all chosen rows. The union of native indices at these positions in B has size at most g. Require just these native rows independent on both signs for the first witness.

On setup directions supported on J through T at least k dimensions remain per sign. Every entry of the selected rows at J is a distinct formal digit-slot variable of the independent native rows. A formal assignment gives any desired matrix on the chosen directions. The nonzero minor argument of [coloop.md](coloop.md) therefore proves the required joint uniformity outside exceptional T mass at most 2⁻⁶⁷⁹. This proves the direct case.

Suppose now the direct dimension conditions do not hold. In particular d≤10 on both signs. Set e to nine times the number of raw partners. On the setup coordinates outside all raw partner bands and the target band, the combined T,E equations have rank at most

    g+e−(h−10)

on each sign. Indeed adjoining S to those coordinates increases rank by h minus the dimension of the kernel projection to S. This proves the bound even with arbitrary correlations between the band columns. Define n=g+e+19−h. Necessarily n≥9. The checker assures that in this case it returns n, the first n remaining prefix indices fit, and all nine rows together there encounter at most g native indices. Require just those encountered native rows independent on both signs for the second witness.

Freeze all raw partner bands, the entire target band, T and E. For r≥24, directions supported on those n indices through T,E have at least nine dimensions per sign. The same distinct-entry minor proof gives all nine Y jointly free there outside T mass at most 2⁻⁶⁷⁹. For r=23 further fix the readings 60,…,65. To see why 66,…,68 remain jointly free, first impose only the five fixed rows 60,…,64 on the nine-dimensional space, leaving at least four dimensions. Row 65 has known fixed entries and possibly formal entries, all disjoint from the formal variables of 66,…,68. Over the rational function field, if 65 is identically zero on the remaining space, the three arbitrary rows have full rank there. Otherwise fix any formal assignment making 65 nonzero, then choose the other three rows independent through it. In either case a minor of degree at most four proves the claim with the same price. The affine setup law is used after imposing the actual measurements. The rank failure is priced on the original T marginal.

These witnesses also work with the local template criterion of coloop.md in place of independence, when the stated formal rank drops through the other rows hold. They require no symbolic hypothesis outside the indicated positions.

## Integrating with a fixed target band

The raw partners are known on the preceding fibers. At r=23 there is no opening partner. Holding also 67,68, the full donor 66 is uniform, with all other target multipliers fixed. The universal hash calculation of [diagonal.md](diagonal.md) gives mean variation at most q^((128−2048)/2). Indeed the packed difference for distinct donors has a unit cell, and the setup band is uniform on its original marginal when averaging this translation-invariant error after dropping the good indicator.

For r≥24 let O be the optional opening partner. On a good fiber compare (target,O) to an independent uniform target times the true O marginal. For a nonzero target frequency and any O frequency, average first over setup conditioned further on Y. The contribution of O is either zero or a constant phase times a linear character of Y by an affine section. The target coefficients are fixed by the frozen target band. Use the arbitrary linear modulation bound of [onefresh.md](onefresh.md) on each of the seven full donors and bound endpoint factors by one. The absolute coefficient is at most a product of 7·2048 one-word suprema. After squaring drop the good indicator and average over the original target band. Different donors use disjoint slots. The fourth-moment and paired Cauchy estimate there bounds this second moment by

    2^(−4.657·7·2048/2).

The comparison has zero discrepancy at zero target frequency. Parseval and Cauchy thus give mean variation at most q^128 times the square root of this bound, below 2⁻¹²⁰⁰⁰. No conditional uniformity of the band given the other readings was assumed. Forget the freezes and retain just the partner readings.

## Small ranks and structural zeros

For 1≤g≤4 the stated active middle packet makes one full middle product free through T except at cost below 2⁻³⁰⁰⁰ by [smallrank.md](smallrank.md). For high b use the direct test on its eight slots. For low b, write e′ for the larger sign rank of the nine generators of the high raw partner on ker T. If e′≥2 integrate that high product first at fixed T and prefix. Here any opening partner has a different band, and the target is fixed. On the high band the only restrictions are the g native equations. On the earlier T marginal the partner's actual segments have scalar rank at least 1024e′ as in [lowbands.md](lowbands.md). The projected count there, with n=4 and no opening on this band, leaves over 10000 bits. After releasing this partner forget the prefix. If e′≤1 retain the partner, costing at most one big equation per sign beyond T to preserve its generators, while changing only the target band.

At fixed T let p be the larger sign rank of all nine Y on ker T. Their visible segments have scalar rank at least 1024(p+1), by the free middle product on both signs. This argument includes the five fixed and one mixed row at r=23. At fixed T,Y vary only the target band preserving T,Y and any retained partner generators. Their restricted span has dimensions bounded by n=g+p+1≤5+p per sign. All generating rows are short. The projected count in smallrank.md on the original T fiber gives an exception per sign pattern at most

    2^[max(4096+8192n, 2048+16384+(2n−4)5824)−32767(p+1)] ≤ 2⁻⁵¹⁰.

The opening band is disjoint. Thus the target is freely uniform on the good leaves, retaining remaining partners. If g=0, rows 24,…,28 vanish. At r=23 the nine rows are fixed, as all native contributions are zero. If their visible rank vanishes the target is zero. Otherwise repeat the same high-partner step, then the projected count with n=1+p (or 2 if larger) and scalar rank at least 1024p. For p=1 the surplus is 12287 bits and it increases thereafter.

Summing the indicated prices over the 64 tiles, then combining the separate marginal upper comparisons as in [outerbands.md](outerbands.md), yields the common discard claimed above.
