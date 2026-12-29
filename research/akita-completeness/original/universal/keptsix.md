# Six exterior images with two earlier readings retained

Fix the input, ordinary query, returned root proposal and fresh L1 point before the uniform setup of [the original experiment](outputlaw.md). Take any X₂ row r from 23 through 28. Choose at most two T₁ readings at indices below 65, denoted by F. On each of the six exterior bands b from 4 through 9 take the two opening products of X₂ rows 12 and 13 as H. Before later stopping, one can do the following in an upper comparison for nonnegative tests.

* Keep the original joint law of F and H.
* Give the six T₂(r,b) independent uniform field vectors, independent of F,H, keeping all six at zero instead if r is structural as in [everyraw](everyraw.md).

The same submeasure works for **all** 2146 choices of F and all six r after dropping mass less than 2⁻¹⁵⁴. This is a separate comparison per list. The coordinates of H need not be independent of one another. Passage indicators can only reduce this measure.

Thus a mixed low-digit and image estimate using the two fixed readings can include the six products of any one late row without assuming a native lift, a choice of setup positions, or independence of these products from the early readings. [Innovate](innovate.md) compared the same six products without retaining those readings. This removes a joint-law requirement for such lists, leaving the prices on the other components of the L2 output and the full [third-stage bound](../unrestricted.md) open.

More generally take F to be fixed big linear measurements on P, of summed rank at most d over the two big signs, and H any fixed scalar linear measurements on the exterior bands with at most m per band, each supported in its band. The proof works for (d,m) equal to (4,512) or (5,128), with at most 2146 such lists fixed before setup. Here and below use the [actual packing](../StockFold.lean) and [keptsix.py](keptsix.py) with the checks in the linked arguments.

## Counts at a fixed native observation

Use the notation of [innovate](innovate.md). P is the first 256 big setup slots, B the six following bands of 64 slots each, T the native readings used by the nine T₁ indices of r. Write R for their nine by 256 multiplier matrix determined by T, and Y=RP for the readings. On each big sign s let

* Qₛ be the native rank of T on the full tape,
* tₛ be the rank of Y on the kernel of T,
* Wₛ span the full annihilator of the projected directions on P through T,F,B,
* Sₛ be Wₛ stacked with R on that sign,
* aₛ be the rank of R on the kernel of Wₛ.

Wₛ can be chosen before setup. In particular it does not depend on the values of T. The rank aₛ is at most tₛ. Unsubscripted ranks denote sums over the two signs.

First handle leaves where the image of R on one of these kernels contains a coordinate axis. Keep T,F,B, the other eight readings, and the other sign of the indicated reading. Its free sign is uniform on the resulting affine leaf. Apply [axis](axis.md), including its endpoint case, for all six outputs at once. Keeping F is valid because the free direction was tested through F. The absolute Fourier bounds there use just the band keys after taking the absolute value. Average over their unrestricted original marginal after dropping the axis and leaf indicators. The cost is below 2⁻⁵⁰⁰ per possible choice, without assuming that the keys are independent of T,F or conditioning on the keys being typical. H is fixed by B.

We now suppose neither sign has an axis. Write D for the summed codimension on B of projected setup changes through T,F,Y. The system T,F,Y has summed rank at most Q+d+t. Its restriction off B contains the padded S rows by the defining annihilator property. Thus

    D ≤ Q + d + t − rank S.

## Charging the first dependent column

Outside the prediction costs below, on either sign

    Qₛ ≤ rank Sₛ + max(0,aₛ−1).

Start on the length-55 interval of columns of P given in the checker. Each native packet met on the interval occurs in one R row on a contiguous segment. At most 55 packets are met. Mark each column that adds rank to the preceding columns of Sₛ. If every column is marked, their number already pays for all native rank on this interval.

Otherwise let c be the first unmarked column, numbered from zero in this interval. If c=0 then the whole R column on this sign vanishes. No active packet is met there outside the short-slot exclusions of [innovate](innovate.md). For c>0 the number f of packets finished strictly before c is at most c−1 by the choice of starting point.

As in [spanrun](spanrun.md), take a basis A of R modulo Wₛ of size aₛ. For each candidate basis and column condition **only** on those finished packets and on the packets meeting c in rows of A. The fixed entries and these observations determine the columns through c of Wₛ and the A rows. Choose deterministically a linear expression of column c by its predecessors there, abstaining if none exists. On the actual basis and first unmarked column such an expression exists and holds on every row.

For an omitted row whose packet meets c, all other packets of that row up to c were observed. The expression therefore predicts a combination of this packet's slots with coefficient one at c. By [shiftcalc](shiftcalc.md) this costs less than 2⁻¹⁸⁷ if the packet adds native rank on either sign over the conditioned list. The earlier list is fixed for each candidate test. No basis, axis or pivot decision was conditioned on in this estimate. Thus through c, native rank on either sign is at most f+aₛ, which is at most the number c of marks plus max(0,aₛ−1).

Finish the interval, continue to column 255 and fill the omitted initial columns backwards. At each extension at most one R entry uses a new packet, by the distinct phases modulo eleven. Condition on the native packets already met. If two values of the new entry put the column in the preceding span, subtraction gives a coordinate axis in the image through Wₛ. Without an axis, a missed mark specifies the entry uniquely. As in [innovate](innovate.md), prediction on any native rank gain costs below 2⁻⁴⁰⁹⁴ since a projected short slot determines the whole slot. These tests need only the fixed scan order, without knowing c. This proves the rank claim.

## Counting the failed functionals

Put x=t₊, y=t₋ and let u,v be the endpoint rank increments through the seven middle products on the two signs. Condition on T alone. For h=x+y−min(u,v)>0, a prescribed packed source X₂[r] has probability at most q^(−1024h) by [fourbands](fourbands.md). All spaces needed in the following rank test are known from T. The preceding estimates give

    D ≤ d + x + y + max(0,x−1) + max(0,y−1).

On one exterior band, freeze the other five. The rank loss through T,F,Y on this band is at most D in big sign units by restricting the projected annihilator. Keeping H costs at most m more scalar dimensions. If the output lacks full rank, a nonzero small dual functional pulls back to this enlarged annihilator. Use the [short-array counts](everyraw.md) with these additional dimensions.

* For a functional active on just one small sign there are at most 2q⁶⁴ choices. Before H, the pure intersection has dimension at most 512D on scalar coordinates. Intersecting after adding H increases it by at most m. Each scalar pivot of the recovered pure array determines a pair of short digits and costs at most eight bits. Thus the array cost is 4096D+8m bits.
* For a functional active on both small signs there are at most q¹²⁸ choices. Invert the pairing and packing on the full array. Each pivot now costs four bits with at most 1024D+m pivots. Alternatively project to the big sign with smaller codimension. This leaves at most 1024⌊D/2⌋+m pivots at eight bits per pivot by [lowbands](lowbands.md). Take the smaller bound.

For h=0 the Y equations add nothing to T. Now the projected annihilator through T,F,Y is fixed independently of all observations. Hence we can use the prior atom q⁻¹⁰²⁴ from any ordinary product of [everyraw](everyraw.md) after the common [marginal](marginal.md) exclusion. Indeed at least one half is visible, and in pricing the failure we drop the restriction h=0.

The only nonstructural case without an ordinary product is row 28 with just native packet 802 active on one slot. If its native multiplier is supported in P, the whole exterior is available through T,F,Y. If the multiplier has a nonzero exterior entry, this entry is a unit by shortness. The native product is then independent of P. Conditional on T, the one nonzero short slot of R gives a unit and h≥1, outside the same short-slot exclusion. In the first case one must also check H. Use the same argument with the whole exterior available, as detailed below.

When the multiplier is supported in P, D=0. To price the rank test observe just the 256 native words supplying the eight digit planes of the one slot, as in [marginal](marginal.md). At any observation with a nonzero slot its multiplier is a unit. The visible half of the endpoint then has rank at least 1024−256=768 on the remaining directions. Indeed using this fixed unit, the map from the full tape to the half was onto before the 256 scalar observations. Thus take the atom q⁻⁷⁶⁸ against the same fixed annihilator. This also covers arbitrary allowed H, even if the opening measurements are dependent.

The checker leaves at least 1022 bits over each of the two functional counts per band. On leaves passing all six rank tests, condition on T,F,Y,H. Directions supported on an individual band within B give the six output axes separately and hence joint surjectivity. Compensation outside B is allowed throughout. All pass decisions in this step are made before applying the uniform affine law. Restrictions used only for pricing, including the marginal exclusion, can be dropped before conditional integration.

For each list there are 3,041,280 possible expression tests and at most 6·2·255 singleton predictions. The common short-slot and marginal exclusions, these predictions, the two functional counts and the 18 possible axis choices per row fit the claimed total. To obtain the common submeasure, trim the positive discrepancy from the target joint law proportionally on each output fiber, separately for each list and r. Take the minimum of those retained densities. This uses only the sum of their losses. The checker verifies the geometry, dimension inequalities and probability arithmetic. The comparisons and conditioning are written proofs.
