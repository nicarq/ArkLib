# The forty-two high readings suffice through the L3 reductions

On every nonzero repeated native block and every ordinary query, replace the late T₂ directional assumption in [repeatall.md](repeatall.md) with [high42.md](high42.md). This needs **no extra rank hypothesis**. The reserve used in the existing Γ test changes as specified below. All earlier donor tests, the two Z projection tests and the prefix and reserve lift are still required. Together with [repeatH.md](repeatH.md) and [repeatC.md](repeatC.md) this drops both the C and H hypotheses and all late T₂ hypotheses for the implication through T₃,B₃,D₃,V₃. No low-band product of X₂ rows 23,…,29 is needed to supply a comparison grid. The additional joint cost is below 2⁻¹⁵⁴. See [late42.py](late42.py).

## Changed positions

Use the unconditional comparison of high42.md on products (s,b), 23≤s≤29, 4≤b≤9, retaining all other T₂ and X₂. The proof of [fourlate.md](fourlate.md) now has no uncontrolled products. For the first B₂ reserve all eight positions of raw(25,7) with the seven exterior copies of slot(10,25,7). Test on the first six as before. For exterior rows 11 and 10 respectively take (29,4) and (27,6). For B₃ keep the twelve paired positions as before. No other reservations for these rows are needed. In the same reverse order as [swaporder.md](swaporder.md) include every occurrence of the specified band of each early row. The checker verifies the exclusions for the new reserve, called geometry42(s), of 1356 or 1468 cells for every choice of early donor s. For the structural zero case use s=20 and leave those pivots unused.

For the second B₂ take all 336 positions in [4240,4800) of the form 2400+8(10s+b)+i with these same high indices and 0≤i<8. These are all in band 4 of T₂ and beyond all T₃ bands. As in high42.md restore W in big slots [640,1408), impose the two remaining root readings at cost 4095 and all 30 products in that band directly. No other earlier reading is affected. The surplus on this grid is at least

    4(336·64−4095−30·128)−4096 > 49000.

For the interior row 10 take all six high bands of row 27, giving [384,432) even on the reduced window of the s=16 case. As in [triangular.md](triangular.md) the single-sign surplus is at least

    4(48·64−255−128−10·128)−2048 > 3000.

The interior row 11 binary test is unchanged. In all these uses the remaining products are fixed on the relevant grid.

## The D₃ opening

Use the same two-stage comparison as in fourlate.md. First integrate the binary reductions at their actual stage, then the high readings from high42.md. On row 11 positions [32,80) are therefore fresh radix-16 cells while [80,272) are fresh binary cells, with all other cells allowed as translations. The one-Boolean and multiple-Boolean estimates of repeatC.md use only the latter cells and do not change.

With no Boolean coordinate keep [32,64) and [128,256), discarding all other characteristic factors. The two groups are on opposite sides of bit seven. Use the moment recursion of [opening.md](../terminal/opening.md), splitting there with the ratio of bit seven last. The left group is a five-dimensional face with single-letter squared-characteristic mean at most 2⁻¹⁶ per logical lane. The right group is a seven-dimensional face with mean at most 2⁻⁴. Unused fixed-axis factors only dilate the nonzero frequency, so do not affect the child means. Both children may depend on all the same seven lower ratios. With independent uniform nonzero ratios the parent mean is bounded by Cauchy by the geometric mean of the child second moments. For **each** child the checker gives

    (Q−1)((Q−1)/(Q−2))⁸ M_child(2) < 2⁻¹⁸⁹.

The factor includes the change from non-Boolean ratios. Thus the expected chi-square bound of fourlate.md still holds. Discard the same endpoints and use the same likelihood and list estimate. The earlier Γ requirements concern only directions, with no extra conditioning in these opening and digit-grid prices. These changes concern the rank implication through the L3 reductions only.
