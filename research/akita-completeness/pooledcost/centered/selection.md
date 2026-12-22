# The first-success saving

The estimates of pricing.md used the 1.003291 selection factor of residualrank/response.md throughout. The later first-success comparison of pooledcost/guards.md instead proves **1.000421** on the same earlier selected values and independent continuing draws, for every admitted input. It uses the actual corrected radix-eight L0 response, including the smaller top digit of five-digit root entries. This comparison applies only after dropping unrelated restrictions from a nonnegative test, just as in the proof of the larger factor.

Denote the old and new factors by d and d′. For one placement in one of the 22 newly covered slots let B be the weighted reference, including the density for passing from 128 uniform field words to the grid, before early selection. Write F for the weighted error ε N + 2 η R in pricing.md, with the slot weight applied to the whole error. The unmerged offer charges a nonnegative polynomial on the live source comparison, the covered zero price on a structural zero, and permits capping at one in the actual law. Therefore

    ∫ 1_G A_j ≤ d′ (B+F) ≤ d B ≤ d max_(allowed placements) B.

Here G and the capped actual amount A_j are the original ones from general/README.md and residualrank/README.md. The second inequality is a separate exact check at each allowed weight and band. Thus **each of the 22 original positive excesses vanishes**. Using d unchanged in the definition of Δ, this proves Δ104 = Δ82 for the root-dependent set of 82 remaining slots.

## Reference with 82 excesses left

The same calculation improves the full reference constant. The checker reference.py reconstructs all 191 group and slot weights from the tariff, the two exact digit-grid convolutions and the moments with the original rounding rules in collective/mixture.py. The earlier 140 reference total, 176 total before comparison fees and 160 residual total round up to 1139068, 1736086 and 2760552 ppb respectively. The check reproduces 3899826 ppb using d everywhere, the original retry power, earlier allowances 2^(−76), 2^(−159), 2^(−91) and the full 139788128·10^(−15) comparison charge of interiors/price.log.

For the revised sum use the following amounts, without touching any physical charge.

* Retain the retry power and **all** the just-listed comparison and exception charges.
* Use d′ on the same nonnegative reference offers for the earlier 140 images and the 36 covered slots in blocks 23–28. For blocks 15 and 29 use d′ on the entire twenty reference terms as before on their successful comparisons. Keep the actual L20 on misses with its original selected mass. No assumption that a comparison succeeds is needed at either end.
* In blocks 6–9 and 14 keep each original d times the maximum reference B. Keep all fifty corresponding positive excesses.
* For each of the eight other response blocks start with d times every residual maximum. The older whole rows and single split row in each are designated using the root alone. Enumerate every possible count profile of their physical bands. Sort the actual remaining rows by band and row. In position j with that fixed physical band subtract the saving d max B_j − d′(B_j+F_j) if it is a newly covered row. At least two such rows exist in each of blocks 0 and 3 and three in each other block. Use exactly that many smallest savings, then minimize this saving over the band profiles. The four residual positions per block left at d max B_j retain their original positive excesses. The minimum saving on a newly covered placement exceeds 1980 trillionths.

The resulting rounded bound in reference.log is

    Pr[H3] ≤ .003893341 + L20 + Δ82 + ∫D.

The last three amounts are the actual original costs. There is no division by a reach probability. The margin to the diagnostic is **106659 ppb**. This is a sufficient target on the remaining sum, with its actual mean unproved.

The implementation also tests maximizing the whole and split group amounts jointly with the remaining savings in each of the eight blocks. Both calculations give the same ceiling. The inequality above requires only the first, looser calculation. The use of d′ changes an upper comparison, never the reference used to define an unpaid excess. Replacing that factor inside the definition of Δ82 would define a different statistic.

## What the new reference would require on a raw draw

For illustration keep the exact shifted statistic of pooledcost/narrow/multiplier.md. Put

    R(v) = E_initial [((P−β₀V)/S − v)₊]

on one raw draw at each earlier level and at L2, with the original stops. This R(v) is separate from the residual integral called R in shifted.md. If B = .003893341 + L20 + Δ82, then PooledCost.ShiftedTail.reserve and the same first-success comparison give

    ∫D ≤ γ S/g · [v (1+(B−p)/c) + 5d′ R(v)].

Indeed the old total clipped image quote with one on exceptions is bounded by B by the same integration, retaining the retry term conservatively. The shift applies after restoring the joint reach mass. The multiplier may be arbitrarily correlated with the remaining raw tail.

Here are sufficient upper bounds on the raw tail in ppb. A dash means this calculation supplies no nonnegative allowance. The image column is an assumed upper bound on L20 + Δ82 in ppb.

| Image amount | R(0) | R(.00001) | R(.00002) | R(.00003) |
|---:|---:|---:|---:|---:|
| 0 | 8537 | 6469 | 4401 | 2333 |
| 25000 | 6536 | 4460 | 2384 | 308 |
| 50000 | 4535 | 2451 | 367 | — |
| 75000 | 2534 | 441 | — | — |

At zero shift the coefficient of R(0) is exactly 320134720000000/25624340969291. No row of the table is an estimate of either missing input. The arithmetic is in reference.py.
