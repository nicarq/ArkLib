# Removing the diagonal variation hypothesis at L4

For the rare and moderate rows of [unrestricted.md](../unrestricted.md), this removes the last diagonal condition avg ‖DΔ‖² ≤ 72/17 of [countlift.md](countlift.md). It applies to every fixed input and ordinary query **under the same weak lift and earlier comparisons**, using exactly the 126 guaranteed substitutions, without any additional T₂ substitutions. The prover, sampling and acceptance rules are unchanged. On this law the two conditional joint bounds become exp(−91.11) and exp(−75.66), sufficient on doubling. [residuebound.md](residuebound.md) prices all new exclusions on the original reached paths. The weak lift, prior exclusions, p₃≥1/40 and the spectral, total square and upper compression conditions on the two residuals are still needed. Neither Lean field is discharged. Run [residuebound.py](residuebound.py) and [periodicrow.py](periodicrow.py) after the checks in countlift.md.

## Choosing the two diagonals

Keep all off-diagonal entries, with the same measurability, column weights and subtraction of α(qU+vQ) as before, α=.99. Thus no remaining matrix test changes. For the average of the two diagonals take the actual diagonal from [outerplane.md](outerplane.md) before its negative projection term. This is a pointwise increase, valid in the positive comparison. For the center use the response and opening portions alone with their own unweighted scalar subtractions. Choose the other diagonal by reflection about the new average. The response and opening are retained in both cases of [lastpair.md](../universal/lastpair.md). Only the reflected side uses image and binary variations. The original trace-side a₀,a₁ are unchanged, as allowed in [reflected.md](reflected.md).

With e the constant part on each row as in [traceplane.md](traceplane.md), the centered diagonal Δ is the four-residue variation of residuebound.md in score units. It repeats every four sites since qU and vQ have constant diagonal on a row. The first six rows on either sign use only the response, while in the last six the opening is common and the reflected sign also uses twice the image and binary variations. The 126 means contribute zero variation.

Use the following consequences in score units. Write Mⱼ=max Δᵢ on row j and Rⱼ for its range.

| Rows | Bound on avg Σ Mⱼ | Individual Mⱼ | Individual Rⱼ |
|---|---:|---:|---:|
| first six | 3.45 | 1 | 1.60 |
| last six | 1 | 1.35 | 2.10 |

For the first group, use the low and middle bounds and one quarter of total high energy for the sum. For one row use at most 171 high cells and the two individual low and middle bounds. For the second group use the 240 opening and 192 binary cells at deterministic bounds and use both image signs of residuebound.md to bound the image range. Apply the common 1.027 factor. All inequalities are checked in geometry() of residuebound.py.

## Shifted activity

Extract the constant diagonal exactly as before. Apply Hölder with powers α and 1−α, leaving the marks in both factors and putting the variation in the first factor at coefficient t/α. There is no other cost in the second factor. At the row step write w=1−γ for a marked row and w=1 otherwise, τ=t/w. Use countlift.md except that each occupancy receives the extra log weight τΔᵢ/α. Since the total count is 31 this adds 31u followed by individual shifts −rᵢ, where

    u=τMⱼ/α,     rᵢ=τ(Mⱼ−Δᵢ)/α,     0≤rᵢ≤R=τRⱼ/α.

On the schedule u≤.5. The rᵢ sum to 128u and any four consecutive ones sum to 4u.

At activity a write p=a/(1+a) and Lᵢ=log(1−p+p exp(−rᵢ)). In the Gaussian count calculation the optional odds acquire factors exp(−rᵢ). The log of F at their individual scaled variances changes upwards by at most .63rᵢ, by the logarithmic slope bound. Thus the count charge increases by at most .63·128u/123≤.66u on either family. The Gaussian shift and extra square remain exactly as before after taking out this upper bound. Normalize the independent optional sites to activities a exp(−rᵢ), paying Lᵢ on each. Fill missing optional sites with those same normalized laws by separate convexity as before.

After combining the families the effective pinned activity is now at most

    a′ exp(−r₁₂₆−L₁₂₃−L₁₂₄−L₁₂₅) ≤ a′ exp(4pu) ≤ a,

where a′=126a/(123(1+a)³). Indeed Lᵢ≥−prᵢ. Charge at most

    .15·4pu (1+.8u)

for the log increase in the pin constant. This uses a′/(1+a′)≤.15, 4p≤1 and exp(x)−1≤x+.8x² through .5 by the positive series. The prior on every site now has activity at most a. Its linear log moment is therefore no larger than the one used for the Gaussian substitution in countlift.md. In particular no change to the angular gradient is required.

For the optional terms use Lᵢ≤−prᵢ+p(1−p)rᵢ²/2, by the second derivative on the negative half-line. The two missing sites together omit at most 4u of the linear sum. Consequently the extra log on the row, before the powers αw, is at most

    u [31−128p+.66+4p(1+.15(1+.8u))+64p(1−p) R].

## Allocation and fixed counts

Set p₀=8/33, its value at a=.320. Apart from 31−128p, use p₀ throughout the bracket since p≤p₀<1/2. Apply the table above and αw u=tMⱼ. The common contribution, taking p₀ also in the linear term, is bounds() in the checker. For the remaining 128(p₀−p) coefficient, charge 53(p₀−p) to each twelve-row angular activity and 81(p₀−p) to each twelve-row simple option, including any use in detached(). Indeed 128t·4.45≤53, the simple price keeps a factor 1−γn/12 with 81(1−γn/12)≥53, and the detached estimate keeps half the fee for its first six rows with 128t·3.45≤81/2. All other rows at the .2625 proxy use a=.320. These charges can be made within each trial and endpoint before choosing the smaller options on the paired average. The center price itself may use the actual variation on its own rows, so no extra observations enter the M comparison. The separate clip tests stay at the original prices.

In charge() of traceplane.md take m=m₀ and rⱼ=z(m,p) throughout, using that note's notation for p and rⱼ. Use δ=z(2,1), which dominates all column increments since on M there are no extra substitutions. The column contribution besides g simplifies to

    (224/10⁶)(k−m)(4816z(m,p)−56δ).

In particular every increment and reinsertion coefficient is fixed before the exterior. The dropped projection diagonal is already omitted on the upper side of that proof. The adjusted interpolation and the seven-list estimates therefore apply unchanged, now with these fixed counts. The paired arithmetic in countlift.md uses this charge without any separate variation cost. Each summand takes the same minimum saving over determinant options as there. Within price() the angular trial can in addition take the difference of its own guaranteed saving from this minimum, since both prices on that trial use its angular determinant and its own activity fees. The checker keeps the .001 log allowance and adds the single 2⁻¹⁴⁰ exclusion of residuebound.md to the previous exclusions.
