# Retaining the 90 early products while releasing the other 60

Use the original pre-passage marginal of [lastdrop.md](lastdrop.md) at any fixed input, ordinary query, returned root mask and L1 point. Take F=T₁[0:65] and E all 90 T₂ readings from sources 12,13 and 16 through 22. The following statements concern the same tape. Run [raw60.py](raw60.py).

* If the first 1013 native rows are onto on setup slots [256,2560), all **60** T₂ products on sources 23 through 28 jointly have variation below **2⁻¹⁹⁶⁰** from independent uniforms while retaining F and E.
* For the seven groups of [grouped.md](grouped.md) it suffices instead that in each group the touched native rows G below be onto outside the first 256 slots. These sets have sizes 211,82,268,396,396,397,397. Then in each group the late products admit that comparison retaining F and **all** E. In particular all 150 products, excluding structural zeros, admit the seven separate uniform upper comparisons of grouped.md with common joint discard below **2⁻¹⁹⁶⁰**. The separate hypotheses can allow the full native map to pin every setup position used at T₁ and T₂.
* The rank tests below weaken these exterior hypotheses. They only use the input, query and root mask.

## Fixed tests

Select n products on sources 23 through 28. Let I contain all the indices ≥65 of T₁ products supplying any of the corresponding sources. Each such source uses indices 4+8(r−16) through 12+8(r−16), including the half products at its ends. Let G contain all the T₀ indices whose digits touch the multipliers of I, and T=T₀[G]. Write p for the smaller sign dimension of the projection of ker(T,F) onto the first 256 big slots. Take δ to be the sum of the two sign deficiencies of T **on ker F** relative to |G|, and set m=p−|I|+1. It suffices that

    floor((16((m−1)1024−12800)−512m)/3)
        − 32768(1+δ) − 65536 ≥ 4096n + 2000.

When δ=0 this holds for m≥41 at n≤10 or m≥80 at n≤60. Under the exterior hypotheses δ=0 and p≥256−65=191, hence m≥148 even for the full list.

## Observation order

Hold T and F, then T₁[65] if present. Call the remaining products in I the list Y. Its indices lie in 66,…,108. Hold E and, if relevant, the contributions to the ten products of source 23 from the first 704 cells. As in [row23.md](row23.md), these cells use products 60 through 65 and are thereby fixed multipliers. These last maps impose at most 100·128=12800 scalar restrictions with multipliers determined by F, the point and the value of 65 if present. All these are affine observations and the setup is uniform on each remaining leaf. At a fixed leaf every tested character of the n products consists of a fixed phase and the pairing of V(U) with the variable part X(Y), as in lastdrop.md. For source 23 this part starts at 704, a multiple of sixteen ordinary cells, so the big sign pairing is intact.

First compare to replacing Y by independent uniforms on the same original setup for calculating the n outputs. For a nonzero output frequency, bound the **mean absolute difference of the two conditional coefficients** on the above leaves. As in lastdrop.md the difference vanishes when all Y project freely and V retains its rank on both pure sign subspaces through every step. Use the last decrease on either sign otherwise.

To price failures, first condition on F only. Then T is uniform on an affine section of scalar codimension 1024δ among its full words. Allow the density q^(1024δ) in the digit count and use the full grid. For the 12800 scalar restrictions use a union over the q^2048 possible values of 65 if needed, without imposing the event that a proposed value is the true one. The linear part of the equation preserving 65 depends on its own multiplier, using just earlier digits. Thus every choice of pre-step directions is made on preceding digits only. This order avoids conditioning fresh digits on the auxiliary rank events.

On the chosen pure sign, before imposing the 12800 scalar equations or V, all preceding Y and 65 remove at most |I|−1 projected big directions, leaving at least m. For ordinary Y surjectivity intersect the section on those m positions with the scalar restrictions and allow q^1024 duals. For a last decrease to eventual rank r also impose V on this intersection, costing at most r+1024 more. This gives at least (m−1)1024−12800−r scalar pivots on the projected multiplier. As before, each pivot prescribes two raw digits and at most 256m digits in the section can be tops. Combining both conditional coefficients with the 8r-bit attenuation gives a saving at least

    8r + max(0, floor((16((m−1)1024−12800−r)−512m)/3)−32768)
       −32768δ−65536.

Its minimum is at r=0. Ordinary failures have at least the same saving. The sum over signs, steps, r below 256·1024 and grid factors costs less than 2²⁸. Above that r threshold use attenuation alone. Even at n=60 the latter exponent exceeds 4096n+2000. Thus summing absolute coefficients over the at most q^(128n) frequencies gives variation below 2⁻¹⁹⁷¹, also retaining the earlier observations. There is no claim of a small worst-case conditional variation.

## Independent terms and retained readings

Each source has at least one complete private Y product, including 66 for source 23. Under the independent replacement, fix all other Y values. The private hash estimate of [diagonal.md](diagonal.md) now gives mean conditional variation at most q^−384 per source, averaging over the original setup U. It allows arbitrary remaining translations fixed at each U. This proves the retained comparison, including any dependencies in E. For the seven upper comparisons first use each retained comparison, then grouped.md on the relevant E readings. To obtain one common restriction take the minimum of the seven marginal good-density ratios on the original experiment, as in [outerbands.md](outerbands.md). The loss is at most the sum of the seven variation errors and the earlier common discard, within the displayed budget. All these rows have pre-passage formulae. Later indicators can be discarded for nonnegative tests after the necessary pointwise implications.
