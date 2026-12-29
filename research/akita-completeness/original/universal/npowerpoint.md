# Extra opening power from a likelihood on the fresh point

This is an optional strengthening of npower on the ordinary endpoint. It retains the same R, c, t, J, τ, side charges and mask assumptions, and costs no further bit price in the residual allowance. The numerical allowances are ex ante.

Let i run over the twelve rows 6 and 12 through 22 of mixedpair. Their weights wᵢ are .17, .09 on rows 12 and 13, then .65/9 each on rows 14 through 22. Let γᵢ≥0 with total ≤c. In the exponent for each such opening replace

    wᵢ log₂ Cᵢ(wᵢ)   by   (wᵢ+γᵢ) log₂ Cᵢ(wᵢ+γᵢ).

Here Cᵢ(v) is the ordinary endpoint upper bound of row4 or row16 at power 1/v for the majorant of this row. Retain the original wᵢ in all other terms, in particular in t, the phase split and the CP power. One can leave some rows at γᵢ=0. The majorants must be fixed by the choice of parameters, not chosen from the actual ξ, actual passages, point or donors. This includes a fixed grade-and-M-band schedule as in npower.

Indeed write Bᵢ(h,y)=2^Lᵢ in the opening notation of ngrade. Here h holds the array entries used by this opening. The row6 and rows 12 through 22 arrays needed in this step are unchanged by the late donor comparisons. For each i choose the same local point tests Dᵢ needed for its ordinary price. They are indicators on that row and the point. The uniform *conditional* upper estimate at fixed h is

    E_y 1_{Dᵢ} Bᵢ^(1/vᵢ) ≤ Cᵢ(vᵢ),   vᵢ=wᵢ+γᵢ.

If an earlier hypothesis for the row estimate fails, set its indicator to zero then. These tests use no prospective ξ. Only apply this construction on the original ordinary event implying all those tests. As in phasegain, one does not condition the expectation on that event. In particular do not use the averaged CP estimate as an estimate conditional on the earlier array.

Put D=∏ᵢ(1_{Dᵢ} Bᵢ^(1/vᵢ) / Cᵢ(vᵢ))^(γᵢ/c), omitting zero exponents. By Hölder including a unit factor, E_y D≤1 at every earlier array. In the residual proof of npower replace the upper test by

    L₀ ≤ I + d₀ log₂ R − d₀ log₂ D.

Only require this on A intersected with the ordinary region. For v=2^((L₀−H₀)/d₀−u), conditional on the entire array, images, auxiliary pads and the independent point y, a violation requires A and R<vD. Its probability under the fresh ξ is at most vD. Integrating y gives at most v. This is the same conditional superuniform calculation as in npower. In particular no price for a product of two non-independent ranks enters the result. D is a conditional likelihood, not a second empirical rank.

After the residual substitution the additional factor D^(−c) on the retained region changes

    ∏ Bᵢ   into   ∏ Cᵢ(vᵢ)^γᵢ · Bᵢ^(wᵢ/vᵢ).

This is an identity at each retained point. Apply it **before** dropping the indicators or substituting any late grids. All constants can now be factored out. The same response and donor argument leaves the displayed reduced powers, since the Bᵢ on the right are unchanged. In the opening split with the original wᵢ each row integral acquires Bᵢ^(1/vᵢ). The held-row inequalities of ncphold apply unchanged after replacing Cᵢ and its power in the normalization. In fact the CP proof only requires this factor to be fixed in its chosen raw variation and to satisfy the conditional bound on y above. The three unheld rows use the same point integration. Their contribution to the phase weights does not change. Thus the updated normalizations give Cᵢ(vᵢ)^(γᵢ+wᵢ). The normalized estimates npower can be used exactly as stated.

One can further choose new ordinary Hölder weights wᵢ if proving the CP and phase inequalities at their new totals. This optional step is not needed for the lemma.
