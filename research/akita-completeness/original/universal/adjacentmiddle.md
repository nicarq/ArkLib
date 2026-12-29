# Adjacent late rows in the middle-energy estimate

Use the fresh law, notation and activity assumptions of [steppedmiddle](steppedmiddle.md), including the treatment of early coverage. Apply the [longer samples and mixed-label estimates](mixedmiddle.md). For at least 1014 active native blocks all complete-packet counts used below hold automatically. The table uses R>1728. At the larger limit R>2056 from [pairedlow](pairedlow.md) the full-count sixth moment with all 1024 active gives 22.02 bits by substituting this limit in the same formula. Each row bounds the mass by 2^(−b).

| Early counts | Native blocks | b | Norm sum | Power |
|---|---:|---:|---:|---:|
| None needed | 1024 | 3.29 | 7986512800 | 2 |
| None needed | ≥1014 | 2.75 | 9606303218 | 2 |
| Full | 1024 | 18.36 | 2994943407 | 6 |
| Full | ≥1014 | 18.32 | 3006970467 | 6 |

The [fixed-row comparison](fixedrow.md) supplies a joint marginal grid for the two products at each adjacent pair of late rows t,t+8 on the same cohort. For the full lines it retains any one chosen nonzero earlier product. Each of these two late rows has a whole active packet since at most ten native blocks are inactive. Use a common good submeasure with the late-native comparisons of [blocklow](blocklow.md). The fixed-row exception below 2⁻¹⁵⁸, the late-native exception below 2⁻³⁰⁰⁰⁰ and, when applicable, sixty root exceptions at 2⁻¹⁵⁸ each have sum below 2⁻¹⁵⁰. No native rank condition is needed.

Number the late products in increasing order within a cohort, from 1 through l=5 or 6. Every consecutive pair differs by eight. At fixed X₂ denote their conditional characteristic moduli by Vᵢ. When l=5 take edge weights (2,1,1,2)/6 and when l=6 use (2,0,2,0,2)/6 in path order. Each edge joins an odd index o and an even index e. Then

    ∏ᵢ Vᵢ ≤ Σ_edges λ_edge V_o³ V_e^(l−3).

Indeed each odd vertex sees weight 1/3 and each even vertex weight 1/(l−3). The weighted geometric mean is the product on the left. Keep the same early and earlier low terms as before. The main projection and the direct bound now use the two late factors on independent grids of powers 3 and l−3. The extra early grid, if used, has its usual power. Density (2³²/(2³²−99))^6144 is below 1.001.

For the nonbinary pullback error, drop the early term, then use

    V_o³ V_e^(l−3) ≤ (3 V_oˡ + (l−3) V_eˡ) / l.

This restores the original late power for the one late-native comparison. In particular the new estimate requires no joint grid of two late products with a native product. Sum the resulting charges as in mixedmiddle, including the minimum with the improved direct charge. The middle tail and the pre-mask base remain short of the L3 objective.

Run the following command from the universal directory. It imports steppedmiddle and mixedmiddle and checks its own inputs.

    python3 -B adjacentmiddle.py
