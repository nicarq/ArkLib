# A smaller Fourier envelope for radix 32

Keep the six summands of terminal/finish3.md, the arithmetic there and the same constant four for the last digit. For each summand let a be the original slack, d=ceil(16/a), t=π/d and θ=π−2π‖kⱼy/p‖. Subtract from the summand

    b H(θ),    H(θ)=Σ_{h=1}^{d−1} sin(ht) cos(hθ),

with b=2.13,4.06,.30,.27,.27,.27 in order. Run smoothfix.py with the original checks. The resulting centered function has Fourier absolute sum ≤237500/224 on the prime grid. All the other allowances of finish3.md, including 46000 variance, 1120 maximum centered absolute value and 826000/1344 mean with the top digit, remain valid.

In fact 2(cos θ−cos t)H(θ)=sin t (1+cos dθ) by the cosine recurrence. Thus H(t)=0 by continuity and H≤0 for θ≥t. On [0,t] the original summand minus 256 is at least (512/π)(t−θ), since the original square has base 16−16θ/π+a and a≥16t/π. Here the true digit square is at most 256. The script checks b Σh sin(ht) ≤ 512/π, so subtracting the correction still gives a majorant.

The coefficients in the original cosine expansion in θ are positive, at least 1024/(π²h²) at h≥1. The checker bounds b sin(ht) by these coefficients, so the continuous mean is unchanged, the variance cannot increase, and the absolute sum outside frequency zero decreases exactly by b Σsin(ht). No new frequencies occur and the mean on the prime grid is unchanged as well, since no changed index is a multiple of p. The same triangle, Parseval and disjoint low-mode comparisons as in finish3.md now apply with the improved absolute sum. For numerical bounds the checker uses 3.14<π<3.142, reflection of sine into [0,π/2], the exact midpoint, and alternating Taylor bounds through the first 7 or 8 terms.
