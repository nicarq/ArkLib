# Counting the available extra cells individually

Use [linearcombo.md](linearcombo.md) under its weak-lift hypotheses and exclusions. The table below improves its full centered score price without a test on F and without extra exclusions. As there, λ multiplies the sum of both centered low digits with the raw response term, either sign is permitted, and the pricing is joint with the paired trace and with the separate V factor. This remains only a scalar criterion. Run variablephase.py after linearcombo.py.

| abs(λ) | .50 | .80 | .90 | .95 | 1.00 | 1.05 | 1.10 | 1.15 | 1.20 | 1.25 | 1.30 | 1.40 | 1.50 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| price | 7.86 | 9.66 | 10.43 | 10.85 | 11.30 | 11.78 | 12.29 | 12.84 | 13.43 | 14.10 | 14.75 | 16.24 | 18.17 |

Use the phase proof of renyiphase.md on one fixed class c=floor(k/16) mod 3 at a time. Keep all 3,4,4 low Z₁ rows as before. In addition count the following independent grid contributions on their own specified positions.

* X₂ row 29 has late Y cells when k<192 and row 23 has them at k≥576. Use the two masks simultaneously. Their positions are disjoint on the actual Y grid. The row-23 offsets are early F products. The row-29 offsets are in the suffix, fixed before varying Y on the comparison. The signed characteristic of each full row is squared and expanded before any offsets or inactive positions are dropped.
* Row 14 contributes at k≥64 via prioropen.md. In class 1 only also use row 15 at k<416. This part is the expansion of openings 96:109, using 13 times 32 cells. The next 32 positions of row 15, from opening 109, occur only in classes 2 and 0. Hence there is no dependence on opening 109 in this class-1 factor, even for inactive sites. The remaining offsets k≥448 of row 15 are early F products, fixed at the prefix. As in rawcaps.md, use the 43-row version of prioropen.md jointly, now separately on all three classes. Its divergence exclusion over all classes is still <2^−195 and fits the existing budget. Indeed the count of terms grows only by 43/30 when the 30-row version is extended on all classes. The density allowance remains .07 since 1.05·1.01·1.000000005·(1024/1023)·η^(61·2048+43·512)<1.07.

Use the Y row estimates first, then the joint partial openings, then the low Z₁ grid at the retained prefix as in linearcombo.md. No read of the omitted A₀ quotient remains at this step. In each class take the worst possible counts among the subsets of N=336 locations. For one, two and three additional contributions the resulting counts are (160,176,0), (48,240,48), (144,192,0), respectively. At each k all counted cells use distinct masks. The only uses of the same mask across k are through the same exponent-j Hölder bound of renyiphase.md.

More precisely fix j≥1 active positions and write a,b for kernels(j), t for the scalar slope per selected position, m for the positive combined coefficient of active multiplicities two through four, and Y for the upper inactive coefficient. A position k with n_k grid rows contributes at most D_k=t a^n_k+m b^n_k after summing active multiplicities. Inactive positions cost Y. Hence the size-j term after summing over possible active sets costs at most

    Y^(N−j) binom(N,j) (Σ_k D_k/N)^j.

This is the elementary symmetric polynomial inequality, also obtained by replacing any two D values by their common average, increasing the symmetric sum, and converging to the constant vector by repeatedly choosing a minimum and maximum. Both kernels lie in [0,1], so the sorted counts bound the indicated arithmetic mean from above. The zero-active term remains Y^N. This proves single() including all multiplicities. It needs no independence of different locations after mask averaging. Apply the same 22,21,21 class weights, clip cutoff and earlier proofs as for linearcombo.md.
