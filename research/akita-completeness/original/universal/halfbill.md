# A spectrum admission test using 169 images at every input

Use universal/spectralbill.md, its full list tests and cutoffs, plus adjacent.md and halfbill.py. For each fixed request, query and returned root mask, the joint cost of reaching L3, meeting the test below and having p₃<1/40, together with the remaining retry cost when p₃≥1/40, is below 2⁻¹⁴³. This is a sufficient test with its complement unpriced.

In each column keep n from the 150-image calculation. Let a=1 when that column receives one of the 19 selected low images, zero otherwise. Their 24 possible tiles are all distinct. At a=1 one has n≤3 since no other late band hits their tiles. Deduct the selected low plane from the old residual to obtain r. Thus after these deductions no value of any of the 169 covered images is needed. The low selection has one possible pattern for row 23, four per row for 24…28. None of the tail prices below counts a selection multiplier, since the rank tests select before Y on each comparison. For a selection-independent criterion one may take the worst score over the patterns.

With base and fee in halfbill.py, require

    (base + fee + Σ_columns D_a(n,ceil(r/50))) / 512 ≤ 39/40.

D₀ is D from spectralbill.md and D₁ is score in halfbill.py, both divided by 10⁹. In the same notation base=(21·150+1200·1.07387904)/26 and fee=(19·150+152·.33498901)/45. The following residual ceilings suffice.

| a | n=1 | n=2 | n=3 | n=4 |
|---|---:|---:|---:|---:|
| 0 | 47650 | 42800 | 37950 | 33100 |
| 1 | 41400 | 36550 | 31450 | absent |

For the low plane write its energy as the two half contributions of opposite.md. At each half use the 6540 cutoff, charge L(ceil(energy/50)) from check(45,8) divided by 10⁹. Each half has its own comparison. On the grid the 64 words supply 16 weight-one and 48 weight-two digits in each of eight independent planes. The script counts all 2²⁵⁶ points per plane. The mass above cutoff is ≤2⁻¹⁶⁰. The truncated exponential moment of each charge at tilt 90 is at most 2^.33498901. Structural zeros cost at most one.

By Hölder over 38 separate halves, at tilt 90/38 the truncated total of the 304 charges has exponential moment at most 1.001 times 2^(304·.33498901/38). Here 1.001 covers the grid density of 64 words. The excess over fee costs at most 1.001·2⁻¹⁵⁰. For each column at a=1 minimize the sum of two half charges at fixed total index i by the min-plus convolution J=product(L,L), then use the maximum of D₀(n,y+i)−J(i) in matching units. The D₀ calculation handles all full-plane spectral events without ever using spectral information on a half. The resulting implication and retry cost are those of spectralbill.md. The script adds the two earlier exclusions, the new 2⁻¹⁵¹ common removal, both cutoff and tail terms and the retry cost. This budget covers this test alone.
