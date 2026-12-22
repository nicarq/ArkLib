# Repricing the successful residual comparisons

The reference bound in reduction.md has a further improvement to

    Pr[H3] ≤ .003872484 + L20 + Δ82 + ∫D.

This bound still uses the original centered x_D, every fixed physical price, the original event indicators, the original 82 excess definitions and the original actual charges in the misses L20. The three unpaid terms together could cost **127516 ppb** for the diagnostic. This is a sufficient test requiring their actual integrals.

For each residual position on its successful comparisons, take v to be its original normalized centered quartic price and e to be the entire nonnegative high term H(v′)+7e′ of general/README.md. Keep that term. Replace only the low parabola in the analytic upper quote by the cubic

    g(v) = v + 20v²/17 + 32v³/51.

The normalized v is always at least −9/8. The calculation cubic.py verifies this on every possible energy by taking eight times the minimum single-plane value in each band and scaling by the allowed weight. The smallest bound, rounded down in millionths, is −1112317. Thus

    (1−v)g(v)−v = (32/51) v²(v+9/8)(1/4−v)
    g(v)−(v+4v²/3) = (32/51) v²(v−1/4).

Through 1/4 the first identity gives the reciprocal bound. Also p≥9c/17, so p+cg(v) stays nonnegative there. The upper line b is negative, and the a-line follows from the reciprocal bound. From 1/4 onward the second identity shows the new offer p+cg(v)+e dominates the original, so it inherits every local inequality in reduction.md. This implication is certified by ResidualCubic.cubic. The original reserve remains valid on *any* missed comparison. Applying GridSupport.combine before integration allows different offers on these branches.

This cubic in the old quartic has degree twelve in energies. Its monomials still use at most twelve words. Apply each comparison only to a nonnegative polynomial before expanding on the digit grid. On a structural zero the old price p+H(0) is covered by the new reference. Even a single zero energy on an active output has weighted correction 7wλk J(−4816/400)² greater than one. Thus accidental zero energies cause no problem for the capped comparison.

For the 36 positions in blocks 23–28, the old proof of interiors/price.md applies with the same comparison allowances. In fact, for every weight and band the full unweighted Fourier estimate with early factor d′ is smaller than the original estimate with factor d. These are the absolute polynomial bounds of frequencies/README.md, including the term 7e′. Each estimate before selection is below 2^75. The 36 weighted bounds with the ten-row factor decrease from 30537415881180805870270 to 30450063977126212365114, both rounded upward. The restricted two-sign mass is below .115 by the pair calculation in pricing.md, compared with the previous allowance 48. Consequently the same fees also apply on the successful tests of blocks 15 and 29. The miss prices on the other branches are unchanged. All comparison errors and counted exceptions in selection.md remain charged in full.

For the 22 newly covered positions use the two bias estimates of rows.md, recomputing the exact degree twelve moments and both Fourier bounds in pricing.md. Select these positions by the root alone. As in selection.md minimize the savings among every allowed subcollection of their size and every remaining band list for each block. Comparing the block minima with the previous minima gives a further reduction even with the new fees.

The verified savings in trillionths are at least 2198867 on the 36 windows, 1558483 on the 20 reference offers for the end blocks and 1428983 on the 22 new rows. The unrounded calculation in cubic.log implies the displayed bound. The same shifted test in reduction.md applies using B = .003872484 + L20 + Δ82. The conditional sufficient limits in ppb are

| Image sum | R(0) | R(.00001) | R(.00002) | R(.00003) | R(.00004) |
|---:|---:|---:|---:|---:|---:|
|0|10206|8145|6084|4023|1962|
|25000|8205|6136|4067|1998|—|
|50000|6204|4127|2050|—|—|
|75000|4203|2118|32|—|—|
|100000|2202|108|—|—|—|

No row is an actual bound on those remaining unknown costs.
