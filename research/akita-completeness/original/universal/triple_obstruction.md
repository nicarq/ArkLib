# A limit of averaging independent consecutive triples at a fixed frequency

The [comparison retaining one earlier reading](ratiojoint.md) removes the dependence of a late triple on the earlier reading up to a small error on separate product tests. Consider using this in the **direct** part of [adjacentmiddle](adjacentmiddle.md) with seven early and five late readings. Even if the error is set to zero, the following moment comparison costs more than 14.3·2⁻¹³⁶ at R>2056. This is a limitation of one comparison. It says nothing about the actual lower tail cost on honest paths.

Use the parts, paired parts or subdivisions of [pair_obstruction](pair_obstruction.md) with its common marginal row law, using field grids throughout or independent digit grids throughout. Grant the same comparisons for paired rows. Fix one mode of the part. Write g=|φ| with φ the real conditional characteristic of one original prospective mask on a marginal row, and m(s)=E gˢ for s>0, m(0)=1.

Consider any weighted arithmetic-geometric mean bound on the absolute product at this mode. In one summand use the moment of one early row and a product of moments on at most one consecutive late triple or an arbitrary late pair. Allow missing factors and nonnegative real powers. The weights sum to one and the weighted exponent of each of the twelve rows is at most one. This last condition allows dropping any fraction of any factor since g≤1. Within each summand one can equivalently treat several early rows by adding their powers, as when the early readings are coincident.

The resulting average charge is at least

    m(7) m(2)² m(1).

Indeed every permitted set of late indices has at most two members of {1,2,4,5}. In each summand pad their powers with zeros to length two. Across the weighted sum these two slots have total mean power at most four. The late index 3 has mean power at most one and the early slot at most seven. Apply weighted arithmetic-geometric mean to the charges, then convexity of log m by Hölder, pooling the two outside slots, and monotonicity of m. If a positive moment vanishes the conclusion is immediate. The price is attained by averaging the triples 123 and 345 with powers (2,2,1) and (1,2,2), and averaging single early readings at power seven.

## A single lower comparison across all parts

Use the auxiliary law of pair_obstruction with **four** independent grids, each having independent uniform big products per cohort. Their respective original mask sums have sizes 7,2,2,1, with each mask shared over all cells. Use the same common translation 128+z from that note, independent of everything else. The characteristic modulus of the sum at this mode is bounded above by

    |E φ⁷| |E φ²|² |E φ| ≤ m(7) m(2)² m(1).

Thus a test charged by its absolute Fourier coefficients times the indicated average prices costs at least its expectation on this single law. The same is true if the constant term is charged with its actual sign. This comparison applies to any sum of such tests majorizing the event pointwise, and to the corresponding part moments before applying the norm inequality.

For the lower probability use the [support count](obstruction.md) with the four mask sums on the first 126 taps, absolute summed coefficients at most two, and total square s between 139 and 153 inclusive. Convolve the four signed-site counts and divide by 22⁸·2^(129·12). The balancing argument applies separately to the four sums, with divisor one for the single mask. Conditional on magnitudes the nonzero summed signs are still independent and fair.

The rotation and smoothing estimates of pair_obstruction use only the total square, the coefficient cap and the number of grids in the conditioning loss. In particular the weighted mean physical excess Y over 4816 satisfies

    E[Y | s, restrictions] ≥ b_s
      = 224 [26.1·.998 exp(−.006615·7s/4) − 16·.993612^(12s)]
           − 14336·4·128·99/2³².

Use the loss even on digit grids. Since R≥2Y and Y≤9520, multiply each count probability by max(0,(b_s−1028)/(9520−1028)). The sum exceeds 14.3·2⁻¹³⁶. The checker [triple_obstruction.py](triple_obstruction.py) imports the rational smoothing checks and the signed-site count from the two earlier notes.

This does not exclude using the extra rows of the full count, using preceding low response terms, retaining further early information, using nonconsecutive triples, integrating signs across modes, or exploiting the joint distribution beyond this arithmetic-geometric mean comparison.
