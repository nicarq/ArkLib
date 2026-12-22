# The multiplier sum after some words are removed

Use the notation of [the opening comparison](opening.md). This adapts [the earlier coordinate count](../../sharedtail/block14.md#checking-each-factor) to all complete native groups within a row. The [certificate](multipliers.py) uses integers and fractions.

## Ten factors per word

Use the same normalized centered representative and radix of [the translated response calculation](../residues/translation.md#eliminating-the-affine-conditions). For the phase of the eleven digits with frequencies $t_0,\ldots,t_{10}$ in F, allow an arbitrary linear tilt on the native word. Use the following upper bound for the absolute average:
$$
 \prod_{l=0}^9\left(1-c_l\frac7{54}
             \sin^2\big(\pi(t_{l+1}-8t_l)/q\big)\right).
$$
Let $p_j=n_j8^j/q$ with $n=(5,11,5,7,7,7,7,7,7,7,3)$. These counts come from the number of whole intervals of $8^j$ free lower digits less eight times the count at the next width. Use $c_l=(499/500)\sum_{j\ge l+2}p_j$ through $l=7$ and $c_8=c_9=733/1000$. On a width with j free digits we have the first $j-1$ factors at coefficient one when $j\ge2$. At $j=10$ combine the three top-digit blocks to use all ten at coefficient one, by the top-digit calculation in the cited argument. The mixture is dominated by the displayed product, since both expressions are affine separately in each squared sine and the script checks all 1,024 vertices.

Each factor has a Fourier expansion with nonnegative coefficients at $0,\pm1$. Its largest coefficient is $1-7c_l/108$. Lower bounds in thousandths of a bit for the negative binary logarithms of these largest coefficients are
$$
 (96,96,96,96,96,96,96,93,70,70).
$$
In a single difference type one word contributes at most two factors, whose indices then differ by eight. The combined zero probability for these indices is at least $2^{-167/1000}$, checked separately from the lower bounds.

## Summing a bundle

Represent the eight K frequencies by $a_0,\ldots,a_7$, identifying K with its additive dual by a fixed nonzero F-linear form on products. Use the invertible coordinate change to $a_0$ and $a_{m+1}-8a_m$ for $m<7$. For type m below seven the differences use just its changed coordinate times the multilinear weight $\beta_{h,i}$. For type seven they use $a_0(\beta_{h+1,i}-8^8\beta_{h,i})$ plus a shift determined by the other changed coordinates. Any additional measurement frequency on native digits adds translations to these arguments.

Sum over $a_0$ first. Expanding the nonnegative Fourier coefficients and applying orthogonality leaves only terms whose net frequency in $a_0$ vanishes. The triangle inequality removes all translations, so the sum is at most the corresponding untranslated sum. The remaining seven sums now separate and the same translation removal applies. Define $1+\gamma_j$ to be the untranslated sum over a single changed coordinate with its retained factors. It includes exactly one at the zero coordinate and nonnegative other terms. Thus the product bounds the total including zero for translated factors. For the unshifted opening phases the zero term of the bound is one, so one can subtract it to bound the sum over nonzero opening frequencies.

## Averaging over the point

Let the Fourier indices at the participating positions be independent, with the three probabilities from the respective factors. For the first seven types use the table of these indices, zero elsewhere on the twelve-bit cube. For the last type use the table with values
$$
 \nu(h-1,i)-8^8\nu(h,i)
$$
and exterior indices zero. This map is injective by recurrence. A nonzero index tuple gives a nonzero multilinear polynomial by interpolation. Applying orthogonality and [the multilinear zero count](../../columnlaw/eqweights/eqweights.md#4-zeros-of-multilinear-polynomials) gives
$$
 \mathbb E\gamma_j\le110/Q+(Q-1)\Pr[\nu=0]+12\Pr[\mathrm{Red}].
$$
Red is the event that the nonzero table has rank one in some split of the twelve variables. It includes every nonconstant reducible polynomial since different factors use disjoint variable sets. Constant nonzero polynomials give a nonpositive correction.

Use the following counts on the **unerased** table. Constraining independent indices to a linear space of codimension r costs the product of the r largest maximal atoms, by choosing pivot columns. The script rounds downward the number of bits in each cost.

* Splitting a single i bit gives two independent copies of the same table layout. A nonzero first slice fixes the second up to a scalar. In the last type undo the injective recurrence on each slice first. The scalar for nonzero index slices is $1$ or $-1$. Together with either slice zero there are four cases, each costing at least half the weight.
* For one h bit use the cheaper half in the first seven types. In the last type one half vanishes or the second is one of 27 multiples of the first, including zero. These are the possible ratios of the nine table values with a nonzero denominator. Compute the codimension on the underlying indices by exact elimination, then multiply by sixteen for the independent i values.
* For the smaller side of size $j=2,3,4,5$ bits, at most $9^{2^j}$ nonzero vectors need be considered as a spanning direction, using a nonzero column. For each, the table space has dimension at most $2^{12-j}$. Subtract that many of the largest bit costs from the total. Sum over the choices of the smaller side.
* For a six-six split orient the rows to include an i bit. The two slices on this bit use disjoint independent indices of equal weight. Either the first slice is zero or it determines the column direction in the second slice, giving a space of dimension at most 32 there. Charge half the total less 32 times the maximal bit cost. There are $\binom{12}6/2$ splits and two alternatives.

For erasures, condition the original Fourier-index law on every omitted index of this type being zero. This is precisely the product with the erased factors absent. Both probability terms are at most their unerased versions divided by the probability of this conditioning, so multiply their sum by $2^{\lceil167k/1000\rceil}$ for quota k. The $110/Q$ term does not change. This step is uniform in the omitted positions as long as they are chosen before the point. It does not assert that the pointwise bound for each point enlarges by only this factor.

There are sixteen bundles per row before any exclusions. Sum these nonnegative upper bounds over all candidates and all eight types per bundle. The [log](multipliers.log) lists row counts, quotas, the smallest total bit weight in thousandths, erasure overhead and the resulting guaranteed exponent for $\mathbb E G$.
