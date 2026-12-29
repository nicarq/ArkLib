# Seven response bands from complete partial readings

Use the original experiment in [resample](resample.md), with any fixed input, ordinary query and returned root proposal. For each r in {0,…,5,10,11} whose partial native reading T there has full scalar rank 190464, a list of **seven** bands can be chosen before setup such that the seven T₂ images of this source have joint upper comparison by independent uniform field words on the reached measure. As in resample, each row uses a separate comparison, with factor 1.000000002. The common rank exception on arrival is below 2⁻¹¹⁹⁴³. There is no mask score restriction. Run [sevenbands.py](sevenbands.py) for numerical and layout checks.

## Fixed masks and one response array

Fix the prospective L1 masks. Use the 22 columns C of resample and its subset F of 20 or 21 columns whose three big response slots all occur in r. The native strip in [Stock.foldParts](../StockFold.lean) occupies big positions [16768,28032) in X₁. For r=0,…,5 every c in C is below 128 and the native rows are exactly 66,…,109. This includes r=5, whose complete columns are 107,…,127. For r=10,11 the complete columns are 214,…,233 and 235,…,255 respectively. The native rows for their full C are 65,…,108. Row 109 there is zero because C starts beyond the root suffix, using Stock.raw_lengths and Stock.concat. All other contributions are fixed. In particular the root response and opening at the fixed proposal and query need no further setup readings.

Each 256-word native group has eleven successive radix-eight planes. The groups in C are disjoint across raw rows, even though adjacent columns in one raw row may share a group. Indeed in row t at c, chunk j<8 comes from group and plane given by Euclidean division of 8(256t+c−16768)+j by eleven. The checker verifies the disjointness, 744 groups in C and 72 following gaps on the packet cycles. Over the 44 raw rows and F all selected digits are different. Exactly one eleventh of these digits are top digits.

Let n=2048|F|. For every prescribed packed response row the probability of that row **and** L1 passage is at most

    2^(1−n(10·21/4+21/5)/11).

Indeed unpack by [Stock.pack](../StockSource.lean), invertible over the odd field, and recompose each complete response with weights 1,16,256. On passage this determines its integer value exactly by [Stock.admits](../StockSampler.lean) and Stock.digit. This is the only use of passage. For an upper bound on one prescribed integer response vector, discard the indicator. Enlarge the 744·256 independent native words to the centered 32-bit grid at cost η^(744·256)<2, η=2³²/q.

On this grid take the characteristic function on the n-dimensional real torus of the integer response in F. It factors up to a phase over 44 independent raw rows. Fourier inversion, absolute values and Hölder with exponent 44 reduce its atom bound to the product of the 44th roots of the individual row integrals of the 44th powers of the characteristic moduli. Each integral is unchanged on removing the convolution by the fixed mask. Indeed its transpose is an integer endomorphism of the torus with nonzero determinant, hence pushes uniform measure to uniform measure. Modulo two the mask has odd weight 31, and X²⁰⁴⁸+1 is a power of X+1, proving nonsingularity. This applies on all complete columns together.

By character orthogonality the resulting integral is the chance that two independent sums of 22 copies of that raw digit array coincide. These copies are solely an integration identity. For one lower digit the cost is at most

    max_j [xʲ](1+x+⋯+x⁷)⁴⁴ / 8⁴⁴ < 2^(−21/4).

The ten lower digits per word are independent uniform eight-way letters. Condition now on **all** lower digits of the copies. At every selected top position there are four consecutive equiprobable lifts with a translation fixed by the lower digits. The translations can differ in all copies. The cost is at most

    max_j [xʲ](1+x+x²+x³)⁴⁴ / 4⁴⁴ < 2^(−21/5).

Both coefficient bounds follow by reversing the second 22 summands and then taking the maximal coefficient. Top choices are independent across words given the lower digits. Thus the costs multiply across all positions used in the integral. Taking the 44th roots and using the top count gives the stated atom estimate.

## Selecting and integrating the bands

Use the minimum-drop selection and one-sign count of [resample](resample.md#dual-counts-with-partial-observations). The enlarged dimension is at most D′=190464+72·64. Through the seventh step there are at least four remaining bands, so the bound on a dimension drop is a=D′/4=48768. For that step the obstruction to surjectivity on directions preserving T and every earlier band is contained in a fixed list of fewer than

    16ᵃ(q¹²⁸+2q⁶⁴) < 2^(4a+4097)

possible response rows, including zero. The list depends on the input and selected order. It is fixed before the T draw. The count uses both the shift-by-64 bound on a pure sign and the injective paired alphabet there.

The list bound times the atom estimate is below 2⁻¹¹⁹⁵⁰ at each step, uniformly for the fixed masks, before first-passage comparison. At fixed T and masks the response multiplier on r is determined. On success at each step the output is uniform on setup fibers preserving T and earlier bands. Equivalently the stacked linear map on the directions preserving T is onto all seven outputs by successive correction. One may therefore integrate them jointly after dropping unrelated indicators. The band rank and list tests themselves are determined by T and masks, so do not restrict the remaining setup fibers. A union over eight rows and seven steps, including the prospective L1 factor, gives the stated common exception. This does not retain arbitrary setup observations or claim independence across the rows.
