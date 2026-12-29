# Forty-two simultaneous products with the entire X₂ retained

For every nonzero repeated native block, arbitrary packets and ordinary query, at the original setup the products on X₂ rows 23 through 29 and bands 4 through 9 are jointly uniform even retaining the remaining 258 T₂ products and the entire X₂, outside joint exceptional mass below **2⁻¹⁵⁵**. The statement applies on the actual reached measure before any later selection using T₂, without any setup lift or rank hypothesis. In particular the L2 point, proposal table, response and opening can all be retained. Run [high42.py](high42.py).

## Actual setup directions and sign counts

Record the true root readings and the first 256 big setup slots. Together with the mask and point tables they determine all of X₂ by [Stock.foldParts](../StockFold.lean). For each high band use only setup changes in that band, with corrections in [640,1408) in big slots. First correct the sums by residue modulo eleven on [0,1408) by opposite changes in this exterior interval. This preserves the repeated root B₀,D₀ maps. Impose the common T₀ product and the upper setup product with Z₀ directly, at most 4095 scalar equations. This section and these equations use only the native table and returned proposal. No other root or L1 map needs correcting. No other T₂ band changes.

On the target band hold first the 23 earlier products and add rows in the order 24,25,26,27,28,23,29. Test an output on each small sign separately, using setup changes in that sign only in a selected set of n ordinary cells. The other sign of every T₂ product is unchanged. With h prior products on the band this costs at most 64h further equations. A nonzero target sign functional on these directions imposes at least

    R=64(n−h)−4095

linear equations on the packed multiplier digits if it annihilates the remaining setup directions. This uses the perfect pairing with a nonzero functional on the degree-64 field and invertibility of packing on full ordinary cells. Each scalar pivot on the full digit grid costs four bits for radix-16 letters and one bit for binary letters. There are at most q⁶⁴ functionals on a sign. We only need the earlier multiplier cells on the tested positions when pricing failure. Their values off these positions do not enter this rank calculation.

Every test below has n=128. For the first six additions h≤28, giving 4R−2048≥7172 bits. For the last h=29 and R−2048=193 bits. On successful affine leaves each of the selected products is onto with the preceding ones held. Combining the sections in this order and independently across bands yields the claimed simultaneous projection on the actual setup. Only in pricing failures do we pass to earlier marginals.

## First five additions

Use [704,832) on each row, wholly supplied by T₁ products 74,82,90,98,106 respectively. Keep the F readings 2,10,…,58, determining the earlier raw multipliers on this interval. No X₂ response here meets the A₀ quotient, and the opening multipliers needed do not see row 109 of X₁. Use the argument of [relaxed.md](relaxed.md) with one prospective L1 mask at a time.

The period-eleven sum image V has dimension at least five per big sign with the same quadratic price as [fiveplus.md](fiveplus.md). In its proof use the aligned rows 2,26,50 in place of 4,28,52. Their complete six-slot starts visit every residue modulo eleven on [32,256). If no exterior native column beyond 1407 exists, the three peers 34,42,50 as well as 58 vanish, leaving at least six dimensions even after T₀. Thus the five shifts have a nonzero degree-five minor by [sixlate.md](sixlate.md), and their joint product grid has density less than two on good leaves. This comparison need not retain row 23.

## The boundary addition

Use [576,704) for row 23, namely T₁[65]. Keep the eight peers 1,9,…,57. Also hold all the eleven sums V in the prefix, preserving every interior product. Thus the previously added multipliers on the same positions, from 73,81,…,105, stay fixed. With the first 32 big setup slots fixed, let V′ be the eleven sums on [128,256) alone. They are freely prescribable before the peer and native equations, compensating on [32,128) to preserve V. This also preserves the longer sums on [0,1408). The eight peer equations and T₀ leave dimension at least two in V′ on each big sign. This image is independent of the value t of the common native reading.

On [128,256) the multiplier of T₁[65] is the period-eleven digit packet d of t. On [32,128) the multiplier is a known period-eleven row of repeated root opening digits. Thus on these directions the product is an affine-linear polynomial in d applied to V′, with linear part a permutation of d. It is onto each big sign except at cost at most 2·(5·8⁹/q)²⁵⁶ by the degree-one argument of sixlate.md. This is priced on the original t before retaining other readings.

For the comparison the A₀ upper product is again omitted. The only affected X₁ big position in any earlier response row on these columns is c=140, affecting row 6. Allow its entire 2048 short coefficients at cost 2⁶¹⁴⁴, overcounting the actual affected part. The row-15 opening is not present here. On each candidate and prospective mask the earlier test maps are fixed. Thus the exponent 7172 still leaves more than 1000 bits before the small unions.

## Last row by two binary lists

Use the four positions [436+8i,440+8i) for each i=0,…,31. By [Stock.compressed](../StockFold.lean) these 128 cells of row 29 contain precisely the negative bits of B₁ slices 2 and 3. On the marginal of [twinB.md](twinB.md) they admit the independent binary grid at density (2³²/q)⁵¹²<1.001. Every earlier X₂ row is fixed on that marginal. The other two slices, the upper B₁ terms and any subsequent derived data are not needed. The 193-bit surplus therefore applies directly, summing only over two signs and six bands, with no mask union.

The checker adds the earlier prices and elementary rank bounds. The rank tests are events on the actual earlier setup and mask histories, not additional admission tests. No corresponding assertion for the four low bands follows from this proof.
