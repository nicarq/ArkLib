# The two edge columns of the response price

Use [sevenbands](sevenbands.md), with no change to its assumptions or comparison. In the single-array bound replace n(10·21/4+21/5)/11 by 2048 times the sum of the following prices over all 22 columns. Indices 0,1,2 within a column refer to its low, middle and high radix-16 digits.

| Indices in the row | Group for Fourier inversion | Bits per scalar |
|---|---|---:|
| 0,1,2 | Integers | 5.162 |
| 0,1 | Modulo 256 | 5.162 |
| 0 | Modulo 16 | 3.996 |
| 1,2 | Integers, listing digit 0 | 1.162 |
| 2 | Omitted | 0 |

The dual groups used in one inversion are the product of the corresponding real tori and finite cyclic frequency grids. A mask acts column by column and preserves uniform measure on each. The finite statement follows by odd weight and lifting invertibility from modulo two. Thus the same power-44 argument checks equality of the two sums of 22 digit arrays in the indicated groups. In a column with only the upper two digits one lists the missing low in at most sixteen ways per position and uses exact integer equality. This costs four bits per scalar. An omitted column uses no factors.

For a plane with radix-eight alphabet of size b=8 or top size b=4, let P_b(m) be the largest coefficient of (1+x+⋯+x^(b−1))⁴⁴ divided by b⁴⁴, combining coefficients by congruence class modulo m when m>0. The cost per occurrence of the plane in a raw slot, per scalar word, is −log₂ P_b(m)/44. A single raw word can contribute to neighboring columns using different groups. The lower digits are independent, and after conditioning on all lowers the top shifts are fixed. These costs therefore still add. The 44 slots of each column contain each plane equally often, since the first plane advances by 8·256 modulo eleven and each slot has eight chunks. This gives −log₂(P₈(m)¹⁰P₄(m))/11 bits per scalar in the column before listing any missing low.

[edgeprice.py](edgeprice.py) checks the table by integer exponentiation. The column price sums for rows 0,3 are 112.398, for 1,4,10 are 109.564, and for 2,5,11 are 108.402. Keep the earlier one-bit common grid cost. Thus an ordered sequence of bands with the individual dimension-drop upper bound a from resample at most 56480, 55029 or 54434 respectively gives the comparison with a rank exception below 2⁻¹⁷¹ per step before first-passage comparison.
