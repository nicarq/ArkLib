# Lower signed fees for the existing middle-only tests

Use the original fresh submeasure and all prerequisites of universal/lowcharge.md, universal/sharpone.md or universal/middleonly.md as appropriate. In these tests replace the table price of a part by the following figures, still in units of 10⁻⁴. Each price has the same failure charge as its predecessor. Choose the eligible part comparison before setup. Parts can use different lines. A and B are the lowcharge polynomials and C is the sharpone polynomial.

    counts      A128   A64   B128   B64   C128   C64
    7+5          818  1285   1065  1704    883  1416
    8+5          805  1184   1062  1575    881  1306
    7+6          742  1182    996  1570    815  1304
    8+6          718  1114    943  1489    782  1228

For 7+5 throughout the A, B and C fees are .175275, .228975 and .189925, respectively. For the full counts of weightedlow.md the fees are .164875, .216400 and .179500. The old B fee was (7·1264+1889)/40000=.268425. Thus where 7+5 throughout was used in J₁₀₂ of middleonly, the unresolved failure test can use the **old** score above 1.01445 in place of above .975. On the full counts use 1.027025 instead. Elsewhere use the original test or adjust by the actual saving in the chosen fees. This does not bound the mass above the new threshold. No assumption of 7+5 on arbitrary input is made.

Apply the weightedlow.md proof with the characteristic price computed separately at each frequency valuation bin. Instead of the weighted square use the signed polynomial penalty of lowcharge. The translated sum has nonnegative Fourier coefficients since every coefficient of the polynomial is positive. For the i-th power use an even i up to 48, so pointwise nonnegativity still permits dropping passage. The largest degree needed is 192. The exact Fourier mass in a bin is the difference of the moments at the two consecutive subgroup cutoffs, starting with the full mass below the first cutoff. Multiply by the weightedlow characteristic price before summing, so the Cauchy bound for odd list sizes is applied within each frequency instead of across the entire moment. The earlier and later product grids are compared only within each of the available cross pairs.

Run polynomiallow.py with universal on PYTHONPATH. It uses the polynomials scaled by 10000·2000⁴ on the doubled variable. Binomial convolution gives the moments on a part of length n. At the reported part price u the weighted moment is checked against (n u 2000⁴)^i 2⁻¹⁴⁸ by integers and fractions. Floating point only picks trials. The density and exclusions are unchanged. The remaining rows in the log check the original 4+4, 2+2 and single-list 12 prices.
