# Dense inputs of arbitrary rank, first-plane realized tails

Fix a stock request as in orbits.md. In each cohort take a earlier rows t<65 with nonzero multipliers and b later rows 65≤t≤108 containing an entire active T₀ packet. Each list uses only its cohort residue modulo 8. Take a,b≥2. For every earlier-later pair the joint raw marginal is available by orbits.md. Impose all the pair rank tests on a common submeasure, dropping the others for each individual marginal domination.

Let Dₚ be the selected first-plane energy on a physical L2 column p, weighted as in mask.md. For n=128 use one no-wrap cohort, and for n=64 one half of the wrap. The table bounds the mean of Dₚ and the second and fourth power means of |Dₚ−4816|. Each single bound costs ≤1.01²·2⁻¹⁴⁸ in addition to any early exceptions. Run bipartite.py with valuation.py and plane.py. The log prints the mean **minus 4816**.

    a  b        n=128                   n=64
              mean    RMS    L4       mean    RMS    L4
    2  2      6980   2693  3305       7085   2797  3547
    4  4      6335   1771  2450       6462   1864  2730
    6  6      6175   1581  2214       6316   1692  2533
    7  5      6255   1674  2306       6388   1776  2612
    7  6      6179   1585  2214       6319   1697  2531
    8  5      6199   1608  2237       6338   1719  2550
    8  6      6141   1543  2166       6282   1658  2484

For example require every native slot nonzero, at any native rank and any ordinary query. For residue c the first sixty and the 44 late indices provide a=7+1{c<4}, b=5+1{1≤c≤4}. Use the four-active root mask estimate of orbits.md once per early row. The price for **all** 27 bounds at the indicated sizes including these exceptions, the pair tests and L2 selection is below 2⁻¹⁴³. It suffices more generally to have the corresponding numbers of eligible indices in each cohort with one or ≥4 active native multipliers at some whole p in every chosen earlier row, or a nonzero fixed opening row. The special case of four pairs per cohort also gives the realized second-plane caps of mask.md whenever its m=4,d=2 line is used, since the pairs selected there can be disjoint.

## Unequal numbers of products

Use the prospective proposal and one Fourier mode of mask.md. Write Bᵢ and Cⱼ for the absolute values of the conditional mask characteristics of each chosen product in the earlier and later lists. The product of all these factors is the geometric mean of Bᵢ^a Cⱼ^b over all pairs. Upper bound by the arithmetic mean. Each pair term now has expectation at most the grid density 1.01 times

    E|φ|^a · E|φ|^b,

where φ is the same one-grid characteristic as in mask.md, using the mode under study. This step uses the two independent grids **only within that pair**. Extra selection or stopping indicators were removed as in the replica lemma. By Cauchy the product is bounded by the geometric mean of the same expressions with both exponents rounded down to even numbers and both rounded up to even numbers. These two expressions are the nonnegative characteristics of a sum of two independent packed grids acted on by independent sums of the specified numbers of masks. For any translated nonnegative Fourier test the resulting upper bound is the density times the geometric mean of its two translated grid estimates, by Cauchy on the Fourier sum.

Use the test (Σₚ (2Dₚ−9632)^j)^i, where j=1,2,4 and ij is even. The Fourier spectrum after translating every coordinate by 8 is nonnegative by mask.md. The bound of valuation.md on the translated test for two grids using x,y masks is

    V₂ + P₀(x)P₀(y)V₄ + P₁(x)P₁(y)V₈ + P₂(x)P₂(y)V₁₆.

Here Vₕ uses independent uniform multiples of h on every coordinate. The integer moments of one cell of 2D−9632 are moments(h,1) in plane.py. Taking every j-th entry gives the moments of its j-th power. Ordinary binomial convolution through log₂ n doublings gives Vₕ. Calling the resulting two bounds s,t for the lower and upper even exponents, the integer test is

    2^296 s t ≤ (n (2u)^j)^(2i).

This proves the table at its displayed deviations u. The center 4816 does not depend on any other response planes. The second and fourth power tests control excursions on arbitrary subsets by Hölder, even subsets depending on the same data. They require further work to price the middle and high terms.
