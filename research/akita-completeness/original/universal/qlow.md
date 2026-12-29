# Conditional second moment of realized low energy

Use the same full marginal cohorts and experiment as bias.md. Outside joint prefix mass below 2⁻¹⁵¹, simultaneously in each cohort having m or more such full-product marginals,

    m                                              1    2    4    8   12
    sqrt(mean_p E₂ [(Dₚ−4816)²])                 680  561  534  532  531

This includes the actual fluctuations under the prospective mask law. The square root is taken after averaging over all p in that cohort and the actual masks, with no occurrence of a second grid. There is no conclusion on the selected response or the 136-bit tail of this energy itself.

## Density of a single pair of frequencies

Use d(z)=D(z)−21.5−(−1)^z/2 for the scalar profile as in actual.md. For a pair of distinct rotations i,j in one cell take any two nonzero frequency labels k,l modulo 16 except 8. At each chosen product, the mask characteristic is tested at the linear combination of those rotations with those labels. Let h be the greatest common power of two dividing both labels. For a single frequency on the diagonal take just its greatest power of two. Set g=gcd(128,i−j), and use g=1 for the diagonal. Put R=(ℤ/(16/h))[X]/(X¹²⁸+1). On the raw uniform grid, after removing h, the vector of 128 characteristic arguments has density at most 2^(48+g) relative to independent uniform residues of R.

Indeed packing incurs density 2^48 since the two physical letters in each pair are uniform on same-parity residues and each singleton is uniform. Reversal and the negacyclic shifts are invertible. The combined map after reversing the packed array is multiplication up to a unit by k/h+(l/h)X^δ with δ=j−i mod 128 and a possible change of sign, directly by Stock.response. For the single label or exactly one odd reduced label this is a unit since it evaluates nonzero at X=1 modulo two. If both reduced labels are odd, the reduction is divisible by exactly α^g, α=1+X. Indeed X^δ+1=(1+X^(δ/g))^g modulo two and δ/g is odd. Since α¹²⁸=2 times a unit by universal/valuation.md, the lifted element is α^g times a unit. Division of the even error by α^g leaves a multiple of α and so preserves invertibility of the cofactor. Multiplication by α^g has image index 2^g because the image contains 2R and modulo two has codimension g. This proves the density bound for each cell. These cell laws are independent across 128 cells on the one product's full grid, for a fixed test.

## Order bounds

Apply bias.md at each such frequency tuple, rotation tuple and the first six cylinders. The order ranks are now 1,2,3,4,8,16,32,64. Use the new one-cell rate

    2^(49+g) A^n exp(−ntw)

in place of its two-sided Chernoff bound, where A is the average of exp(t cos(2πhx/16)) for x uniform modulo 16. Independent uniform sampling is used only within this density comparison. Compare the binomial union with 2⁻¹⁸⁶ instead of 2⁻¹⁷⁰. The n optional taps are a projection of the 128 coordinates and so incur no larger density. The support coefficient and circle bound are unchanged. Termwise minimization across the ten t choices costs no additional union since these are all bounds on the same event. Each kth largest input statistic satisfies its bound, and therefore the corresponding absolute coefficient has the same upper bound for all those cells past the threshold rank, using the chosen circle radius. No sorting of cells by the other rows is needed.

The union uses 109 products, 128² ordered rotations including the diagonal, 16² possible frequency assignments including the one-label cases, six cylinders and eight order ranks. Restore grid density ≤1.01 and add the marginal exceptions. This proves the claimed joint price.

## Actual squared response

At fixed X₂ take the single prospective mask proposal, with all its shared masks acting on the actual cells. On each two-position mode take absolute values, drop unchosen factors, and apply arithmetic-geometric mean across the m chosen rows, giving an average of m-th powers. Use Jensen over the cylinders inside each m-th power. Now average over p in the cohort using the order statistics on each chosen product. This gives the upper value bound(h,g,m) of qlow.py on the absolute mode average. At the wrapping cohort the chosen mask row can change, since the estimate is per cell before averaging.

The three masses of the absolute Fourier coefficients of d indexed by h=1,2,4 are bounded by 32,8,2 respectively times 1.000001. At a joint h the ordered pair masses are bounded by 42²−10², 10²−2², 2² times 1.000003 by multiplying these upper bounds and grouping by the lower power of two. For any displacement the sum of the ordered rotation weights is at most 416 by Cauchy. Exactly 64/g displacements have that g. On the diagonal expand d² and group by h again, bounding the constant and parity terms by their absolute coefficients directly. Finally restore the removed parity term by its deterministic cap 112 and the triangle inequality in L² of p and the true proposal. Run qlow.py with original/l3 on PYTHONPATH. All checks use integer and rational arithmetic including the upper powers.
