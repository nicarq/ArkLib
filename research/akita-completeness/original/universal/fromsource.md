# Realized L2 low digit from either of two earlier sources

Fix any request, ordinary point and successful first root proposal before the setup. Use the fresh submeasure of [outputlaw](outputlaw.md) through L1 success, then one independent prospective L2 mask tuple. Extend Dₚ by the periodic formula in [weighted40](weighted40.md) on all proposals. The following are bounds on ‖Dₚ−4816‖ₖ **including the fluctuation of the actual draw**. They remain valid with the L2 passage indicator. They use the original shared setup and do not condition on reaching L3.

**Which hypothesis does this eliminate?** For low digit moments in [actual](actual.md) and [fourpositions](fourpositions.md) a single T₁ product now suffices for a fourth norm of 525. The same limit holds using a single earlier column with six active rows, with no T₁ product whatsoever. No native rank or simultaneous product law is required. The table is an input-dependent bound valid for arbitrary inputs. With neither source the deterministic bound 9520 still applies. This is a one-cell moment estimate, insufficient by itself for the 136-bit L3 tail.

Choose a line using only the input, query and fixed root proposal.

* Direct uses d distinct T₁ products t<109 in the cohort of p, each with a nonzero comparison in [marginal](marginal.md). The partial cases giving 128 uniform words suffice.
* Earlier uses d of the four c from [sourcebias](sourcebias.md) for p, each with at least m active slots in the 44 raw rows of X₁ at that c. Count **all** slots with an active native block, including those containing a top digit. These rows need not be the same for different c.


| m | d | k=2 | k=4 | k=8 | k=12 | k=20 |
|---|---:|---:|---:|---:|---:|---:|
| direct | 1 | 399 | 525 | 716 | 869 | 1239 |
| direct | 2 | 397 | 522 | 710 | 860 | 1235 |
| 1 | 1 | 732 | 2419 | 4798 | 6029 | 7238 |
| 1 | 2 | 399 | 682 | 2418 | 3818 | 5502 |
| 2 | 1 | 429 | 1250 | 3438 | 4828 | 6334 |
| 2 | 2 | 397 | 524 | 1243 | 2448 | 4215 |
| 4 | 1 | 399 | 539 | 1696 | 3014 | 4774 |
| 4 | 2 | 397 | 522 | 711 | 974 | 2394 |
| 6 | 1 | 399 | 525 | 754 | 1606 | 3273 |
| 6 | 2 | 397 | 522 | 710 | 860 | 1244 |
| 8 | 1 | 399 | 525 | 716 | 1097 | 2596 |
| 8 | 2 | 397 | 522 | 710 | 860 | 1235 |

Run [fromsource.py](fromsource.py) with assertions enabled. It checks the numeric bounds by integers and fractions. The comparisons below are written mathematics.

## One earlier logical cell

Take the integer L1 response in one specified 128-word cell of c, before packing. We first bound every nonconstant characteristic modulo 16 on this cell, on the full law of setup and prospective L1 masks. This auxiliary law drops the L1 success indicator before expansion. Write ρ=2³²/(2³²−99).

At fixed setup keep m contributing mask factors in absolute value and use arithmetic-geometric mean to replace the product by an average of their m-th powers. Each such nonnegative term uses only one slot. Its own native product, being active, is uniform on 2048 words by marginal. Embed this product in the centered 32-bit grid at cost ρ²⁰⁴⁸. On the grid the slot consists of eight 256-letter planes. At most one is a top plane. The lower planes give independent uniform letters modulo eight. At a top position the letter, given all lowers, is a translate of a uniform four-way letter. The sixteen stride lanes are independent because all chunks start at multiples of 256. Within one lane there are at most sixteen consecutive top letters.

Work on one lane of highest frequency order. Its eight consecutive response sites have frequency list T, divided by the highest common power of two in the entire test. Thus at least one entry is odd. Reversal and shift preserve all the lane ranks used below. Fix other lanes. The tap arguments of the mask characteristic are a translate of the 128 negacyclic shifts applied to this lane. The shifts acting on a uniform lane modulo eight have joint density at most 2⁷ relative to a uniform vector. Indeed modulo two T has valuation at most seven at α=1+X after shifting. More precisely over any of the rings modulo 2,4,8 its image is the ideal αᵛ for the same v≤7 by [valuation](valuation.md).

### One or two active slots

For a label of order 16, 8 or 4 the mean absolute cosine on the lower-letter grid is at most .629. The mean squared cosine is 1/2. For at least 105 taps the entire window of eight lies among lower letters, since a block of 16 forbids at most 23 starts. Choose 105 consecutive such starts. The corresponding arguments modulo eight are independent uniform letters. Modulo two the first odd entry gives a triangular minor after unwrapping the common arc of length 112, which lifts to modulo eight.

With one slot take absolute values inside the support average. For two, square by Cauchy inside this average. Drop all other taps, then count the entire shell with the unchanged denominator. The resulting bounds before the grid cost are G(.629) and G(1/2) where

    G(a) = 2⁻⁹⁸ Σⱼ binom(105,j) binom(23,31−j) aʲ.

For order two, the whole lane is uniform modulo two. The expected squared characteristic is at most 2⁻⁹¹. Indeed in two independent supports the binary difference must land in the kernel of the 128 shifts, which has at most 2⁷ elements. Given the first support each second one costs at most 2⁻⁹⁸. For one slot use Cauchy to charge at most 2⁻⁴⁵ before the grid cost.

### Higher powers

For order eight, four or two and any even m≥2 it suffices to bound the second moment. Pay at most 2¹⁶ in density to use a whole uniform lane modulo eight. Orthogonality over the uniform lane again requires the same binary condition, so the resulting bound is 2⁻⁷⁵ before the grid cost.

For order 16, first square by Cauchy inside one support average. A squared cosine is the characteristic at modulus eight of a variable taking 0 with probability 1/2 and ±1 with probability 1/4 each. Hence the m-th power after this bound uses a sum of m/2 independently drawn such masks. This test is nonnegative before the sum is expanded. Pay 2¹⁶ to use the whole uniform lane modulo eight. Orthogonality over the lane requires the sum to lie in α^(384−v), in particular to be zero modulo four. Translations from other lanes only add phases of modulus one.

Write L(j) for the bound on that last probability for j masks. In the Fourier formula on (ℤ/4)¹²⁸ a coordinate has characteristic 1, 1/2, 0 or 1/2 according to its label. When a coordinates have value 1 and b have value 1/2, extending the nonnegative support sum to the full shell gives

    L(j) = 2⁻²⁵⁶ Σ_{a,b} binom(128,a) binom(128−a,b) 2ᵇ
                    · (2⁻¹²⁹ Σᵢ binom(a,i) binom(b,31−i) 2ⁱ)ʲ.

For an earlier source let βₐ bound every **nonconstant** character of order dividing 16/2ᵃ. Use the largest applicable bound across those orders, taking the better of G(1/2) and 2¹⁶ L(m/2) at order 16 when m≥2. Include the grid factor ρ²⁰⁴⁸. The actual bounds used are in letter().

## Passing through the L2 proposal

Fix one nonzero output frequency ξ on the 128 integer response sites, all labels divisible by 2ᵃ but not by 2^(a+1). At fixed X₂ retain d mask factors in absolute value. With d=2 use the arithmetic mean of their squares. With d=1 take Cauchy after integrating, using mass at most one. It remains to bound an integrated square. We now drop L1 passage on that nonnegative term, extending an earlier logical cell by the integer L1 response modulo 16. Its passage value is exact. A direct cell requires no L1 draw.

The square uses a difference K of two independent L2 masks. For an earlier source the pullback at the raw logical cell is packᵀ Kᵀ ξ. When this is nonzero the cost is at most βₐ. For a direct source use the 128-word marginal, discard the exceptional leaves, and pay ρ¹²⁸ on the nonnegative square to integrate the independent uniform radix-16 grid. Its nonzero characters vanish.

For a=0,1,2 the zero pullback requires K to have valuation at least 289,161,33 respectively. In fact the packed image contains α⁹⁶ by [valuation](valuation.md), so Kᵀ ξ must annihilate that ideal, hence have valuation at least 416. Adjoint reversal preserves valuation, and ξ has valuation at most 128a+127. Bound the three probabilities pₐ by 2⁻¹²⁹, 2⁻⁹⁸ and 2⁻²⁹. The first requires equality of the signed masks, the second equality of their supports. For the third weaken to 32 and use [valuation.py](valuation.py).

For a=3 we can take p₃=1, or .00251 for tests of degree k<16. Here ξ/8 is binary of weight between one and k. Its first sixteen cyclic shifts are independent. Otherwise its rank is below sixteen, so this vector is divisible by α¹¹³. Modulo two every multiple of α¹¹² repeats a length-sixteen word eight times. The extra factor α makes this word even, forcing weight at least sixteen for a nonzero vector. A zero pullback requires the difference of supports to vanish against the sixteen independent shifts, by the singleton sites 0 through 15 in [pack](../StockSource.lean).

Enlarge both supports in this event to the full shell with denominator 2¹⁹⁶. Use orthogonality on the sixteen conditions. Pick sixteen pivot columns in their row space. A combination with j ones at the pivots has full weight between j and 112+j. Thus the probability is at most

    2⁻²¹² Σⱼ binom(16,j) max_{j≤i≤112+j} ([z³¹](1−z)ⁱ(1+z)^(128−i))² < .00251.

This enlargement only counts pairs. It does not change the colex sampler.

## Moment comparison

For the earlier route put uₐ=pₐ+βₐ, and for direct use uₐ=ρ¹²⁸pₐ. For each nonconstant frequency of type a the resulting bound is uₐ^(d/2), with the direct exception excluded. Let Z(h) be the kth moment of the **translated** test Σᵢ wᵢ(2(xᵢ−8)²−43) on independent xᵢ uniform on {0,h,…,16−h}, where wᵢ is 1 on multiples of four and 2 elsewhere. In particular Z(16)=19040ᵏ. As in [dyadic](dyadic.md), this translation gives the test nonnegative Fourier coefficients. Their sum for its kth power over frequencies divisible by 2ᵃ equals Z(16/2ᵃ), by averaging on the annihilator. No monomial uses more than k positions. Thus a bound on the desired kth moment before dividing by 2ᵏ is

    Z(1) + Σ_{a=0}³ (Z(16/2ᵃ)−Z(8/2ᵃ)) uₐ^(d/2) + 2⁻³²⁰ · 19040ᵏ.

The last term restores the entire direct exception. On the example with 904 identical active products in sourcebias every c already has nine active slots excluding tops. Thus the final line, including the twentieth norm of 1235, holds at every p despite an entire cohort with all T₁ products zero.

At a physical column j the second or fourth norm of Yⱼ−4h in weighted40 is bounded by |19264−4h| plus the corresponding two entries here and two [middle entries](fourpositions.md) ([second moments](actual.md)) at their [actual addresses](../columns.md). Use a common good submeasure when invoking the middle entries. This uses triangle inequality only. It does not control correlations of the deviations at distinct p or their simultaneous occurrence with large T₂ energies.
