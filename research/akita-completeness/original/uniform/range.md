# A sufficient L5 range test with exact integer arithmetic

Fix the 7×128 physical cells before a nonce. Each of the 128 output positions per column has the same marginal law on independent inner masks. A signed shift of the entire challenge preserves I, so it suffices to consider one position. In fact the bound below depends only on the absolute values inside each cell, and these are merely permuted by signed shifts. There is no assumption that the coordinates of one filtered mask have independent signs.

## The row comparison

For one row and column, let X be the scalar contribution and let μ,ν be the respective laws of |X| for the raw and inner shells. Both underlying signed laws are symmetric. Both have second moment v=(31/128)Σ aᵢ² where aᵢ are the 128 physical coefficients in that cell. For the inner case this follows from exact covariance. Since P₀(I)≥α=1423/2000, the measure μ−αν is nonnegative, has mass 1−α and second moment (1−α)v. Thus for every nonnegative function f on nonnegative integers and every affine function ℓ,
```
α Eν f(k) ≤ Eμ max(f(k),ℓ(k²)) − (1−α)ℓ(v).
```
Indeed the right hand side majorizes αν integrated against f by separately majorizing the contribution from μ−αν with its integral of the line. No convexity of f is needed. A negative correction can be avoided by choosing ℓ=0.

Maintain g(r) bounding the probability of a signed partial sum at least r. Initially g(r)=1_{r≤0}. For the next row symmetry and independence allow the function
```
f(k)=(g(r−k)+g(r+k))/2.
```
Apply the comparison to get the next g(r). For r>0 symmetry always permits min with 1/2. Only r=1,…,3800 are stored. For nonpositive r use 1. For r>3800 reuse the upper bound at 3800 by event inclusion, regardless of monotonicity of the numerical table. The line is chosen near the values of f at two neighboring magnitudes bracketing √v. Choose the two indices by taking floors of .779√v and 1.218√v, increasing the second if necessary to make them distinct. The implementation uses only integer comparisons. The argument works for every line.

For each column j the resulting gⱼ bounds tails of one signed output scalar. The range cost in the inner law is at most
```
R=128 Σⱼ(gⱼ(2016)+gⱼ(2081)).
```
By uniform.md, when 31E≤1457283367 this suffices for a complete attempt probability ≥1/40 whenever R≤.002937, since .9927(.464/16.5−.002937)>1/40. This replaces the L5 Z and Gram shape tests. It does not remove the range condition itself.

## Integer details of range_exact.cpp

The raw row is sampled by independently assigning each selected index a sign and choosing 31 distinct indices. dp[j][k] counts outcomes of signed sum k on supports of size j among the first n entries. Store only k≥0 and reflect by symmetry. The recurrence for coefficient a adds the old count at k and two counts at k±a for size j−1. Descending j retains the preceding row. Sizes j<31+n−128 can never reach 31. For n≥120 floor-divide each updated count by 2, so the final counts are lower bounds after division by 2⁹. This keeps every intermediate integer within 128 bits, verified using binom(n,j)2^j in audit_range.py.

Take P=2⁶⁰. Put N=binom(128,31)2³¹. Divide the folded lower counts (doubling k>0) by ⌈N/2⁶⁹⌉ and round down, giving integer lower masses in units 1/P. The code checks that their sum is ≤P, then charges all missing probability at the maximum of 1 and both endpoint line values. Thus neither rounding nor dropping small atoms reduces an upper bound.

The CDF grid has scale F=2⁴⁹. Round f upwards. Use the integer-valued line off+slope·k² in these units with |slope|≤2³⁸. Its range in absolute value on [0,1984²] is ≤F+2³⁸·1984²<2⁶¹ because it is anchored at one f value. The raw weighted sum including the residual is ≤P·2⁶¹. Round its division by P upwards before computing the comparison bound. With m=128·off+31·(Σaᵢ²)·slope, the next CDF numerator before truncation at F/2 is
```
ceil((2000·128·ceilRaw−577m)/(1423·128)).
```
All arithmetic bounds are checked by audit_range.py. Assertions must be enabled. Compiling with GCC or Clang requires support for __int128.

## Running

From this directory run
```
c++ -std=c++17 -O3 -Wall -Wextra range_exact.cpp -o range_exact
./range_exact /path/to/runs/iid*/L5_n0_input.i8 > recorded-range.log
python3 -B audit_range.py recorded-range.log
```
Each input is exactly 114688 signed bytes, interpreted row-major in 896 cells of 128 entries. The first output field is energy. The next six integers divided by 2⁴² are upper costs for the source and for real radial scalings increasing energy by 2%, 4%, 6%, 8%, 10%, respectively. To accommodate scaling by √b replace each integer threshold U by ⌈U/√b⌉, computed by integer comparisons. The scaled values concern the two excluded endpoints as real thresholds. The scale experiments evaluate the estimate outside the measured data and do not assert that scaled sources are recursively reached.

For a separate test independent of the recorded inputs, run `python3 -B synthetic.py` then `./range_exact num*.i8 > synthetic.log` and `python3 -B audit_range.py synthetic.log`. These are fixed arrays of test coefficients near the L5 energy boundary, with 32 single digits and 48 sum/difference pairs per occupied cell in arbitrary order. Only their multiset enters the test. The number of occupied columns changes. They are neither samples from the prover nor a probability model for its states.

## Measured effectiveness

The two batches in first_range.csv and second_range.csv contain a run name, source SHA-256, energy and the six upper costs. Run `python3 -B audit_range.py first_range.csv second_range.csv` to check the source hashes against those of the separate Fourier evaluation and summarize the recorded costs. The raw coefficient files are needed to recompute the prices. The table rounds up.

| Relative energy | Maximum bound R | Sources with R≤.002937 |
|---:|---:|---:|
| 100% | .000717 | 96/96 |
| 102% | .000965 | 96/96 |
| 104% | .001309 | 96/96 |
| 106% | .001726 | 96/96 |
| 108% | .002293 | 96/96 |
| 110% | .002963 | 95/96 |

For each source, rounding its exact multiplier to the first tested energy at least S/31 gives a maximum bound below .002089. Event inclusion justifies the same range bound at the exact multiplier. These stress checks concern the range component alone. More intense sources need the separate energy condition.

The independent synthetic layouts show why the separate range test still matters. For 84 occupied columns and energy 47,008,535 the upper bound is below .001491. For 76 occupied columns and energy 47,005,175 the computed upper bound is .005829 rounded up, insufficient to certify the desired probability with this uniform fourth moment. Failure of a sufficient test gives no lower bound on actual failure. No frequency of good or bad histories follows.
