# Scalar inequality for the Gaussian count estimate

Use the notation of [countlift.md](countlift.md) with h determined by a,N,c, and let u₋ be the grid point preceding u, taking zero if none. For all real y and a standard Gaussian Z,

    E h(y+u Z) ≤ .020+.048 u₋⁴ + e N y²/2.

This suffices there since r²≥u₋⁴. Run [countheat.py](countheat.py). The finite check uses integers and rationals. Floating point is used for display only.

## Interpolation

Set q=a exp(−c/2) cosh z and p=q/(1+q). The second derivative of v(q) in z divided by v(q) is

    (1−2p)(1−tanh² z)+(1−6p+6p²)tanh² z ≤ 1.

Since log F is decreasing and convex, with logarithmic slope in [−.63,0] by [quartic.md](quartic.md), this gives h″≥−.63. Also −1≤h≤3. For the lower bound use v(q)≤1/4 and 4v(a)≥.64 in the slope estimate. The upper bound follows from F≤1 and the checked lower log at N v(a).

The checker uses nonnegative y by symmetry and only needs y≤24 by the displayed upper bound and the check at 24. Put d=u/20. At each grid point y=jd through the first at least 24, interpolate h(y+u z)+1 linearly in z on [−6,6] with step 1/20. The error from above the chord is at most .63d²/8 by the lower second derivative. After averaging, interpolate the difference between the left and right sides in y. This costs at most (.63+126 e)d²/8 in addition. The checker reserves both errors and another .000001 for the tails.

The triangular interpolation weights integrate against exp(−z²/2) on [−6,6], divided by its integral there. This smaller denominator gives an upper bound for the nonnegative shifted integrand. In primitive() the alternating Taylor sums for exp(−z²/2) and its primitive from zero through degree 120 in z²/2 have error at most 6·10⁻³⁶, by the checked last term and decreasing tail. Each weight before normalization uses differences of those values with coefficients at most 120, using −exp(−z²/2) as the primitive with factor z. The checker adds 10⁻³⁰ to each and subtracts 10⁻³² from the denominator. The latter exceeds two and exp(−18)<10⁻⁷, so the omitted shifted integral is at most 4·2·10⁻⁷/(6·2). Weights are rounded up at scale 10⁹.

## Log values

Use fixed precision U=10²⁴ internally. On a grid from zero to 32 in steps of 1/128 sum the I₀ series through term 100, repeating that term for the tail by the ratio bound. Round each recurrence step up in units 1/U. Each such error contributes at most I₀/U to the final sum since every subsequent multiplier product is bounded by the corresponding series term starting from zero. The exact term 100 is at most 16²⁰⁰/(100!)²<1/U. Hence the upper sum has relative excess below 205/U.

After extracting a power of two with exponent at most 50, round the mantissa up at scale U. For a mantissa m in [1,2] use twice the odd series for arctanh at (m−1)/(m+1) through degree 47. Its omitted tail is below 1/U. Rounding the argument and successive powers down at scale U costs at most 3/U per power, by induction since the argument is at most 1/3 and each next power multiplies by the squared argument. Including division rounding, the 1000/U added in uplog() more than covers the errors. Thus the table rounded up at scale 10⁹ is above log F and exceeds it by less than three final units. The checker uses the next grid point less three units as a lower bound at the reference variance.

For the other variance, positive() bounds exponentials on [0,4] by the positive series through term 60 and the same sum with the last term repeated. Iterating bounds on exp(d) gives intervals for twice the hyperbolic cosine. Use lower endpoints in the numerator and upper endpoints in the denominator of

    N v(q) = N a cosh z exp(c/2)/(a cosh z + exp(c/2))².

Evaluate the decreasing log F at this lower argument using the upper table and a chord by convexity. Round up, subtract the reference lower bound and add one before applying the weights. The resulting integers are positive and below five times the scale. The checker performs the weighted sums by multiplying two integers in base 2⁶⁴. Each convolution coefficient is below that base by the check on the weight sum, so there are no carries. Symmetry of the weights locates the first desired coefficient at twice the radius. The comparison rounds the constant and quadratic terms of the target down separately.
