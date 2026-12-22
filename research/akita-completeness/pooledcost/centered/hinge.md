# A positive part after summing the remaining images

On the same original reached law use all 198 covered images from shifted.md. Let

    r = h Σ_(remaining 102) z_i,       T(t) = ∫ 1_{x_D < .99} min(17/4, t r₊).

The sum is taken before the positive part, retaining cancellation among the 102. For each slope below,

    ∫ m(x_D) ≤ B(t) + T(t).

These bounds require no distribution hypothesis on the remaining positions. Those positions still need a tail estimate to use the lines at small cost. They also imply the weaker bounds B(t) + t R for the R of shifted.md.

| t | B(t) |
|---:|---:|
|5|1.146617752|
|5.25|1.080684814|
|5.5|1.051428874|
|5.75|1.037772389|
|6|1.022620284|
|6.25|1.013676709|
|6.5|1.011146397|
|7|1.009750475|
|7.5|1.009621464|
|8|1.009856586|
|9|1.010684844|
|10|1.011679106|

## The shift

Take s = 1−5/t and j = 1+3t/5. Then

    m(x+u) ≤ 1+x+(t/5)x² + j(x−s)₊ + t u₊.

Through s the quadratic covers the reciprocal by the residual (t/5)(s−x)x² after multiplication by 1−x. The extra line j(x−s) makes the difference above the chord 5+t(x−.8) exactly (t/5)(x−s)². That chord covers the reciprocal from s to .8 and covers five thereafter. To extend to a positive shift up to .8 use the chord between the starting value and five. To shift beyond .8 use five. A negative shift is harmless for the increasing reciprocal followed by a cap at five, which itself dominates m even after the .99 drop.

Average the local normalized centered variables X_i over weights u_i. Give each covered position weight 1.79 times its original weight and split halves in the original proportions, scaling both centered contribution and weight together. Take X_i = h z_i/u_i and put unused mass at X=0. Even the maximum sum of selected weights is below .995038. HingeReserve.bound and combine prove the shift and averaging inequalities, using ShiftedReserve.segment. Write

    A_i = 1 + X_i + (t/5)X_i² + j P_i,

where P_i is any nonnegative upper bound on (X_i−s)₊. Every A_i is at least 3/4. For the known images put possible rounding and zero-convention errors into an additional nonnegative term e at the level of x, as in shifted.md. Thus m is bounded by the average of the A_i plus t r₊ + t e. Since m ≤ 5, the part t r₊ can also be replaced by 17/4. On x_D ≥ .99 we can omit this part entirely. These are pointwise statements before comparison or integration.

## Three polynomial bounds for one hinge

For x on the scalar grid apply these offers before the corresponding comparison, choosing by grid moments only. All coefficients are rational.

1. For b positive, (x−s)₊ ≤ (x−s+b)²/(4b). Take b just above the root mean square on the grid.
2. For v ≤ x + e′, e′ ≥ 0, write P(x)=(x−a)(x+b). At a test point z set m₀=2z+b−a and d=P(z)−m₀(z−s). If m₀ and d are positive, then (v−s)₊ ≤ P(x)²/(4m₀d)+e′. Indeed for x≥s the tangent m₀(x−s)+d is positive and its square dominates 4m₀d(x−s). Here z=4s/3. The choice of roots fits a quadratic to the first three grid moments and rounds its discriminant root upward, retaining only choices with both sign conditions. For a residual use v=X_i, x the scaled old quadratic surrogate and e′ the corresponding scaled sum of k J². For a known group take x=v=X_i, e′=0.
3. For the known groups only, set y=X_i−s and use

       y₊ ≤ y + (y−a)²(y−b)²((y+a+b)²+ab)/(4(a+b)³ab)

   for any positive a,b. Replacing y by −y in the second term alone gives exactly the whole right side. The choices in hinge.py use the first three even moments of y to fit a quadratic in y², and take rounded positive square roots of its roots.

HingeOffers.square, quartic and shifted prove these bounds. The comparisons use only the original grid moments of a whole group or of one half, or the degree twelve residual calculation of pricing.md. The selected residual offers read at most twelve scalar words per monomial. The second offer never takes a fourth power of the original quartic.

## Integrating

The combined estimate on a comparison slot drops the constant 3/4 first. The rest is nonnegative on every grid point. On structural zeros take A_i = 1. Every reference mean before density covers one. Apply the original density and d′=1.000421 to the nonnegative part, then subtract 1/4 times the slot weight. Add the results to one. The resulting expression also covers a reached subprobability, since the global constant 3/4 and the unused weights at X=0 are nonnegative.

Use the same local comparison rules as shifted.md. For the 140 exact-grid terms take the smallest reference of the three available offers on each fixed placement and then the maximum over allowed placements. Allow five times 2^(−190) for any accidental inactive convention on nonzero sources. The total optional rounding shift of the split rows costs at most t·64h.

For the other 58 positions include a charge t h |a(−4816/400)|/1000 for each zero plane, tested by the first six corresponding digits vanishing. The nonnegative indicator costs at most 16^(−6) on the grid and has Fourier mass at most 2200⁶. No nonconstant frequency in it is confined to one sign. Add the charge to the same test before computing the full and restricted bounds. A structural zero needs no such correction.

For the 22 newly covered rows minimize the total including both Fourier fees from pricing.md on each allowed slot and band, then take the largest possible sum within each block using its designated count. For the 36 windows the same method of choosing the offer is permitted, though only the grid part is used for each selected offer. On these windows the comparison fees apply to the new test divided by the **old** slot weight. The full mass for each such unweighted test is below 2^75. Its two-sign mass is below 7.775, less than 48. The sum of the full masses with the original weights, ten physical choices and early selection is below 4543603791770585581285, less than the earlier ceiling 30537415881180805870270. Thus the comparison and exception fee 140 ppb of shifted.md is again enough. Charge five times that amount for the multiplier. The column totals and full arithmetic are in hinge.log. Only the table and the reduction are asserted, with no value assumed for T(t).
