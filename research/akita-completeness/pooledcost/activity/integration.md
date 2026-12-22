# Integrating the event estimates

At each passing L0 draw fix the early choices independent of setup. Keep its original mass, which will be integrated only at the end. Use the conditional first-passing comparison of activation.md through L1, keeping the densities for each test until that test is applied. Concretely for a nonnegative upper envelope restricted to the local good event, its reached integral at this fixed L0 draw is bounded by 251/250 times its raw L1 integral over the original setup, retaining that good event where needed. The reached weight itself is never replaced on a signed polynomial. The comparison applies to the nonnegative upper factors or squared quantities that bound it. Stop and discarded outcomes are padded by zeros. If exceptional mass is integrated across early draws, use the joint bound on the earlier comparisons as in activation.md.

Let K be the number of live rows in 0 through 64 and k_r the counts in each class modulo eight. The counts are bounded by 9 in class zero and 8 elsewhere. For each choice of K, for each degree and for each of all-side and ordinary-only weights, compute the upper moments of phases.md. The sources used in a 64-cell group can include its guaranteed late rows and 0, 1 or 3 extra early rows whenever that class has enough. Keep the smallest bound over the possible additions at each class. The price of all groups in class r is nonincreasing in k_r. Maximize the sum of the eight contributions over the counts with sum K by adding one class at a time, keeping the best value at each partial sum. This is moment_grid in cert/measure.py. It upper-bounds each needed moment without assuming the same maximizing count vector at different degrees. For an interval of K values use its lower endpoint for these costs by monotonicity and its upper endpoint for the high resources. For the harmonic remainder and high-address carry no early additions are needed.

## Mean at an event of given mass

Use the same physical excess R_j, with zero on a failure, as in pooledcost/separate/prices.md. The pass inequality is from pooledcost/separate/response.md and high.md. On the matched sides in mixed.md decompose the low pair as the average of twice one side and twice the other. Use the same averaging for the carried pair. The half-sum at this step is exactly the physical pair, including when the order of the two contributions differs at the two addresses. Convexity of the positive sixth power applies to that half-sum. The opening, the high correction and its two carry terms are the same for both matched terms.

On an event of mass p, average with normalized weights c_i over all 1,024 matched terms. Combine the sixth norm of the positive part from positive.md, the high correction from high.md, and the small extra high-address carry by the triangle inequality. Write N(p) for the resulting upper norm and C for the total of c_i over the 512 columns. Then
~~~
 a(p) = C N(p)^6/(512·10^26)
~~~
bounds the average of μ on the event. Fractional events are allowed. All bounds used for nonnegative terms on an event of mass p are either raw bounds divided by p, Hölder bounds with the appropriate power of 1/p, or pointwise bounds. The zero-padded event law thus gives the same comparison. The moments of different degrees need not occur on independent events. At p=1 this controls the retained mean. At one fixed L0 choice an upper bound obtained for every possible K also holds without imposing any condition on K.

## From means to X

Use the curve Φ from pooledcost/separate/split.md. Put L at its unique crossing of one and z=min(μ,L) on retained outcomes. Its fee is Φ(z), a nonnegative linear combination of positive parts (z−x)₊ with x equal to zero and to the knots strictly below L. The coefficients are the first slope and the successive slope increments. For a positive part take the event z>x. For a decreasing grid p_i beginning at one, if its mass lies in [p_{i+1},p_i], its z-integral is at most p_i a(p_i) by enlargement. Its average is at most b_i=min(L,a(p_{i+1})), by restricting fractionally to that smaller mass. For the last interval to zero use b_i=L. Thus this hinge expectation is at most
~~~
 max_i p_i a(p_i) (b_i−x)₊ / b_i .
~~~
PooledCost.EventSegments.combine proves this step on finite rational lists. The upper estimates use rational outward rounding. In cert/measure.py the calculation is clipped. The mass list in cert/observations.py uses p=(s−j)/(s·2^k) for 0≤k<14 and 0≤j<s/2 at the even subdivision s shown in the logs. The maximum extends through the last segment, with no unpriced tail. After bounding the fee at fixed L0 and early choices, integrate them with their actual mass at most one. Add one part per billion for all discarded prefixes since the fee is clipped. In the separate linear joint-event calculation the loss enters the original probability inequality directly. Neither calculation bounds Y.

## Block 29 without a live row-108 half

When this half is inactive the ordinary opening estimate need not hold for block 29. In the probability comparison only, give its eight columns j=232 through 239 the same treatment as class 4, keeping all other columns fixed. This applies the point block argument of pooledcost/balanced/opening.md for band 1, using the same point and fixed-word exceptions as in prices.md. These eight columns have the same four image energies, opening placement and binary cap as class 4. Define μ', A', X', Y' by the class-4 formulas at those eight columns. Thus the μ' expression removes the opening there and increases the weight from 257 to 347. The ordinary counts become 80 and 136, and the total class-4 count is 24. This is a changed upper comparison for a single event of the original experiment. It does not estimate the original X when the half is absent.

For each of the nine comparisons let Δ=8(d_4−d_1)/512 using its own intercepts. The unchanged retry calculation gives p(d−Δ−aA')≤λμ'. On the interval with original selected triple (λ,a,d), let x be its right endpoint. Then Δ/(d−a x)≤η, where
~~~
 η=2006466495/61799518637 .
~~~
The same holds at T using the smaller rounded final d. This arithmetic is in cert/surcharge.py using the original interval choices and intercepts. Hence (1−η)p≤G(A')μ' for A'≤T. Above T apply the final comparison and p≤1 to obtain
~~~
 (1−η)p ≤ G(A')μ' + (A'−T)/D .
~~~
The original additive split and clipping apply with (1−η)p on the left. The resulting probability bound is 10^−9+(200/199)(1/65536+(X'+Y')/(1−η)). For a prefix restriction A'≤x≤T replace X'+Y' by G(x) times the retained μ' integral. All image fees must still be bounded under the reached weights.

## Direct recovery of the original block 29

The following step concerns the original X and μ, even when row 108 has no live half. Use the changed weights in the preceding calculation as one upper contribution and add a bound on the full original contribution of columns 232 through 239. This drops no column of the original sum. The extra nonnegative term makes subtraction unnecessary.

At fixed masks, let B be the sum of the three pair energies less 19864, before the opening. On an L2 pass the convex increasing test of the opening is (B+O−4816)_+^6. On failed masks the contribution vanishes. The bound 80000^6 on the whole test follows from 3·28672−19864+9520<80000. On retained fixed-word observations use the comparison of fourword/README.md to bound the point mean by the corresponding reference at density ρ=(2^32/q)^4, plus 9·80000^6/(2q²). The centered reference opening is
~~~
 V = 56 sum_{i=1}^4 u_i² −4816
~~~
for independent balanced uniform digits u_i. This applies to one opening at a time. It does not assert that the actual eight openings are independent. The test is bounded on the physical opening range, so the point comparison precedes the polynomial majorant. Its reference V is independent of the raw masks for this calculation. All its first six moments are nonnegative, checked by exhaustive summation in opening4.

For that reference use the main comparison of positive.md, now with
~~~
 Q(y)=E_* P(X*+V+y),   g_j=sum_{i≥j}|P_i| binom(i,j) E_* V^(i−j).
~~~
The Q coefficients are checked to be nonnegative for c=0,400,…,7200. Use the real address groups for the sixteen side terms at the eight columns. For each carried address and for the high-address carry, group by 64-position T1 half, number of retained late rows and number of available E1 cells there. Within a resulting group use N equal to its size. All weights here are equal. Take no early additions on this small set. For both low matches the earlier Y digit plane is one, as checked by groups. Use the worse of H=16,28 in the two-block comparison with the same D′. For the high correction take the worst of the existing high layout bounds without any inactive-row credit.

Multiply the resulting norm to the sixth power by ρ, add the point comparison error and multiply by 8·257/(512·10^26). Add this to the other event ceiling before applying the hinge integration. This gives the entries direct in cert/last_column.py and cert/ordinary40_last.py. The alternative entries are separate estimates for the changed numerical prices. Only direct entries are used for the bounds on original X.
