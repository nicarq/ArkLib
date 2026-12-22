# High correction on the actual side pairs

Use the pass inequality of pooledcost/separate/response.md without changing any center. At a fixed reached prefix put
```
 h=6405/32+(2267/2150400)U,    a≤(601/4300800) sum R_i .
```
Here U is total input energy over the 60 cells on the two high addresses, and R_i is the spectral resource of a cell as in highcost/high.md. On the original common masks the sixth norm of the centered high quadratic is at most 2.48456a+2.90403 by pooledcost/edge/README.md. It suffices to price the positive part of h−600 and add 5/4096 times the sixth norms of the high-address low and sixteen times its carried pair. For that last addition use twice a single low side, and twice a single carried side using its own addresses, with the same projections as before. No comparison with the joint law of the high and principal addresses is necessary.

## The eight middle L1 inputs

A scalar of the earlier carried digit is y(z)=floor((z+8)/16) reduced to the balanced interval. At h active T0 slots in the earlier column, the following calculation bounds both the raw sixth norm of the energy and that of its deviation from 4816. This is a marginal comparison. Even coincident images are allowed.

In the energy power combine repeated sites, on each site using powers of y² or of y²−21.5. Both are independent of the parity for z=2i+p. Use the 128-point real transform at phases π(2i+1)/128 as in pooledcost/sixth/paired.md. For m nonzero labels let r be the maximum number in any of the 16 lanes of eight consecutive times. Retain the h distinct L1 mask rows and take Hölder over their setup-dependent absolute sign envelopes. For each one-slot marginal omit shifts that read the top plane. This loses at most 23 positions because the time span is at most seven and the top plane occupies an interval of 16 positions per lane. The retained shift weight in units of .245 is at least 101 or, for a top-free slot, at least 124. At least max(h−32,0) slots are top-free because each of the eleven slot offsets occurs four times and three offsets are top-free. A fractional vector of retained weights between zero and one of sum at least W may be reduced to a convex combination of indicators of size W for integer W. Hölder then permits the worst such subset.

On that slot's enlarged native grid the lower digits are independent. One digit is used at most r times. Apply independent-coordinate Hölder to the retained shift factors as in phases.md. For one shift the nonnegative auxiliary Fourier law u now corresponds to
```
 exp((.245 h r/4)(cos(2πx/128)−1)).
```
The m inputs at that shift are distinct lower digits. With ψ_8 the absolute transform of a uniform width-eight digit at frequency over 128, integration and Hölder on u give the label factor
```
 [sum_j u_j ψ_8(j k)^m]^(W/(r m)),
 W=101+floor(23 max(h−32,0)/h).
```
The h-th root over slots is included here. The marginal enlargement and selection fit τ. This calculation is the one-slot adaptation of earlierenergy/earlier.md. It does not assert independence between different T0 labels.

For a signed deletion keep the actual raw L1 signs. At every positive scalar power through six the real coefficients at frequencies 1 through 15 have sign (−1)^k for both centers, checked by directed intervals. The constant coefficients are nonnegative. Delete the terms with odd sum of frequency magnitudes when each magnitude is at most floor(16/m). Their total magnitude is at most 16. Each L1 coefficient has absolute value at most four, so all the sign cosines are nonnegative. Parity is fixed at given supports. The remaining phase has argument of magnitude at most 16π/128. Thus the deleted contributions to the real expectation are nonpositive.

cert/resources_bound.py multiplies the exponential generating rows of the 16 lanes, four of weight one and twelve of weight two. It tracks the total number of nonconstant sites and the maximum per lane, and parity for the subtraction on a downward-rounded version of the same upper factor grid. For illustration, the sixth-norm ceilings for raw energy at h=21,25,30,35,40,44 are 6757,6404,6047,5748,5483,5325 respectively. The centered ceilings are 2861,2522,2174,1872,1587,1401. The eight physical columns are spaced by 32, hence the lists of 44 T0 labels are disjoint. Maximize the sum of eight bounds with total deficits at most D by the dynamic program carry_total in cert/resources_bound.py. R_i≤8U_i and R_i≤103000 are used with these bounds.

## The remaining resources

The counts are the shape function of earlierenergy/old_cells.py plus 26 T1 cells. All T1 entries through row 108 can be charged by separate marginals or zero. The eight earlier low inputs with at least 25 active slots use the original fixed-test bound with δ=2^−61 in pooledcost/dependent/powers.md. Their spectral moments and the T1 bounds use pooledcost/priced/activity.py. A low cell with grid upper raw moment v_r, including τ, has upper raw moment v_r + δ sqrt(τ v_(2r)). When needed the cap supplies the higher moment. Use the same comparison for (U_i−t)_+^6 with its exact grid mean and deterministic cap. The T1 comparison needs no additive bias.

When d<40 in activation.md at most one low input has fewer than 25 active slots since two would cost 40 deficits. If d<20 all eight pass. For the individual support tests use the calculation below on all eight. For the dense cases use it as needed on one input at h=44−d. The individual support test takes h on each input. In the latter case use the eight carried-resource bounds at the same h.

Write ε=max_K B_K(h) from lowtest.md. Every nonconstant logical character has absolute conditional bias with setup mean ≤ρε. The independent balanced-grid bound on (U_i−4816)^6 is the exact centered moment from the histogram in pooledcost/separate/eight.py. The absolute sum of the normalized coefficients of a single centered digit square is at most 64. Therefore add ε(224·64)^6 to that moment and multiply the result by τ. For R_i^6 use Jensen on the spectral average, so the comparison on the uniform grid needs only the twelfth moment of an evaluation. Its upper value including τ occurs in the dense E1 bound below, from which no error need be subtracted. A single digit has Fourier mass at most 20 on the 16-grid. Indeed the mean has magnitude 1/2 and the k-th nonconstant magnitude is 1/(2 sin(πk/16)), by the finite geometric sum. The coefficients of an evaluation at a unit-circle root have absolute sum at most 224 in the logical digits. Hence add τε(224·20)^12 to the spectral bound. The two Fourier masses are checked in proxy. The comparison uses one cell at a time.

For a dense E1 cell use the spectral estimate in earlierenergy/dense_e1.py at m=6. Jensen over the 64 roots gives R_i^6≤mean |x(ζ)|^12 directly. For (U_i−4816)^6 use the corresponding independent-grid centered moment and the Fourier error 11(224·1200)^6/q^4 by earlierenergy/earlier.md. For every row excluded by activation.md move one dense count into the general E1 class whenever its residue occurs modulo 16.

For any other E1 or earlier high input use the scalar hinge estimates of pooledcost/highpair/proof.md and R_i≤8U_i. For E1 at squared threshold j² use the balanced digit hinge mean times 2^32/q plus 64·11/q^4. For the high digit use the fair-sign even moment comparison with coefficient energy 54560. For j=0 use (83776+3·54560)/126976. At j≥1 use the minimum over 1≤r≤30 of
```
 (2r−1)!! 54560^r max_{j<l≤8} (l²−j²)/(256l−136)^(2r).
```
A failed earlier high decomposition can be extended by zero. To convert any of these scalar estimates to an upper bound for (U_i−t)_+^6, first apply weighted convexity using the sum of weights 224. Interpolate (224x−t)_+^6 on x=0,1,4,...,64 and use its nonnegative slope increments with the respective hinges. The binary and unrestricted suffix caps are those of the cited shape calculation.

## Positive excess in the height

For event mass p every raw sixth bound gives a norm by division by p and an upper sixth root, clipped by deterministic caps. For any chosen centers t_i between zero and caps c_i, the triangle inequality gives
```
 ||(h−600)_+||_6 ≤ (6405/32−600+ξ sum t_i)_+ + ξ sum ||(U_i−t_i)_+||_6,
 ξ=2267/2150400.
```
For a group with aggregate center t, cap c and upper sum of positive-excess norms e, increasing all centers by a fraction α of their respective gaps to the caps changes the upper sum to at most (1−α)e. This follows pointwise for each positive part. The calculation spends any available slack in decreasing order of e/(c−t), allowing a fractional last group. This is an estimate with chosen centers; optimality is immaterial. Also retain the deterministic upper ceiling 508 on the positive excess. The spectral sum and positive excess are added for each physical layout, then combined across the 512 columns by their weighted sixth norm.


## Inactive early rows

The preceding bounds are valid with every early S1 row given its full individual resource estimates. The 65 early rows are fixed by the L0 draw and early choices. An inactive one has exactly zero T1 and E1 cells. Each active early row i may contribute one E1 cell to the high pair at w=171(j−2) mod 512 when i mod 16=floor(w/32). It may contribute one T1 cell when i mod 4=floor((576+w)/128) mod 4. These tests and the counts in each shape are asserted in exposures. This zero credit is taken only from the linear spectral resource. The positive height bound remains valid unchanged.

At a fixed event mass let M_j be the sum of the spectral and height norm bounds before the credit. Let B_j be that sum after subtracting every early T1 and E1 spectral contribution. Both are nonnegative. Write u_ji for the spectral addition of row i at j. For an active set I the bound on the sixth moment at this column is at most
~~~
 B_j^6 + (M_j^6−B_j^6)/(M_j−B_j) · sum_{i in I} u_ji .
~~~
This is the chord of the increasing convex sixth power on [B_j,M_j]. When the endpoints agree there is no addition. Sum with the column prices c_i. For any fixed number K of active rows, take the K largest total weighted increments across columns. This gives allowance_at in cert/resources_bound.py. No probability on I is used.

## Additional support cases

At d from 37 through 43 in the wide calculation impose at least 13 active slots per column separately. Use the dynamic program for the eight carried cells with this lower bound also imposed. At d≥40 allow two of the eight low cells to use the weaker proxy at h=13. Three would require at least 60 missing labels. The other six qualify for the original 25-slot estimate.

For the concentrated case use one low and one middle input at their deterministic spectral and centered-energy caps. In the seven others of each plane the low inputs qualify for the 25-slot comparison and the middle inputs use at least 37 slots. The scalar 101 in cert/resources_bound.py identifies this comparison. In the individual support tests the negative of h identifies the minimum used for every one of the eight low and eight middle cells.
