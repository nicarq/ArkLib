# Two columns of the same earlier image

Use the setup comparison of activation.md. For a physical column j, match its low-side address p=171j mod 512 to its carried address v=171(j−1) mod 512. Match the two translates by 512 as well. Write X for one centered low energy and Y for one centered carried energy in this note. The two sides add up to the mean of 2X+2Y at the two matches. All extensions to failed L2 draws use the actual integer convolution followed by balanced residues.

## Paired T0 slots

On each of the four blocks b below 12 with 1024b+p=48c+k and 0≤k<16, the earlier X source is a low L1 cell. The input at 1024b+v is in column c' of plane d in 0,1,2. The offset v−p is −171 or +341. In the first case c'=c−4 and in the second c'=c+7. For fixed p the four c values differ by multiples of 64 and the same d applies to all four.

Run through all S1 rows with entries c and c' from the same T0 label i. For −171 this gives H=28 choices and for +341 it gives H=16. The two slots in one row have offsets u,u' in the same eleven-slot interval and the plane groups used in their construction are disjoint. Indeed they consist of 8u through 8u+7 and 8u' through 8u'+7 grouped by integer division by eleven. Thus for an active i the needed native word sets are independent on the true marginal, since a single active T0 image is uniform. This assertion uses no conditioning on any other image. The four lists of H labels are disjoint. The forward enumeration and all addresses are checked in cert/observations.py.

Take h active matches in one such list. Let y be any nonzero character on the 128 logical X inputs modulo 16. In the same test allow an arbitrary additive character on the 128 *integer* L1 response coordinates used for the input at v. Average this joint character first over raw L1 masks at fixed setup, then take absolute values and average over setup. Its bound is
~~~
  ρ · B(h,K),    ρ=(2^32/q)^512,   B(h,K)=64 H_K U_K(h)
~~~
where K is the maximum order of a tap of y. The H factors in order K=2,4,8,16 are 1,1,2^16,2^144. Use the two-product U of pooledcost/dependent/powers.md.

To verify the extension to arbitrary added characters, keep only the h L1 mask factors at fixed setup. Take Hölder with exponent h even when the h images are identical. In each retained row freeze the disjoint Y native words. They add fixed angles in the cosine means for the original signed colex support. Use a primitive lane of order K, of tap span at most seven, as in the cited proof. Its 127-shift density costs at most 64 H_K on the enlarged grid. The remaining lanes give translations. Arbitrary real offsets are valid in the two-product inequality. In particular the average of the h-th power of the affine cosine factor over a subgroup is maximized at zero offset because its Fourier coefficients are nonnegative. The grid enlargement costs at most ρ once after Hölder. Keep the bound 1 when preferable. A slot comparison may also use its j-th power for j≥h by Hölder. Replace the bound B by the minimum of its original value and B(j,K)^(h/j) up through j=14 in this calculation. Since ρ≥1, this still costs at most ρ.

## Fourier analysis of the earlier Y source

For a carried harmonic of positive frequency k let L_d(k) be the Fourier mass of z ↦ exp(2π i k d_d(z)/256) in the integer response z modulo N=16^(d+1). Here d_d is digit d of the balanced expansion. Writing the input as digit d times 16^d plus the consecutive interval of lower digits gives
~~~
 L_d(k) = sum over 0≤j<N of
    |sin π(k/16−j)| / [16 |sin π(k/256−j/16)|]
    · |sin(πj/16)| / [16^d |sin(πj/N)|].
~~~
The second factor at zero equals one. Only k=1,2 are needed. The sine grid of order 8192 uses eleven half-angle square roots from cos π/2 and the cosine recurrence with outward integer intervals. cert/observations.py rounds each sum up in thousandths. Negative labels have the same mass. This calculation uses a periodic extension of the last balanced digit across L1 failures.

## Two L2 blocks

Consider a label a≠0 modulo 16 on the low outputs and s carried frequencies of absolute magnitudes k_i in 1,2, allowing repeated positions. Their common conditional L2 mask mean splits over the actual 30 blocks. Retain the two best of the four blocks above, dropping the others in modulus. Cauchy prices their product by the geometric mean of the two reached second-moment bounds. Each such square is nonnegative. Drop the restrictions and apply the transfer to that square before expanding.

For one block decompose the first 2^98 colex supports into layers. A layer has f free positions drawn uniformly without replacement below n and some larger forced positions. It has weight binom(n,f)/2^98. Randomly expose f−q' free positions with their signs and all forced positions with their signs. Here q' is an integer from 1 through 19, used only in this calculation. The remaining q' locations are uniform in a set of N'=n−f+q' positions and have independent signs. When f<q' or N'<2q' use cost one for the layer. Jensen bounds the square by the average conditional square. The Lean lemma PooledCost.MaskConditioning.freeze covers this step with an arbitrary comparison on the two-copy products, including nonuniform laws on the exposed data.

In a square, let m,m' be the two free signed masks. Only m−m' remains in the exponent. For the X input this gives
~~~
 y=P_pack^T G(a)(m−m') mod 16
~~~
as in lowcost/low_charge.md. In the other input there are at most 4q' occurrences per carried frequency because each of two masks has q' free signs and a packed entry reads at most two logical digits. Fourier mass on the earlier integer response is therefore bounded by L=(product L_d(k_i))^(4q'), including coincidences.

Write u=min v_2(a_j), l the number attaining it, and r=128−ν where ν is the binary order at one after dividing by 2^u. Let C_u(q',l,r) denote the layer-averaged bound on y=0 in cert/observations.py. Put C_4=1. The same argument with one less modulus shows that y of order at most two costs at most C_(u+1), using C_3≤1 when u=2. With u=0,1 and K=2 it suffices that the respective mask supports agree or that their XOR is in the binary ideal of order r. Consequently the reached mean square on this block is bounded by the minimum over q' of
~~~
 τ [ C_u + C_(u+1) min(1,L B(h,2))
          + L max { B(h,K) : 4≤K≤16/2^u } ].
~~~
An empty maximum contributes zero, and the bracket can be capped at one. The factor τ covers the selection and the single enlarged native grid. All terms with y=0 can drop the Y phase completely. For u=2 the code simply bounds C_(u+1) by one. The expression also upper bounds the cost of failed layers, already charged in C_u.

### Collision counts

Use the divisibility implications of lowcost/low_charge.md with the true remaining support size. At u=0 the masks must agree as signed masks, costing 1/(2^q' binom(N',q')). At u=1 the supports agree, costing 1/binom(N',q'). At u=2 each possible binary difference of weight 2j occurs on at most binom(2j,j) binom(N'−2j,q'−j) ordered pairs. Sum this against code(128,r) and divide by binom(N',q')². The ambient binary length remains 128.

At u=3 use the rank of the packed map from binary_low.py. For l=1 the kernel has weight enumerator (1+t²)^48. When l=2 and ν=64 use (1+t²)^16 (1+6t²+t⁴)^16 (1+t)^32 as in the same proof. Otherwise project the kernel injectively to its dimension many coordinates. A projected weight i forces original even weight at least i+(i mod 2). Use this count only after checking that the pair multiplicity decreases on the allowed even weights. The fallback is one. All bounds count ambient differences, so hold for every realization of the frozen positions.

## Recombination

Split the low scalar centered energy into parity ½(−1)^z and the remainder f. Use the exact independent-grid moments of their weighted sums and the one-block collision comparison of lowcost/low_charge.md separately. For a pure degree-r moment at event mass p, the doubled centered sum has upper moment 2^r M_r + sqrt(τ/p) P_r. Here M_r is the corresponding one-channel grid moment and P_r includes the doubled weights. One live T1 half suffices in this step. For a mixed term use f alone. Parity is added by the triangle inequality at the end. In cert/observations.py, lowdigit returns twice the scalar and mass uses the partitions of the factors by distinct physical sites. At fixed u,l the enlarged absolute weights allow a fraction at most
~~~
 (code(128,ν)[l]−code(128,ν+1)[l]) l!/96^l
~~~
at that ν. This follows by using the maximal normalized site weight 2^r/(32+96·2^r)≤1/96. Fill at the largest collision bounds first up to total one. Apply the same calculation to the conditional square charges.

Approximate the carried scalar by either −26.11 cos θ or −26.11 cos θ + 6.65 cos(2θ), where θ=2π(z+1/2)/256. Bound the remainder separately as in phases.md. For a low degree i with nonzero output label and carried degree r−i>0, sum the absolute low weights times the comparison above. Sum over all ordered choices of the carried harmonic indices with their absolute cosine amplitudes, using the doubled site-weight sum 448 for each carried factor. Add binomial coefficients and the common τ. This gives dev for one block with h active matches. The zero low label contributes its exact grid moment times the unaltered signed carried moment, with no independence premise.

For the two best active counts h1≥h2 among four blocks, h2≥H−floor(D/3) and h1≥max(h2,4H−D−3h2). Discard extra active labels. Cauchy over the common Fourier terms bounds the total error by the square root of the product of the two dev sums. Take the maximum over possible h2 and divide by p on event means. This is the computation in sharper in cert/observations.py. The selected blocks depend only on M and the addresses. Neither this calculation nor the signed carried comparison resamples a mask for a different channel.


## Weighted allowance for missing pairs

Use D' from activation.md for the pointwise bound in the preceding paragraph. For a group of p with common H,d, let D_p be the actual number missing among the 4H labels in the four lists. Weight each p by the charge at j=3p mod 512. Sum the weights of all lists containing each fixed label i. Sorting the resulting 1,024 weights and summing the largest 43 bounds the weighted sum of D_p because at most 40 labels are missing globally. Here 43 is a conservative allowance and the smaller D' is used only as a local cap. Divide by the group's total weight and clip to D' to get an upper mean u.

For each x=0,…,D' obtain the upper charge at D_p=x by the preceding maximum over the top two counts. For the weighted group, take the largest of the values at integers through u and the values of chords between integer arguments bracketing u. Indeed on the probability simplex with one mean bound, a vertex uses one point, or two points with that mean bound tight. This proves the weighted calculation convex in cert/observations.py. Sum the groups with their weights, divide by twice the charge sum and divide the error by the prefix event mass.

## Isolated contributions

At a matched block a sufficient test for an isolated slot is that c meets an active label i in S1 row r and that position 256r+c' is in a missing T0 label. It contributes exactly zero to the whole earlier response at c'. This uses neither observed zeros of setup entries nor a test on passing outputs. Assume each p has at least two of its four blocks with at least e such slots on distinct r within each block. The choice is made before seeing setup.

In each marginal square retain the full L2 signed masks. Given the setup and other earlier masks, the Y phase is constant in the e earlier masks. It may be discarded after their integral, with modulus one. For nonzero y the remaining bias costs at most τ times max_K min_{j=e,…,16} (min(1,B(j,K)))^(e/j). For y=0 charge τ times the full-mask collision upper bound repeated(u,l,2) from middlepartial/low_projection.py, with the same weighted allocation over the binary vanishing orders as in the pure calculation. That routine uses an upper square root of a squared collision bound. In combining two blocks Cauchy preserves an identical bound. This explains icross in cert/observations.py. No Fourier mass on the earlier Y digit is needed. The later carried harmonic mass is still paid in full.

## A refinement for low labels with an odd coefficient

The following additional estimate is implemented in cert/pivot_cost.py. It applies to the v=0 stratum. For the projected frequency y=P_packᵀG(a)(m−m′) let r be its number of nonzero lanes among the sixteen lanes of eight taps. If there is a nonzero lane of order 2, 4 or 8, use the corresponding primitive-lane comparison B_K(h). Otherwise all r occupied lanes have order 16 and one may use the t=r lane density from lowtest.md. For either bound take the smallest permitted power comparison up through max(16,h), and for even j≤14 allow the tilted return estimate in lowtest.md. This gives limit(h,r), the maximum of the permitted ceilings for the possible cases. The table is nonincreasing in r, checked in the program.

Fix an r-subset of lanes and impose zero on all other y positions. Put s=8r. Before deleting these s output rows the matrix A=P_packᵀG(a) over the integers modulo 16 has image containing every multiple of four. Indeed the pairing blocks supply twice the full module and the ideal calculation for G(a) supplies twice the full module. Consequently the remaining matrix B has image containing four times the whole smaller module. There is a subset of 128−s actual columns C generating this image. For example reduce generators of the image modulo twice the image and choose a basis from the given columns. The dimension is at most 128−s by the elementary-divisor form of a submodule over the integers modulo 16. The chosen columns generate by successively lifting modulo 2,4,8,16, and may be padded to 128−s. The square matrix C has only elementary divisors dividing 4, since its image contains all multiples of four. Therefore its kernel is contained in the multiples of four. Writing the other columns as CY shows that any solution of Bx=0 is determined modulo four by its s coordinates outside C. This projection only concerns the fixed packing and mask character. It places no condition on the rank of the request.

For full signed masks, given one of the two masks, there are at most sum_{j=0}^{min(31,s)} binom(s,j)2^j assignments to these s coordinates of the other mask. Its residue modulo four determines all its signs and zeros. Divide by 2^129. For q′ free signs in N′ positions use the following ordered-pair bound instead, writing q,N for q′,N′ in this paragraph. For a specified difference modulo four with 2a odd entries and b twos, the number of compatible mask pairs is
~~~
 W(a,b)=binom(2a,a) binom(N−2a−b,q−a−b) 2^(q−a).
~~~
The odd locations determine signs after assigning the active mask. The twos have two sign choices, and shared identical entries have a common free sign. If some specified location is unavailable use this count as an upper bound. For a projection having j odd residues and u twos there are binom(s,j)2^j binom(s−j,u) choices. For each use max W(a,u) over ceil(j/2)≤a≤q−u. Indeed W is nonincreasing in b at fixed a. Divide the sum by (2^q binom(N,q))².

In either computation multiply by binom(16,r) and cap at one to bound the probability of support in at most r lanes, including zero. For the free signs take the layer-weighted result F_r, charging one on failed layers. Set L_r=min(1,L limit(h,r)) with L from the two-block comparison. A valid allowance for nonzero y is
~~~
 L_16 + sum_{r=1}^{15} F_r (L_r−L_(r+1)).
~~~
This follows by telescoping the monotone ceiling. Charge y=0 separately as before. One may choose the better of this and the old comparison. For the isolated case take L=1 with the full masks. In the positive valuation strata the order is at most eight, already covered by limit(h,16).

The isolated calculation may use the exact carried scalar instead of the two-cosine approximation. Conditioning on the L2 supports fixes the parity of each integer response at a fixed prefix. In the expansion θ=π(2i+1)/128 for z=2i+parity, the additional unit phase depends on those supports and the Y inputs alone. The isolated L1 masks cannot change it. After the square expansion it is discarded with the rest of the Y phase. The signed coefficient sum in absolute value is the order-one column of middle_transform in shifts.py, summed with its grid scaling. The pure carried moment uses the corresponding full comparison of phases.md.
