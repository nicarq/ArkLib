# Unconditional moments for the 32 final B₀ bit planes

Use [pairgap](pairgap.md) with N=2. Fix the nonzero native input, query and passing root proposal before setup. For any c=153,…,184, low or middle digit d=0 or 1 and i=0,…,15 take X=X₂[b,p], b=floor((3c+d)/64), p=16((3c+d) mod 64)+i. The sole possibly active X₁ row is 109 and its L1 response has magnitude at most 124 everywhere, so Stock.trial passes the first L1 proposal.

Here are upper bounds for the **two-group** Gaussian quantity in [direction](../universal/direction.md), which also upper bound the Lᵏ norm of H=‖C(X)ᵀ√W G‖². For L2 moments use the corresponding two-group multiplier. No mass is excluded. These are separate bounds, also valid for selections by dropping later indicators.

    k      low f0     middle f1
    4      347032          290
    6      644878         1298
    8     1042989         3280
   10     1533608         6349
   12     2110948        10603
   14     2770447        16212
   16     3510093        23385
   18     4326611        32191
   20     5216930        42645

Run python3 -B binary.py to check the table.

## Projection induced by packing

For any 128 input digits y write y_{h,r,j}=y[16h+4r+j] with h<8, r,j<4. Define

    z_{h,r}=y_{h,r,0}/2+∑_{j=1}³ cos(jπ/8) y_{h,r,j},
    A_h=∑_r z_{h,r}²,  T_h=∑_{r,j} (2−1{j=0}) y_{h,r,j}²,
    A=∑ A_h,  B=∑ (T_h−A_h).

The sum A+B equals ‖Stock.pack(y)‖² by the sum of squares of each packed pair. A is the squared norm of the Fourier projection onto odd frequencies l=±1 modulo 16, using the roots γ=exp(iπl/128). Indeed put η=γ¹⁶ and σ=γ⁶⁴. At those frequencies η=exp(±iπ/8) and σ=±i. Directly from Stock.pack the evaluation is

    2 ∑_{h,r<4} γ^(4h+r) (z_{h,r}+σ z_{h+4,r}).

For example the coefficient of y_{h,r,j} at j>0 is γ^(4h+r)(ηʲ−ση^(4−j)), and η⁴=σ. For each fixed η the sixteen roots in the sum vary by the sixteenth roots of unity. Orthogonality first over those sixteen values and then adding the opposite η gives 128A for the sum of squared magnitudes. Both this group and its complement are closed under conjugation and adding 32 to the frequency index (equivalently 64 to the odd l). Thus [direction](../universal/direction.md) gives the moment bound

    k! 224ᵏ E h_k(A,B),     h_k(a,b)=∑_{j=0}^k aʲ b^(k−j).

## A conditional calculation on one time slice h

The sole active B₀ has the uniform comparison of [initial](../universal/initial.md) outside mass ≤2⁻¹¹³⁶. At each c exactly 256 negative bits at offsets 1280,…,1535 may be nonzero by Stock.suffix. No other observations are needed. They have density at most ρ=(2³²/q)²⁵⁶ relative to independent fair bits. On the exception use h_k(A,B)≤(A+B)ᵏ≤14336ᵏ.

In each of the sixteen stride lanes these bits occupy indices 80,…,95. Stock.response uses the same mask for every lane. At fixed i the eight output positions h=0,…,7 use windows [8i+h−95,8i+h−80]. Reduce mask indices modulo 128, absorbing the negacyclic wrap and the input sign into the independent signs. Each site has a consistent effective sign across its windows. Conditional on the mask, if a window has t occupied sites, s negative, then at this h the sixteen responses are independent copies of Binomial(t,1/2)−s on the fair grid. Each has middle digit floor((x+8)/16) and low digit x minus sixteen times that middle digit. No independence across h is assumed.

The function table calculates moments at one h. Approximate the four coefficients of z by (500000,923880,707107,382683)/D, D=10⁶. The error per coefficient is at most 1/D by the half-angle identities checked in cosines. Write Z_r for the integer projection with the numerators and T_r for the weighted square sum at that r. The exact projection has magnitude ≤√T_r by weighted Cauchy, since 1/4+∑_{j>0} cos²(jπ/8)/2=1. Its error is at most 3√T_r/D. Hence |Z_r²−D² z_{h,r}²|≤7D T_r. Put Y=∑_r Z_r² and e=7D. Then

    A_h ≤ (Y+e T_h)/D²,    T_h−A_h ≤ ((D²+e)T_h−Y)/D².

The polynomial h_k is increasing on nonnegative inputs. Array transforms gives the coefficients at Yʲ T_h^(k−j) after replacing both arguments by the numerators. Independent addition of the four channels by binomial convolution gives the mixed moments of Z_r and T_r. Keep even Z_r powers and combine the four independent r values to obtain the mixed moments of Y,T_h, all with denominator 2^(16t). Round the kth root of the resulting upper bound on E h_k(A_h,T_h−A_h) upwards in hundredths, giving cost(t,s).

For two auxiliary independent unit exponentials e₁,e₂ one has k! h_k(a,b)=E(e₁ a+e₂ b)ᵏ. Use the same exponentials for all h. Minkowski over h bounds the kth root of the conditional E h_k(A,B) by the sum of the eight costs in their original units.

## Using the colex prefix for all offsets

Increase costs as needed by majorant so that 2 cost(t,s) ≤ cost(t+1,s)+cost(t+1,s+1). Consequently the sign average of the kth power of the sum of costs is an increasing function of the occupied set in the 23-site union. This follows by averaging the one new sign first, applying the cost inequalities in every affected window and Jensen to the kth power.

Move the 23 designated sites to the first 23 support positions in the same relative order. This can only increase the mean. To move a designated site to an earlier undesignated position, pair the supports with exactly one of the two sites whenever both are in the prefix. The paired contributions are unchanged. The remaining supports with just one site must have the earlier site by downward closure, giving the increase. Supports with both or neither do not change. Reorder the union initially by actual support position, preserving its window labels, so a sequence of such moves suffices. The resulting arrangement of window labels does not matter on complete colex pieces with n≥23 because all the designated sites are exchangeable.

For a complete piece on [0,n) with k taps left, every pattern of z occupied sites among the first 23 has binom(n−23,k−z) completions. Sum these counts over n≥23 in colex and charge the remaining L support ranks eight times the maximum cost before taking the kth power. In windows the state after h slides counts the positive and negative initial taps remaining (a,b), those appended (c,d), and the union total z occupied so far. The kth power of the running sum is propagated along with all lower powers. The deleted site is uniform among the 16−h remaining initial sites by exchangeability, including after conditioning on prior counts. Appending an absent, positive or negative site has weight 1,1/2 or 1/2 respectively before multiplying by the final completion count. The checker verifies the total count. Restore ρ and the elementary exception bound above. This proves the table.
