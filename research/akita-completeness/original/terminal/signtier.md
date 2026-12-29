# Paying the initial response matrix from data before L2

Use energyS.md, selfgrad.md and bprice.md. This calculation works at v=.0058 as in radial.md and t=.03055. All thresholds below use the pre-L2 cells with the eleven donor rows **replaced by their means**, before drawing either the support or signs of the L2 masks. The result costs no additional Hölder weight. It replaces J₀ of selfgrad.md by a numerical price and a residual mean correction. It does not establish the pre-L2 thresholds for every earlier input. Run signtier.py with the earlier checkers.

## Statement

Keep the earlier good subprobability including the E_Z removal of bprice.md. In addition discard an event of joint mass below exp(−102) as specified below. Let H* be the initial off-diagonal matrix of selfgrad.md, on the same six rows and subtracting 23X on its off-diagonal blocks, with just these further substitutions in logical coordinates

    l=−1/2,   m=−1/2,   h=(z̄+8.5)/256,

where z̄ is the raw response using the donor means. Put Δ₀=J₀−‖H*‖_F². This uses the actual L2 masks and the conditional digit means of martcov.md. The difference from the substitutions is exactly a middle-mean correction m+1/2 and minus 1/16 times that correction in the high digit. Keep Δ₀ with its sign.

Use one line of the following table of upper limits. Each limit must hold on the event in the estimate. The three quantities are defined below.

    h₀      L      S       fee
    15      4      .20      33
    14      3      .18      26
    13     2.5     .15      22

With this fee, selfgrad.md becomes

    E 1_good exp(t(Jₒ−Δ₀−fee−B−2t(A+F))) ≤ 1.01²,

where B is the actual averaged covariance trace of bprice.md, and A,F are as in selfgrad.md. Hence in radial.md give this comparison weight .19, and B weight .06 as in bprice.md. This pays at most

    .19 log(1.01²)+v(fee+139−192),

retaining v(J−Jₒ+Δ₀+.0611(A+F)) in the remaining .75 weight. For example the first line and a retained statistic ≤180 give log price below .933 for v(J−192). The retained statistic and the pre-L2 limits still require justification. These comparisons are valid with smaller indicators and do not permit conditioning the other terms on success.

## Three statistics

Index all 30·128 possible signed mask sites by i and write cᵢ∈{−1,0,1}. At the fixed pre-L2 data expand the explicit polynomial

    H* = b + ∑ cᵢ uᵢ + ∑ cᵢ² dᵢ + ∑_{i<j} cᵢ cⱼ Vᵢⱼ.

Here b is the matrix at zero masks and V is extended symmetrically with zero diagonal. All coefficients are real matrices with the Frobenius inner product. Define Top(x) to be the sum over the 30 mask rows of the sum of the 31 largest values of x in that row. Use

    h₀=‖b‖² + Top((2〈b,dᵢ〉)ᵢ) + Top((‖dᵢ‖)ᵢ)²,
    L=Top((‖uᵢ‖²)ᵢ),    S≥∑_{i<j} ‖Vᵢⱼ‖².

In particular h₀ bounds the squared norm of b′=b+∑ cᵢ² dᵢ on every legal support. The polynomial coefficients can be obtained by substitutions at zero, the unit vectors and their pairwise sums, with one extra negative unit vector for each diagonal. These are polynomial computations only.

Only the paired blocks (r,r+3), r=0,1,2 and their transposes support V. Indeed high cells in a column occur in just these pairs. Write Pₕ for the orthogonal coordinate projector retaining those ordered blocks. For every i,

    ‖Pₕ uᵢ‖² ≤ .01 ‖uᵢ‖².

At each frequency entry of the linear term the ordered off-diagonal entries have form aᵣ+bₛ times a common scalar, with an additional multiplier −17/256 on paired blocks. This follows by summing the linear high changes within each row. The opposite row contributes the same packed low or middle mean unless paired, when it contributes the high constant. Color rows by residue modulo three. For a paired r,s, choose p,q in the other two colors uniformly with different colors. Then aᵣ+bₛ=(aᵣ+bₚ)−(a_q+bₚ)+(a_q+bₛ). Under a uniform ordered paired choice r,s, each ordered edge on the right is uniform on the 24 unpaired edges. Cauchy and summing over the six paired choices give the factor (9/4)(17/256)²<.01.

## Sign martingale and the common exception

Freeze the support. Conditional on it the active signs of a fresh proposal are independent fair signs. For any order of the sites expose the signs in sequence. The increments of the conditional expectation of H* are cᵢ wᵢ on active sites with

    wᵢ = uᵢ+∑_{j preceding i} cⱼ Vᵢⱼ.

Let C be the average over all orders of ∑_{active i} wᵢ wᵢᵀ, an operator on the real matrix space. For a fixed real vector g in that space, cosh(y)≤exp(y²/2) and iterated expectation give

    E_sign exp(〈g,H*−b′〉−〈g,Cg〉/2) ≤ 1.

The order average uses convexity at each realized sign vector. For any λ>0 multiply by exp(〈g,b′〉−λ‖b′‖²) and integrate g Gaussian with covariance 2λI. Gaussian completion gives an expectation at most one of

    det(I+2λC)^(-1/2) exp(λ〈H*,(I+2λC)^(-1)H*〉−λ‖b′‖²).

In particular for u>0 and 2uβ<1, choosing λ=u/(1−2uβ) and using the trace to bound both log determinant and largest eigenvalue gives

    E_sign 1{tr C≤β} exp(u‖H*‖²) ≤ exp(u(h₀+β)/(1−2uβ)).

The bound is uniform in the frozen support. To control tr C, the order average of the sum of the squared norms of the second terms of wᵢ is at most

    Z = (∑ᵢ ‖∑ⱼ cⱼ Vᵢⱼ‖² + S)/3.

Indeed two distinct earlier indices both precede i with probability 1/3 and a single one with probability 1/2. Extend the sum in i to all sites after averaging, and use cⱼ²≤1 in the additional diagonal sum. Cauchy in the paired blocks yields tr C≤L+Z+2√(.01 L Z).

The linear map c↦(∑ⱼ cⱼVᵢⱼ)ᵢ has squared Frobenius norm at most 2S. Before conditioning on support the original mask proxy .2625 of ../l3/shape.md applies. For X=∑ᵢ ‖∑ⱼ cⱼVᵢⱼ‖²/(2·.2625 S), using zero if S=0, a Gaussian determinant bound gives

    Pr[X>x] ≤ √x exp((1−x)/2),     x≥1.

Indeed the determinant series at any parameter below 1/2 is bounded by that of one Gaussian of variance one since the normalized covariance trace is ≤1. Take parameter (1−1/x)/2. Discard X>212 at cost below exp(−102) including 1.01² for the initial mask and grid comparisons. This is a bounded event estimate on the earlier tree. The proxy is never used conditional on support.

## Numerical integration and order of comparison

Take the bins from 0 to 20,48,96,150,180,212. A bin with upper endpoint y has Z≤(1+.525y)S/3, hence a corresponding bound β on tr C. At lower endpoint x>0 use the preceding tail bound pₓ, otherwise use one. On the prospective law apply Hölder with power p≥1 on the exponential, keeping tr C≤β there. The price for that bin at t is at most

    exp(t(h₀+β)/(1−2ptβ)) pₓ^(1−1/p).

The powers and sum are checked in signtier.py, giving an upper bound exp(t·fee). The use of the tail bound is on the prospective support-and-sign law after averaging the conditional sign bound over supports.

For the asserted selected-law expectation first pay 1.01² and pass to the grid as in energyS.md. At fixed masks and remaining data the selfgrad.md bound integrates the donor cells and leaves exp(t(‖H*‖²−fee)). The thresholds h₀,L,S and X use no donor digits. One can now drop any other restrictions on the masks and integrate the remaining term by the bin proof. The middle-mean correction was subtracted before this integration. This procedure does not treat the selected signs as fair in a conditional calculation.

## Computing S

For an unnormalized packed evaluation f at an odd representative of martcov.md let D_{rf} be the matrix of contributions of each unit mask site in the high cells of row r, after division by 256, one row per high position in the order of the columns. Pair r=0,1,2 with r+3. The two lists of columns coincide. Put M=D_{rf}* D_{r+3,g} for g in the same quartet as f, w=(1.75 if g=f else −.25)/10⁶. Use the following valid upper bound on S

    ∑_{r,f,g} 8w² (tr((D_{rf} D_{rf}*)(D_{r+3,g} D_{r+3,g}*)) − ∑ᵢ |Mᵢᵢ|²).

Here the sum uses r<3. Each coefficient at i<j is w(Mᵢⱼ+Mⱼᵢ), whose squared norm is at most 2w²(|Mᵢⱼ|²+|Mⱼᵢ|²). The conjugate frequencies and the transposed blocks supply the other factor four. This computation only uses small matrices in the column dimension for the trace. Using S equal to the actual coefficient sum is valid too.
