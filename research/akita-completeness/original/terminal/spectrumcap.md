# Smaller determinant and column weights on every choice of images

Use the original experiment and hypotheses of [leafplane.md](leafplane.md). The following exclusion of mass below 2⁻¹⁴⁴ allows a tighter positive comparison on **all** image choices there for every fixed input. In the full comparison at t=.096 the additional determinant log is below .651. Rank availability and the residual matrix estimates are still separate issues. Run [spectrumcap.py](spectrumcap.py) after leafplane.py.

## Simultaneous signed mask inequalities

Use the prospective L3 tuple from [e4.md](e4.md). For any set I of m=3 or 4 of the last six rows and f=1 mod 4 among the 256th root exponents, put

    S_f = Σ_{r∈I} |cᵣ(exp(iπf/128))|².

These 64 frequencies represent the conjugate pairs. The quartets G consist of exponents spaced by 64 modulo 256. Require the following maxima and sorted partial sums, extending the final total 64·31m by Parseval.

| m | Maximum quartet sum of S | Upper bounds on decreasing partial sums of S |
|---|---|---|
| 3 | 3600 | 2330 4660 5290 5690 5952 |
| 4 | 4000 | 2710 5080 5590 6060 6500 6920 7320 7710 7936 |

As in [signed4.md](signed4.md), the sorted bound at k follows by summing over all subsets of k frequencies. For k>1 with a nontrivial threshold x use exp(h−y)(y/h)^h for each subset with h=mk and y=x/33.6>h. This follows by Gaussian linearization with the .2625 proxy of [shape.md](../l3/shape.md), using the orthogonal sine and cosine vectors of squared norm 64. The second cap at m=3 follows already from the first.

For a fixed single frequency or quartet use Markov at the following positive tilts λ, with one-row upper log moments A. Multiply exp(mA−λx) by 64 for a single frequency or 16 for quartets. After summing all these estimates for the two sizes, including the subset estimates above, the checker allows every choice among the six rows and the factor 40 for first selection under p₃≥1/40. This proves the exclusion stated above.

| m | λ single | A single | λ quartet | A quartet |
|---|---|---|---|---|
| 3 | .1 | 40.49 | .05 | 22.55 |
| 4 | .075 | 22.94 | .045 | 17.17 |

Here is the one-row proof. Let k be 1 or 4, and n=128/k. For k=4, decompose by mask addresses modulo four, so the sum of the four squared evaluations is four times the sum of squared magnitudes of the four residue sums. This follows by the unnormalized four-point transform. Within each residue class the phases up to sign and common rotation are the n directions jπ/n for 0≤j<n, just as at k=1. Enlarge the support sum to all size-31 subsets, with independent signs. For an occupancy d≤31 write G_d(r,θ) for the degree-d elementary symmetric function in the n numbers

    cosh(r cos(θ+jπ/n)).

This is the sum over the d-subsets of their sign moments at the planar field of radius r and angle θ. The coefficient for that class is the integral

    a_d = ∫₀^∞ r exp(−r²/(4t)) E_θ G_d(r,θ) dr/(2t),      t=kλ,

by the two-dimensional Gaussian identity. The desired upper moment is the coefficient of degree 31 in (Σ a_d z^d)^k divided by 2⁹⁸. Signs are normalized in G and the support count is included once.

Convexity in the planar field and invariance under rotation by π/n bound G_d by its value at angle zero and radius r/cos(π/(2n)), using the enclosing regular polygon. Denote this upper value times exp(−r²/(4t)) by H(r). The moment factor alone is log convex in r. Between jh and (j+1)h with h=1/20 the Gaussian log exceeds its chord by at most h²/(16t). Hence linear interpolation of the endpoints of H times exp(h²/(16t)) bounds the integrand before r/(2t). The integrated upper bound for the interval is

    exp(h²/(16t)) h² ((3j+1) H(jh)+(3j+2) H((j+1)h))/(12t).

Use R=17 for k=1 and 28 for k=4. Beyond R use the original moment bound binom(n,d) exp(31r) and the tangent of the combined log at R with slope −u=31−R/(2t)<0. The remaining integral is at most

    binom(n,d) exp(31R−R²/(4t)) (R+1/u)/(2tu) ≤ 10⁻²⁴.

The checker uses the cosine intervals of [certificate.py](../l3/certificate.py) and upward-rounded powers of both signs of the one-step exponentials at the upper absolute argument. The reciprocal Gaussian is rounded down by multiplying successively by odd powers of exp(h²/(4t)). All endpoint sums and the final convolution round up on scale 10²⁴.

## Weighted covariance

For the column map L in [outerplane.md](outerplane.md) with m additional cells put H=LLᵀ. The resulting bounds are

    tr H = 12152m,     ‖H‖ ≤ D_m,      tr H² ≤ B_m · 12152m,
    D = (0, 3234, 6468, 8345, 9656),
    B = (0, 3234, 6468, 6655, 6161).

Use leafplane.md directly through m=2. Otherwise let Cᵣ be the mask convolution, w the physical energy weights 1,2,2,2 repeated, and Q the diagonal projector on [0,16) and [64,80). By [StockSource.lean](../StockSource.lean) the pack product PPᵀ equals 2I−Q. Write

    N=Σ CᵣCᵣᵀ,      R=Σ Cᵣ Q Cᵣᵀ,      H=√w (2N−R) √w.

In Fourier coordinates N is diagonal with values S and w has quartet blocks 2I−11ᵀ/4. The norm of 2√w N√w is convex, nondecreasing and symmetric in each block's four values. Under the single and quartet caps s and X the maximum is thus bounded by the value at (s,X−s,0,0), since s<X<2s. Indeed raise entries to total X and take the vertices of the capped simplex. Swapping Gram factors gives the two-dimensional eigenvalue bound

    1.75X + √((1.75(2s−X))² + s(X−s)/4) ≤ D_m.

The diagonal of Cᵣᵀ w N w Cᵣ has period four by invariance under the signed shift by four. Q selects exactly one quarter of each residue class, so tr(wNwR)=tr(wNwN)/4. Since 0≤R≤N,

    tr H² = 3 tr(wNwN)+tr(wRwR) ≤ 3.25 tr(wNwN) ≤ 3.25² tr N².

The last step sums squares at each negacyclic lag using Σᵢ wᵢ w_{i+h}≤416. Now tr N²=2Σ S_f² over representatives. As in signed4.md, the nonincreasing increments of the partial sum caps majorize the sorted vector and thus bound its square sum by theirs. This gives B.

## Applying the bounds

Keep these signed restrictions through the Gaussian comparisons, then drop them on the positive estimate before any later mask comparison. They involve no setup readings. Let a=2t(85/4)/10⁶, and p=2 on M, p=1 off M. One may take wⱼ=ap D_m in the notation of outerplane.md, with m the additional cell count. Use the new weights in both the positive term and the projection in q*. The same rule with the full counts works uniformly over subsets because D increases. Larger old weights also work.

In addition, take

    g(t) = t·12152·(85/4)·10⁻⁶ Σⱼ m ap B_m / (2(1−apD_m)).

Indeed after the linear trace term, the determinant charge per column is at most (ap)² tr H²/(4p(1−apD_m)) by the log series. On M the local reciprocal Hölder weight can be increased to 2 in this remainder, as in [highplane.md](highplane.md). Since m B_m increases, the checker uses the full counts on 144, 352 and 16 columns respectively at (m,p)=(3,1),(4,1),(4,2). The first-order restoration stays identical, even on partial choices.
