# Averaging the six initial diagonal blocks

Keep the comparison and all tests in neartrace.md. Let D₀ be exactly the six conditional diagonal blocks' total squared Frobenius norm in jointquad.md. The comparison law below is the earlier subprobability after replacing the selected L2 proposal by a prospective proposal and replacing the eleven donor rows by the independent grid. The two factors 1.01 are external, paid at the end. Except for an additional bounded-event removal below exp(−102) in total, we have on the selected law

    .08 log E 1_good exp(.0058 D₀/.08) ≤ 46·.0058.

Thus at v=.0058, t=v/.248 use the weights .248, .022, .08 in the last step of neartrace.md, on the same reduced eligible event. The log cost for the priced part of v(J−192) is at most

    .248 log(1.01²)+v(146+92+46−192) < .539,

retaining v(J−J_ZZ+2t(A+F)) with the other radial.md terms at total weight .65. For example a pointwise bound of 79 on this last J statistic would give a cost below one. This does not bound the retained statistic, the mask test failures of jointquad.md, the pre-L2 tests of biasprice.md or the other hypotheses. There are **no further unpriced tests** in this step. Run python3 -B diagprice.py after the preceding checkers.

## Low digits

Here and below P in a packing formula is Stock.pack. Remove the following exceptional masks. Require that all pairs of distinct low digit sites have independent uniform residues conditional on the masks and the translations. It suffices that every pair have rank two over the binary field on the eleven donors, since the odd minor is then invertible modulo 16. Each single site has rank one, and only the lags 32,64,96 can fail by jointquad.md.

At lags 32 and 96 the map from a binary mask to its rotated difference has nullity 32, by counting cycles. The kernel of Pᵀ has dimension 48. Thus at most 2^80 binary masks map into this kernel. At lag 64 the difference is a repeated 64-vector. Membership in the kernel requires that sites 0 through 15 vanish and that sites 16 through 31 equal 48 through 63 respectively. This follows from the two singleton intervals and the pairings of offsets 16,32,48 with 112,96,80. Counting supports by weight gives the coefficient of x³¹ in

    (1+x²)^16 (1+6x²+x⁴)^16 (1+x)^32,

which is below 2^72. Indeed the equality of two parities on disjoint pairs permits exactly the four-bit strings of even weight. The rotations and reversals of the mask preserve weight. Out of 2^98 possible supports in each of eleven independent prospective masks, the failure over 384 ordered pairs therefore costs at most 2^−189. Retain the good indicator. Thus for L=l+1/2 the low second moment is exactly 21.25 I.

## Event averages

In the comparison law take **any** subevent of the remaining good event of mass exp(−a), 0≤a≤104. Write Eₐ for its normalized expectation. We will bound Eₐ D₀ without requiring independence on this subevent. This argument uses each moment bound on its own enlarged law. In particular if E 1_good exp(uW)≤exp(d), Jensen gives Eₐ W≤(a+d)/u. The good event here can have any smaller indicator needed in the application. For W≥0 also

    Eₐ W² ≤ (max(1.6,a+d)/u)².

In fact for b≥1.6 and z≥0 one has z²≤b²+2b(exp(z−b)−1). The difference has its minimum at b or 0 by differentiation, and b−2+2exp(−b)≥0. For b=(a+d+3)/u the tail bound at b+x is exp(−3−ux) on the subevent, hence

    Eₐ W(W−b)₊ ≤ .05(b/u+2/u²).

Use triangle inequalities in the joint L² norm on this subevent and the space of matrices.

## Fixed part and the middle correction

As in biasprice.md use 64 representative odd frequencies in quartets f+64j, f=1,3,…,31, j=0,…,3. Count each entry twice for its conjugate. Write M=pack(−1/2). In one of the six rows let m=341 or 342 be its count of low and middle cells together. The fixed part B, including the subtractions of radial.md, has entries

    m w_fg [conj(M̂_f) M̂_g + 4760·1{f=g}] − 2.9·1{f=g}
        − 23·.625²/7.72715 ·1{f=g=1}.

Indeed a logical second moment 21.25 I contributes 224·21.25 on each frequency diagonal and zero on the other quartet entries, by the coefficients of fixed.md and summation over k modulo four. Direct interval evaluation gives ‖B‖²≤8.3, twice the off-frequency norm ≤.09, and diagonal entries ≤.70 at 1, ≤.11 at 3, ≤0 otherwise. For the evaluation of M, its physical coefficients are −1/2 at offsets 0…15 and 64…79, −1 at 16…63 and zero elsewhere.

For the middle digit U=m_digit+1/2 use its conditional second moment about zero, without subtracting the conditional mean. For one position let C=E UUᵀ−21.25 I. Then the sum of squares of the packed Fourier matrix on **all** ordered frequencies, before entry weights, is 128² ∑ᵢⱼ δᵢδⱼ Cᵢⱼ², since PᵀP has diagonal δ=(1,2,2,2) repeated. Apply this to the mean of C on the middle positions of each row. Thus a common coefficient for the average of these six logical sums is

    c=6·(1.75·10⁻⁶)²·171²·128².

For i≠j the small-frequency and tail bounds of jointquad.md give |Cᵢⱼ|≤A(1)² C¹ᵢⱼ + T(1,1). Let α=341/872 and z=(1−α)G^1364+αG^928. The singleton chord gives ∑ δᵢ G^(2nᵢ)≤224z. Furthermore

    ∑ᵢⱼ δᵢδⱼ (C¹ᵢⱼ)² ≤ (224z)² + (2/9) G^928 · 4P₃.

To see this put x=2gᵢⱼ log G. The excess cosh²(x)−1 is (cosh(2x)−1)/2≤(2/9)(cosh(3x)−1) by series. Also ∑ δᵢδⱼ C³ᵢⱼ≤4P₃ by δⱼ≤2 and averaging the two weight patterns in jointquad.md. Including the tail by triangle gives a contribution ≤.88 in squared norm.

On the logical diagonal, for U² the main frequencies ±1 and ±127 have total amplitude spectrum(2)[1]·G^nᵢ and the rest cost at most 79 G^1856. For the main term use the phase proof of biasprice.md on middle positions alone. It applies to any fixed coefficient angles given the donor masks. Indeed the non-donor translation enters through exactly the same characters, with the doubled frequencies 2 and −2 modulo 256. Jensen on the averages of cosines squared, with weights proportional to δᵢ² G^(2nᵢ), gives a normalized quantity X in [0,1] with E 1_good exp(20X)≤exp(2.94). Both ∑δᵢ²=416 and ∑δᵢ²sᵢ=416·341/4 follow from the period four. Thus this squared norm is at most c·416·spectrum(2)[1]² z X ≤2.78 X. This term and the previous off-diagonal estimate add **inside** the square root, since the full Parseval sum separates their logical supports.

The cross term with M uses the mean EU on the middle positions, with the same phase argument for its main part, possibly a different X. Its squared norm is bounded by

    e·5.224² z X,   e=2·6·171²·4·64·3.25·10⁻¹²·57²·224.

Use both orientations, the quartet weight squares, |M̂|≤57 and Parseval for the packed mean. The two remainders together cost ≤√(416c)·79 G^1856+√e·28 G^1364≤.08 in norm. In total with h=min(1,(a+2.94)/20) the middle correction costs at most

    mₐ=√(.88+2.78 h)+2.55√h+.08

in joint norm. These moment applications drop unrelated test indicators after using the stated deterministic inequalities. They do not require the phase estimate conditional on the pre-L2 tests.

## All-position raw energy from the existing tests

Use y and D_{rf} of biasprice.md. Set Y_{rf}=‖D_{rf} c₂‖², E_y=∑_{r,f}Y_{rf}/64 over the representatives. These are the high mean powers and total packed energy before adding the rounding corrections. For the original prospective proposal we have the following unnormalized log moment bounds on the good law

    Y_{r1}       u=.000038     1.415,
    Y_{rf}, f≠1  w=.000140     2.348,
    E_y          r₀=.00050    51.

The first two are the individual determinant estimates of biasprice.md. Here is a derivation of the last one without a new condition. Write F for the unitary odd-root Fourier transform with positive angles, V=FPF*. For each input Fourier frequency g let L_{rg} be the matrix with one row for each high position in row r and 30 columns, the unnormalized evaluations at g of the corresponding X₂ cells with the eleven donor rows at means. The unnormalized raw evaluation before division is √128 L_{rg} applied to the g components of the unitary transformed masks. Therefore

    T_{rf}=D_{rf}D_{rf}*=(128/65536) ∑_g |V_fg|² L_{rg}L_{rg}*.

Put H_g=∑_r L_{rg}*L_{rg}/32768. For every f the Frobenius norm of each summand of H_g is ≤‖T_{rf}‖_F/(64 |V_fg|²) when V_fg≠0, by PSD order and equality of nonzero singular-value squares. Use the better of the available f bounds for each g. For all odd g and f in 1…255 the checker evaluates the lower squared magnitude of

    V_fg = (1/128) ∑_{k=0}^{31} ω^{(k+48·1{k≥16})f−4kg}
                  · [1+∑_{j=1}^3 (ω^{j(16f−g)}+ω^{j(−16f−g)})],   ω=exp(πi/128).

The conjugate frequencies have the same caps. The resulting bounds h_g on ‖H_g‖_F satisfy max h_g≤2900 and ∑ h_g²≤250000000. Because ‖P‖²≤2, the quadratic form of E_y is bounded above by the direct sum of H_g in this unitary basis. Its own trace is at most 6(87000+63·50000)/64≤304000 by summing the T traces. For a PSD matrix of trace ≤x, norm ≤y and squared Frobenius norm ≤z use the prospective proxy determinant at tilt r₀ with p=.525 r₀. The log bound is

    [p x + z(−log(1−py)−py)/y²]/2,

by bounding powers of order j≥2 by z y^(j−2). This proves the third line.

## High cells

Let H denote the total contribution of high cells to the six conditional diagonal blocks. This contribution is the conditional expectation of a Gram matrix of those cells and its frequency diagonal is nonnegative. For row r and frequency f let β_{rf} denote the sum over its high cells of conditional second moments of their unnormalized evaluations. By Cauchy on each entry and the quartet weight squares,

    ‖H‖² ≤ 6.5·10⁻¹² ∑_{r,f} β_{rf}².

Use the same bound separately on the conditional means and the covariance. Abbreviate d=6.5·10⁻¹². First consider the conditional mean cells

    y − (17/256)M − pack(EU)/16.

To combine them, the quantity (d Eₐ ∑ β²)^(1/4) for deterministic mean cells is a norm, taking the Euclidean length over columns and then the fourth-power norm over the subevent, rows and frequencies. For y alone put x=a+1.415, z=a+2.348, b=(z+3)/w and

    N = 6(max(1.6,x)/u)²
        + min(378(z/w)², 64 b (a+51)/r₀+378·.05(b/w+2/w²)).

Then Eₐ ∑ Y_{rf}²≤N. For the second alternative on the nonfirst terms split Y²≤bY+Y(Y−b)₊ and use the E_y bound and the event tail estimate. The M and EU terms separately give bounds .017 and .002 for (d Eₐ ∑ β²)^(1/2), using ∑|M̂|²=3584, max |M̂|≤57 and ‖pack(EU)‖²≤7.14. The norm of the mean Gram part is therefore at most

    [(dN)^(1/4)+√.017+√.002]².

For the centered high residual use neartrace.md and energyS.md. At the realized mask statistic K of neartrace.md, its evaluation variance is at most 224 q(K), where

    q(K)=42.5 K/65536 + .34² + 2(.30 K+1.4√(2K))/(256·16).

This is the centered raw proxy, the rounding variance and twice the absolute raw-rounding covariance, with the low covariance zero. At each position the sum of the 64 evaluation variances is ≤64·77 since variance is at most the second moment about the translation used in energyS.md. Hence ∑β² for the covariance part is at most 6·171²·224·64·77 q(K). Under the prospective mask law the single-frequency estimate of bprice.md gives

    E exp(.012 K) ≤ 64(1−33.6·.012)^−11 ≤ exp(9.85).

By concavity Eₐ q(K)≤q(k) where k=min(10571,(a+9.85)/.012). In joint norm we thus have

    ‖H‖_{L²} ≤ Hₐ = [(dN)^(1/4)+√.017+√.002]²
                         +√(d·6·171²·224·64·77 q(k)).

For a diagonal entry at frequency 1 or 3, its subevent mean is bounded respectively by

    c₁ = 1.75·10⁻⁶ [(√(x/u)+68)²+38304 q(k)],
    c₃ = 1.75·10⁻⁶ [(√(z/w)+33)²+38304 q(k)].

Indeed the two deterministic corrections to y together have length over columns at most √171·(17|M̂_f|/256+22/16), since √(64·7.14)≤22, and |M̂₃|≤17 by projection.md. Use triangle in the column and subevent norm.

## Integrated price

In the inner product of B and H keep only the two possible positive diagonal terms and use Cauchy on the off-frequency entries. Including conjugates and the factor two of the cross term gives

    Eₐ D₀ ≤ [√(8.3+Hₐ²+24(.70 c₁+.11 c₃)+.09 Hₐ)+mₐ]²
           ≤ 41+8a+2(a−29)₊ = b(a).

The checker uses monotonicity of the displayed expressions on intervals of width 1/32, 1/8 and 1 on [0,3], [3,20] and [20,104] respectively. This is an estimate on every subevent and thus also holds on a product extension by an independent uniform variable.

Discard D₀>b(104) on the good comparison law. It has mass ≤exp(−104), since otherwise a subevent of that mass would contradict the last estimate. This and the binary mask discard cost less than exp(−102) together after the comparison factors. They are discarded before exponential amplification. Let W=D₀ on the retained event, zero elsewhere, extending the subprobability by zero to a probability space. For any mass exp(−a), the largest integral of W on that mass is at most exp(−a)b(a). For a>104 it follows from the discard. For a≤104 first apply the subevent bound or the discard to the intersection with the retained event. Padding by zeros preserves the estimate since p b(−log p) is increasing on (0,1].

For a unit-rate exponential variable Z put V=33+8Z+2(Z−30)₊. The conditional mean given Z≥a is at least b(a), by the memoryless law and convexity of positive part. Thus E(W−h)₊≤E(V−h)₊ at every h≥0. Indeed take the event W>h and the matching upper tail of Z of the same mass, compare their integrals, then subtract h times that mass. Integrating these positive parts gives E exp(sW)≤E exp(sV) for s≥0, using the tangent at zero and the exponential second derivative. At s=v/.08 the selected moment on the retained event is at most

    1.01² exp(33s) [1/(1−8s) + exp(−30(1−8s))/(1−10s)] < exp(46s).

The first term extends the Z≤30 integral to infinity. The second integrates the entire remaining tail. As throughout, the comparison moments apply to the unrestricted prospective law after the appropriate indicators are dropped. Neither the selection event nor the shared masks have been treated as independent of the quantities being charged.
