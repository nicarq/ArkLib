# A smooth product bound for the prospective colex masks

This applies to the remaining translation average and to any direct fixed X₃ matrix estimate as in tilted4.md. It allows different exponents and constants in different spectral ranges of the **same** prospective L3 masks. The law is the original colex prefix and fair signs. There is no independent-row assertion after first selection. Run python3 -B envelope4.py for the scalar inequalities. The C++ diagnostic at the end is illustrative only.

## One row

Let c be one of the 128-coordinate masks and z any real vector. Choose any 0<a≤1/3. Write

    v=a/(1+a)²,  F(V)=exp(−V) Σ_{k≥0} (V/2)^(2k)/(k!)²,
    a'=126a/[123(1+a)³],   γ=1/1230,
    g_a(x)=log(1+a cosh x).

The log moment is bounded above by

    B_a(z)=log(F(126v))−31 log a−98 log 2
           + Σ_{i=0}^{125} g_a(zᵢ) + g_{a'}(z₁₂₆) + γ Σ_{i=0}^{126} zᵢ².

Moreover the Hessian of B_a is at most .283 I. Site 127 never enters. Thus for **any** base b and argument x,

    E exp((b+x)·c) ≤ exp(B_a(b)+∇B_a(b)·x+.283‖x‖²/2).

Crucially a can depend on b but must stay fixed while using this last bound for arbitrary x.

To prove the envelope, take the same two covering families [0,126) choose 31 and [0,123) choose 30 plus 126 as in ambient4.md. Average the signs. For n optional sites and k selected, the elementary symmetric sum in the values cosh zᵢ equals

    a^(−k) ∏ᵢ(1+a cosh zᵢ) Pr[Σᵢ Xᵢ=k],

where Xᵢ are independent Bernoulli with mean pᵢ=a cosh zᵢ/(1+a cosh zᵢ). Put V=Σ pᵢ(1−pᵢ). A Fourier coefficient of their probability generating function has magnitude at most F(V). Indeed each factor has modulus ≤ exp(−pᵢ(1−pᵢ)(1−cos θ)), and the integral of the product bound is the stated series.

The function F decreases and V F(V) increases. For the latter, let I(V)=exp(V)F(V), r=I'/I. The displayed series satisfies V I''+I'=V I, hence r'=1−r²−r/V. For V≤1, r≥0≥1−1/V. For V>1 the difference r−(1−1/V) stays positive since at any zero its derivative would be (V−1)/V²>0. This proves the monotonicity.

For y=cosh zᵢ one has

    v/[pᵢ(1−pᵢ)] = (1+ay)²/[y(1+a)²] ≤ (9/y+6+y)/16 ≤ exp(zᵢ²/10).

The first expression increases with a. The second bound is automatic on 1≤y≤9. For y>9 multiply the numerator by exp(−zᵢ²/10) and use y≤(exp(|zᵢ|)+1)/2 and exp(5/2)<13. Jensen gives V≥nv exp(−Σ zᵢ²/(10n)). The two monotonicities imply F(V)≤F(nv) exp(Σ zᵢ²/(10n)). For the pinned family also use F(123v)≤(126/123) F(126v) and 1+a cosh zᵢ≥1+a on the three absent indices 123…125. Combining the two terms gives exactly B_a. Finally g''_a(x)=(a cosh x+a²)/(1+a cosh x)²≤1/[4(1−a²)]. Also a'≤1/3 since a/(1+a)³ increases through 1/3. The asserted Hessian follows.

## Any fixed positive semidefinite Gram matrix

Stack all 12 masks in c. Choose G=UUᵀ+H with U having two columns and H positive semidefinite. Either the leading two eigenvectors scaled by square roots of eigenvalues, or any projection of the output onto a fixed two-plane followed by the remaining output, gives such a decomposition. For T>0 write

    σ=.283,   J=(I−2σTH)⁻¹,

and require 2σT‖H‖<1. At z in the two-dimensional standard normal integral take b=√(2T)Uz, choose one a per row, put B=Σ B_a(b_row), m the stacked gradients, and

    W(z)=exp(B + T mᵀ H J m) det(J)^(1/2).

Then E exp(T cᵀG c) ≤ E_z W(z). More generally at this z, insert a real linear tilt h·c in the expectation over masks with leading field b·c and residual T cᵀH c. The resulting bound is

    W(z) exp(hᵀJm + σ hᵀJh/2).

Indeed linearize the residual by an independent standard Gaussian g, apply the smooth product bound at x=h+√(2T)√H g, and complete the square. This calculation needs no Gaussian determinant on the peeled plane. When U is from leading eigenvectors, the extra exponent T mᵀ H J m only sees the component of m perpendicular to that plane. For example if o=‖H‖, its bound is To/(1−2σTo) times the squared norm of this component. At T=10⁻⁷ the residual criterion permits o below 17.66 million.

A positive finite alternative uses z∈(2ℤ)² with ‖z‖<√(2T·372)‖U‖+12, weights 4 exp(−‖z‖²/2)/(2π), and multiplies the sum by exp(.031). As in ambient4.md, after square completion the one-dimensional translated lattice density sum is ≥1−2r/(1−r), r=1/138. The omitted terms have displacement ≥12. Upper bound their total by exp(−36) times the lattice sum at twice the variance with the original normalization. The latter is <3 by the corresponding Fourier series with ratio exp(−π²/4)<1/10. These bounds use the original positive integrand pointwise before the smooth product estimate. Hence the same finite lattice works after restricting to any mask event. Boundary points may be included.

## Large projections and variable prices

For either integral restrict the original moment to ‖P c‖²≥d, where P is any deterministic real matrix. One example is a single row's two Fourier projection vectors for an odd frequency. At each z the bound W(z) can be multiplied by the minimum of one and

    exp(−u d + u νᵀ(I−2uV)⁻¹ν) det(I−2uV)^(−1/2),
    ν=P Jm,   V=σ P J Pᵀ.

Here u≥0 and 2u‖V‖<1. Use Markov at this site, linearize exp(u‖Pc‖²), then use the displayed linear-tilt inequality. The choice of u can vary with the site and the particular projection. For a union use the sum of the factors, then cap at one. Another admissible bound follows from the linear inequality alone by covering directions by an angular grid. For example for 2D vectors and N≥3 equally spaced angles, for unit vectors e at those angles sum

    exp(−max(0,√d cos(π/N)−eᵀν)²/(2 eᵀV e)).

If a row or group of rows must be unusually large due to a price band, the 2D tilted mean ν must be retained in these formulas. Do not multiply by an unconditional mask probability. For multiple simultaneous restrictions use nonnegative multipliers on the squared emissions, stacked into one projection with each pair of rows scaled by the square root of its multiplier, and the corresponding sum of thresholds. The same argument applies with a linear tilt for either side of a given scalar projection.

For a positive majorant split into bands with a different fixed matrix, constant and T per band, perform these calculations separately on the relevant necessary event and sum. If the exponents are ordered, an alternative is to telescope the majorants. The differences must be nonnegative and separately upper bounded before applying the event estimate. Neither construction interpolates a conditional probability of a mask class given success.

## Keeping the 20/19 power off the common mean

Suppose that after the high4.md trace comparison the remaining quantity is

    E_c [ (E_d exp(pT‖A(d)c‖²))^(1/p) ],     p=20/19,

with d denoting the prospective L2 masks and residual translations and c the prospective L3 masks. Earlier independent data, including a fixed opening, can be conditioned on. For any A₀ independent of d at this stage take A₁(d)=A(d)−A₀. The displayed quantity is bounded by

    (E_c exp(T‖A₀c‖²))^(1/20)
    ·(E_{c,d} exp(T‖(A₀+pA₁(d))c‖²))^(19/20).

This is Hölder on c, extracting exp(T‖A₀c‖²/20). Then use (1−p)‖v‖²+p‖v+w‖²≤‖v+pw‖² by completing the square. Additional nonnegative integrand factors inside the L2 expectation can be kept inside the second integral. A c-only band event can be kept in both integrals. If the two means share a large deterministic contribution, the construction does not increase its exponent by 20/19.

## Diagnostic

The illustrative files direct.cpp and bound.cpp use a deterministic surrogate with logical means −1/2 on all broad low planes and openings, adjustable middle and high means −g/2, −r/2 in the 3072 Z₂ cells, and the two terminal mean segments of prebits4.md. On macOS use

    clang++ -std=c++17 -O3 -framework Accelerate direct.cpp -o direct
    clang++ -std=c++17 -O3 bound.cpp -o bound
    ./direct 1 0
    ./bound

For g=1,r=0 the numerical leading and next residual eigenvalues are about 22.774M and 1.912M. The log upper-bound diagnostics at 90,94,97,100,103,107,110 nanounits are 4.28,5.49,6.81,8.55,10.73,14.27,17.36. The code uses the original fixed radius √3400, which suffices in this example. These are floating diagnostics on a surrogate only. They do not establish any of the required earlier input averages.
