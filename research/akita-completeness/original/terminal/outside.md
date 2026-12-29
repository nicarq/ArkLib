# The nonresponse blocks of J on an arbitrary fixed prefix

Use the exterior and notation of radial.md, with its correction to the budget in tierprice.md. Before exposing the independent binary comparison, hold all actual Z₂ and O₂ cells fixed, including their joint dependence. There is no assumption on their rank, Fourier coverage or energy. The 2400 T₂ cells are at their packed means as required by the exterior comparison. This result does require the independent binary grid or a valid previous domination by it, with its own costs. It does not justify that comparison.

Use rows Z=0,…,5, O=6, T=7,…,10 and I=11. Replace the 192 binary cells in I by the packed mean M=pack(−1/2) and call this mean exterior Y. In local column units the O row has actual opening values on [0,240) and M afterwards. Rows T are entirely M and I has M on [0,272) followed by zero. Compute G,R of radial.md on Y, using millions. Define

    U = 2‖R_ZO‖² + ‖R_OO‖² + 4‖R_ZT‖² + 4‖R_OT‖² + ‖R_TT‖²,
    D = 4‖R_ZI‖² + 4‖R_OI‖² + 2‖R_TI‖² + ‖R_II‖²,
    L = (2/10⁶) max_f ∑_{r,j} |Ŷ_{rjf}|²,
    t = 4·56·3.25·128·10⁻¹² ∑_{r,80≤j<272} ‖Y_{rj}‖²,
    s = .000448·105 L.

All matrix norms here are Frobenius. Frequencies f are the 128 odd exponents, with the unnormalized evaluation. On the actual binary comparison, except on an event of conditional probability at most 2 exp(−105),

    J−J_ZZ ≤ U+(√(D+t+2√(s(t+2D))+2s)+.39)².

This permits arbitrary additional indicators. To remove the event, bound the original event by one first. Neither tilting with another score on the suffix nor conditioning on a later admission preserves the displayed failure probability. The inequality on the retained paths can coexist with another integration of that same suffix. Example sufficient bounds from outside.py are

| U | D | L | t | upper bound |
|---:|---:|---:|---:|---:|
| 100 | 4 | 56 | .44 | 123 |
| 130 | 8 | 65 | .55 | 164 |
| 250 | 20 | 80 | 1 | 310 |

The remaining statistics can be computed without square Gram matrices on Z. For rows r,u the unshifted block at f,g is zero outside g≡f mod 64. On that quartet it is

    (1.75·1{f=g}−.25·1{f≠g})·10⁻⁶ ∑ⱼ conj(Ŷ_{rjf}) Ŷ_{ujg}.

The shift subtracts 1.4 on the O diagonal and the stated 23X at the two first roots. Hence the Z interactions need only the sums of Ŷ on all columns, on the first 272 and on the first 240 columns, and the correlations with the actual opening on those 240 columns. The T and I interactions with O similarly need just its sums. This reduction alone does not bound those quantities over earlier randomness.

## Proof

Let ξ be the centered binary fluctuation, the packing of independent fair signs divided by two on the 192 affected cells, zero elsewhere. Write G_AB for the bilinear unshifted Gram block between two sets of rows A,B with the same scaling as G. The last-row contribution to the actual J equals the squared Euclidean norm of a vector d+m+n stacking four real matrix spaces. Here d has the four blocks of D with factors 2,2,√2,1, and

    m=(2G_Zξ,2G_Oξ,√2 G_Tξ,G_Iξ+G_ξI),
    n=(0,0,0,G_ξξ).

The covariance of the sign-linear vector m has trace at most t. Indeed the squared norm of m is at most four times the squared norm of G_Yξ. At each frequency E|ξ̂_g|²=56 and distinct cells are independent. Sum the squares of the displayed quartet formula using 1.75²+3·.25²=3.25, then Parseval on Y.

The operator norm of the covariance is at most v=.000448 L. Write G_Yξ=A_Yᵀ A_ξ using the stacked output-weighted convolutions divided by 1000. Dropping output weights in favor of 2, diagonalizing convolution and using Cauchy at each frequency gives ‖A_Y‖op²≤L. For any deterministic real vector b substituted for the signs, the corresponding fluctuation has squared norm at most ‖b‖²/2 by packing. Thus ‖A_ξ‖²_F≤112·10⁻⁶ ‖b‖² by the exact trace formula for the weighted convolution. Multiplying by four proves the operator bound.

For 0<u<1/(2v) Gaussian linearization and cosh(x)≤exp(x²/2) dominate E exp(u‖d+m‖²) by the same integral with standard normal inputs. Diagonalizing the covariance and using −log(1−x)≤x+x²/(2(1−x)) gives

    log E exp(u(‖d+m‖²−D−t)) ≤ u² v(t+2D)/(1−2uv).

Substitute u=√105/(√(v(t+2D))+2v√105) in Markov's inequality. Outside mass exp(−105), the squared norm is at most D+t+2√(s(t+2D))+2s. Zero covariance gives the deterministic version.

Finally G_ξξ is positive semidefinite with trace 224·10752/10⁶, since each sign cell after packing has squared length 56. At a fixed frequency the 384 real projection coordinates of the 192 cells have joint subgaussian proxy 28 times the identity. Indeed within one cell every unit projection has squared logical coefficient norm 112 before dividing by two, by the paired phase argument of adaptpoint.md. Independent signs and cells give the proxy. The Gaussian integral for the squared norm now gives

    Pr[∑ⱼ |ξ̂_{jg}|² ≥ 2.6·56·192] ≤ exp(−192(2.6−1−log(2.6))).

A union over 128 frequencies costs less than exp(−105). Using the operator bound as for A_Y and multiplying by the trace gives ‖n‖²<.39². The triangle inequality proves the result.

## Diagnostic

The optional outside.cpp uses only standard C++17 and takes directories containing an L3_n0_input.i8 array with the first 5904 physical cells of the prospective L3 input. Its outputs after each name are J_ZZ, the five summands of U, the four summands of D, L,t,U,D and the conditional upper bound. In the 24 iid prefix files iid00-1 through iid11-1 and iid12-fresh through iid23-fresh the largest U was 96.61 rounded up, D≤3.28, L≤54.17, t≤.429. The conditional upper quantity ranged from 97.57 to 116.55 rounding outward. On zero-1 it was 1201.66, mainly due to 4‖R_ZT‖² of 664.48. These are floating diagnostics on a finite sample. They give no incidence or uniformity conclusion.
