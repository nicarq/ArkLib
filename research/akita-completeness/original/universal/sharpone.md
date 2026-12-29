# Only middle response energies in a third-stage score

Fix any input and ordinary query of [Challenge](../Challenge.lean). The displayed remaining hypothesis is sufficient for the third field in the original [fresh experiment](outputlaw.md).

    Pr_fresh[three successes and J > 39/40] ≤ .967·2⁻¹³⁶.

J reads all 300 T₂ image values and only the 1024 **middle** response energies. It uses the ordinary opening certificates of [lowcharge](lowcharge.md), the pre-draw low fee there and the pre-draw high ceilings below. There is no rank condition on the request. The success event itself still uses all actual masks and responses. The residual estimate is open, including control of earlier quantities that enter this score. In particular a bound on middle energies alone would be insufficient.

## Low charge

Use the B₀ construction in lowcharge with coefficients (60,100,95,17) instead of its first polynomial. No primary or secondary images are removed. Use the identical comparison orders and rule for choosing the table or pre-draw fallback. The new prices u in units 10⁻⁴ for the parts of sizes 128 and 64 are

| Case | 128 | 64 |
|---|---:|---:|
| 7+5 | 1043 | 1569 |
| 4+4 | 1558 | 2062 |
| 2+2 | 5150 | 6363 |
| 12 | 4712 | 6174 |

The proof is exactly the polynomial argument of lowcharge, including the lower adjustment when the two cell energies differ. In the 7+5 case throughout, the fee is .22175. This jointly controls the signed linear term and the three higher powers. Collapsing the four moments into one test before Markov allows their excursions to share one probability bound.

## One pair of high planes

Fix X₂ before proposing the masks. Use the [highpair](highpair.md) notation for an input pair p,p+512, p<512. The inclusion bound .246 still gives the quadratic proxy v=.266, since the same first-three-term discriminant check passes in [sharpone.py](sharpone.py). Let M be the unweighted map to the 256 response entries and let W be diagonal with weights 1,2,2,2 repeated. Put A=MMᵀ and G=W^(1/2) A W^(1/2). Thus T=tr G is as in highpair. In the unitary negacyclic Fourier basis the 128 blocks Aₖ are the Grams of the two-by-thirty matrices of cell evaluations. Let hₖ₊, hₖ₋ be upper bounds for the ordered eigenvalues of **2Aₖ**.

A convenient bound L on the largest eigenvalue of G follows from replacing each Aₖ by (hₖ₊/2)I in the positive semidefinite order. The nonzero eigenvalues of the resulting weighted Gram are unchanged on moving the diagonal square root to the opposite side of W. In the Fourier basis W couples exactly the four modes congruent modulo 32, with block 2I−11ᵀ/4. Indeed the removed diagonal is the indicator of physical multiples of four, and the common odd-root twist cancels. For the quartet of upper values e₁≤…≤e₄ the required eigenvalue bound becomes that of

    diag(e) − sqrt(e) sqrt(e)ᵀ/8.

The upper endpoint e₄ works. For e₃<x<e₄ another sufficient bound is

    e₄/(e₄−x) ≥ 8 + Σ_{j≤3} eⱼ/(x−eⱼ).

This is the Schur complement after inverting the positive leading block of xI minus the displayed matrix. The integer checker rounds the left down and the terms on the right up to millionths, using only successful upper endpoints. Take L at least one and at least every quartet bound.

Write V=Σₖ,± hₖ±² and U=Σₖ,± hₖ±³. We have

    tr G² = tr(WAWA) ≤ tr(W²A²) ≤ 13 V/16,
    tr G³ ≤ U.

The first inequality is Frobenius Cauchy on WA and AW. The diagonal entries of W² in Fourier coordinates are 13/4. For the cubic bound use A^(1/2)WA^(1/2) ≤ 2A and eigenvalue monotonicity.

Let s=.85. The Gaussian integral of highpair gives a log moment bound for exp(s‖W^(1/2) Mξ‖²/(2vL)). Keep the first two powers in the log determinant. From order three onward use tr Gʲ ≤ L^(j−3)U. Thus the log moment is at most

    ½(s T/L + .36125·13V/(16L²) + .686 U/L³),

where −log(1−s)−s−s²/2 ≤ .686 by the rational exponential check. Because 304 ln 2 < 211, the squared norm exceeds the integer ceiling below with probability at most 2⁻¹⁵².

    Q = floor((266/850)(.85T + 211L + .36125 ceil(13V/(16L)) + .686 ceil(U/L²))).

For T=0 set Q=0. Apply the same high-digit interpolation as highpair to Q, including its zero convention, to obtain the pair ceiling Hₚ. This is simultaneous at cost 512·2⁻¹⁵² without conditioning on response success.

There is an optional free improvement. If mₚ is the actual packed **middle** energy summed over this pair, replace Hₚ by the smaller of itself and

    floor((1+isqrt(Q) + 16(1+isqrt(mₚ)) + 170)²/65536).

Indeed on admission z=d₀+16d₁+256d₂. The weighted triangle inequality gives 256√H_actual ≤ √Q +16√mₚ + 8√448. In this step mₚ occurs in column 3p+1, while the new bound is used at 3p+2 modulo 512. Neither version reads the actual high or low energies.

## Replay of the spectral ceilings

[sharpone.cpp](sharpone.cpp) takes the same certified roots as highpair, rounded in units 1/65536. Each real or imaginary projection has absolute error at most 2048/65536 by the checked cell coefficient bound. For the approximate two-by-thirty matrix, truncate its two diagonal and real and imaginary cross Gram entries toward zero to integers a,b,x,y. This changes the Gram in operator norm by less than 1+√2. Hence upper bounds on its doubled eigenvalues are

    e± = a+b ± ceil(sqrt((a−b)²+4(x²+y²))) + 6.

The 6 covers twice the truncation norm and one unit for the smaller root. The original projection error changes each singular value by at most √120/32 by the Frobenius bound. Thus upper bounds h for the true doubled eigenvalues are e + ceil(√e) + 1, since 2√2·√120/32<1. Use both conjugate roots in the sums. The checker outputs Q,H for each p.

## Probability and check

Replace the high terms by these ceilings before evaluating B₀ with the revised low polynomial, yielding J. No other values of X₃ are used beyond the retained images and middle plane. Apply [Stock.third_of_draw](../DrawLaw.lean) as in lowcharge. For P use the exact unconditional test, with no mass below the admission floor. For E the two opening exclusions still cost at most 2·2⁻¹⁴⁶. In O count one polynomial, both of its probabilistic low options, the common exceptions and the high pairs. In units 2⁻¹³⁶ this costs

    18·1.01²/4096 + 2⁻¹⁸⁰ + 512/65536 < 1/80.

There is no hypothesis of independence between any of the three digit planes, the T₂ images or the earlier quantities. This price is for J alone. It is not an automatic union with the other lowcharge or tier174 alternatives.

Run with the prerequisites of highpair and lowcharge, including their checks.

    python3 -B sharpone.py
    c++ -std=c++20 -O3 -ftrapv sharpone.cpp -o /tmp/sharpone
    c++ -std=c++20 -O3 -ftrapv open8.cpp -o /tmp/open8
    python3 -B sharpone.py ../Roots.lean /tmp/sharpone /tmp/open8 /path/to/runs ...

Under the same driver interpretation as lowcharge, all 142 records pass, charging 2f(−4.816) at all-zero X₂. The maximum score is below .971208 before using mₚ and below .924991 with it. The largest mean high ceiling is below 1624 before that refinement and below 1305 with it. The scores use parameters tuned with saved records. These calculations do not evaluate the remaining probability on the honest law.
