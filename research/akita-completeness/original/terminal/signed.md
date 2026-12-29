# Signed comparison for prospective masks

Use the measures, five-row design, plane cuts, leading plane P, λ, centered C and earlier premises of terminal/pairedshape.md and universal/allseed.md except for the matrix tables. Write R=C−λPPᵀ, ρ≥max |Rii|, δ_j=max Rii on mask row j, d≥δ_j−λmin(Rjj) for every j. Use these upper bounds, with f=‖R‖, W=tr R², A=31∑δ_j, α=‖Q_jP‖², q=tr Q_j R² and v=‖Rjj‖ on each markable row. Operator norms are absolute. Keep the original plane limits. No sign restriction on δ is needed.

    matrix   λ      W     f     d    ρ    α     A    q   v
    0        23.5   150   4   .65   .1   .15  −9   22  1
    1        25    1100   4  1.40   .1   .18  −7  185  1.6

Run signed.py with original/terminal, original/l3 and original/universal on PYTHONPATH for a bound below exp(−92.29) on the same qualifying event, apart from the same external charges. The conditions remain unpaid. signedstats.py takes a runs directory as a floating-point diagnostic.

## One row

Put e=2/1230. First take out exp(tA) exactly by fixed cardinality. Freeze all other rows, including previously replaced ones, with arbitrary linear field b+u at the current row. Set Kjj=Rjj+(d−δ_j)I≥0. At tilt τ=t, or τ=t/(1−γ) on a marked row after Hölder, the remaining diagonal block has exponent τ xᵀKjj x−31τd. Linearize Kjj with an independent Gaussian, writing the resulting field as L. Use terminal/envelope4.md at activity a=h exp(−τd). Then a^−31 cancels exp(−31τd) to h^−31. Interpret the product of (1+a cosh L_i), with modified pinned activity 126a/[123(1+a)³], as an unnormalized sparse independent sign sum over X. Interpret exp(e‖L‖²/2) as an independent Gaussian Y of covariance eI, extending through the absent coordinate. Integrate the linearizing Gaussian back. The integrand has field on X+Y and quadratic τ(X+Y)ᵀKjj(X+Y). For each X_i² take out exp(τd X_i²) into its activity, leaving diagonal coefficient Rii−δ_j≤0 on X. Drop this nonpositive diagonal. Ordinary activities become h, and the pinned activity is at most u*=126h/[123(1+l)³] with l=h(1−τd+(τd)²/2−(τd)³/6)≤a. Increase this activity in the unnormalized sum. The checker verifies u*≤h. After normalization the row log constant is bounded by

    z=log[F(126l/(1+l)²) h^−31 (1+h)^126 (1+u*) / 2^98].

Here F is the monotone Bessel bound in envelope4.md. charge uses the series and exponential bounds of dualcert.adj at a rounded-down argument.

Replace independent X_i one at a time using a scalar linear bound at base field b_i. The quadratic on that site is zero. In common grades take g_h(x)=log[(1+h cosh x)/(1+h)] with pinned activity u* and zero at the absent site. Use k_i=g_h(b_i), m_i=g'_h(b_i) and variance s=9/32 by global curvature. In marked grades take k_i=c b_i²/2, m_i=c b_i and s=c on every site by terminal/plainprice.py, with h=.250,…,.320 and c=.131+.4h. Translate Y by its field b as well, adding e‖b‖²/2 to the constant.

On the augmented space put

    K=R+diag(d−δ_j),  H=R−diag(Rii),
    M=[[H,K],[K,K]],  S=s+e,   Z=(√s I,√e I)ᵀ/√S,
    B=diag(√s,√e) M diag(√s,√e)/S.

The off-row couplings are on X+Y on both sides. Thus successive replacements produce exactly these off-blocks. Without markings the remaining cost is the Gaussian quadratic with matrix tB, covariance SI, and mean m=(√(S/s) g'(b),√(Se)b).

For a marked row write p=1/(1−γ). Use Hölder on that row at its turn of substitution, retaining the usual probability to the power γ. In the scalar bound at p b the mean becomes p times the former mean and the field cost p² times the former cost. Raising the conditional Gaussian integral to 1/p is equivalent to covariance pSI and the former mean, except that the local determinant det(I−2tpS Bjj)^−1/2 is raised to 1/p. This follows by square completion with precision I−2tpS Bjj. The determinant factor is ≥1 since tr Bjj=e tr Kjj/S≥0, so increasing its exponent to one is allowed. The row constant z is charged with weight 1/p, the field cost with weight p. This works before replacing any other row. Global strict positivity of the final Gaussian precision after subtraction of the quadratic implies each required principal positivity.

## Bounds on B

In geometry use D=d+ρ and c*=ρ+D(√(e/S)+e/S). Compared to ZRZᵀ the upper left correction has norm ≤ρ, the off-diagonal correction ≤D√(e/S), the lower diagonal correction ≤De/S. Hence ‖B‖≤f+c*=b*, ‖BZP‖≤c*, and λmax(PᵀZᵀBZP)≤ρ+2eD/S. A markable block has norm ≤v+c*. The scalar diagonal entries of K lie in [0,d], so

    tr B≤1536eD/S,   tr B²≤W+2(e/S)1536D².

Indeed tr H²≤W and the total weight of K squared in tr B² is (2se+e²)/S²≤2e/S. The same argument gives the per-row bounds 128eD/S and q+2(e/S)128D², with some extra slack in the code. Use the ordinary spectral series at x=2tS with 1−xb*>0. In marked grades geometry takes S at its minimum while x uses its maximum. Use the determinant update and inverse bounds of pairedshape.md with Q lifted to both copies. For one mark the update norm before inflation uses xv'+x²(b*)²/(1−xb*) with v'=v+c*. No positivity of marked blocks is used. The linear profile in plainprice.leading takes (c+e) times the inverse factor, with the sum of weighted constants in place of adj. Keep the clip 51. All constants supplied to the scalar estimate are positive.

For common grades let b be the physical plane field with squared norm ≤1140. On ordinary sites g'_h(b_i)/b_i lies in [p,H₀] for p=h/(1+h) and H₀=1/(4(1−h²)) by pairedshape.md, on the remaining sites in [0,H₀]. With k=(p+H₀)/2,

    ‖m−(kS/s)Zb‖²/‖b‖² ≤ (S/s)((H₀−p)²/4+.032 k²)+Se(1−k/s)².

Apply the translation calculation of rowschur.md with this radius and the B bounds. For the field values use the ordinary quartic p(1−3p)/24 of fewplane, plus e‖b‖²/2. Bound the pinned site by the ordinary site and retain only the absent-site angular subtraction, whose argument is .015 p‖b‖²/4. The original prospective clip still uses both sites. No earlier signed Fourier estimate is changed by this deterministic conditional mask price.
