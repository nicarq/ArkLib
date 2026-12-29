# Cancellation on projections of the setup held through the 45 earlier images

[The full estimate](allseed.md) uses the polynomial and energy extension here with a separate comparison per nonzero frequency. In particular it does not need to hold the projections of an entire space of frequencies simultaneously.

Use [noM.md](../terminal/noM.md) on the original fp32 experiment, with its notation Z for the energy of the 48 T₃ response products, V for the eight products from row 9 and r and v for their respective tilts. This argument handles any linear space of output frequencies for which the setup projections below are available simultaneously. It includes projections whose values are **determined** by earlier observations. No new independent challenge is introduced. The complementary frequencies still need a separate bound.

## Required comparison

Fix the input, ordinary query and returned root proposal. Put U for the first 4096 ordinary setup cells, equivalently 256 big slots. Let S be any fixed prime-field linear space of additive characters of the 48 outputs. These outputs are reduced ordinary ring products. For λ in S let Πλ(U) be the following six lists of 512 linear functionals on a logical cell y, after the fixed packing P. Here R is the degree-128 ring over the prime field.

    Πλ(U)[i,j](y) = Σ_{b=0}^7 λ[i,b](U[512b+j] · P y in R).

Require [tilt9.md](tilt9.md)'s 45-product comparison, also retaining these projections for **all** λ in S at once. Its uniform variables are the 45 raw Y=T₁[65:110] followed by their digit-grid extension. It may change neither the other X₂ entries nor the indicated Y₉ and its eight outputs. After dropping its restrictions the prior used for those retained data must allow the original uniform-U marginal for a nonnegative function of Π alone. The usual earlier corrections that preserve the prefix and then release it under the prior do this. This is a hypothesis on the comparison. Uniformity of the 45 products given the full U would be false.

In the response integral use the positive polynomial below in place of each exponential in Z. Project the resulting product to frequencies in S. This operation is averaging translations by the common annihilator of S, hence preserves nonnegativity. Under the stated comparison this **projected** factor costs at most the old 48 independent-grid prices, a multiplicative (1+2⁻³⁰)⁴⁸, and an additive error below 2⁻¹⁰⁰⁰ after centering Z,V. The V price stays as in tilt9.md. Here centered means that the factors exp(48rb+8vb) with b=115248 have been divided out, with zero tilt allowed. The available relative slack in [noM.py](../terminal/noM.py) is 10⁻⁶ nats. The rates are r≤.000105 or r≤.000201 as specified there and v≤.000224. The proof uses the ordinary trace with its two matrix hypotheses. A further tilt depending arbitrarily on the 45 products is outside the assertion.

## Replacing just the energy exponential

For one output write x for its digit energy, a=224·1540, b=224·514.5, A=a−b, W=224·16206. Then |x−b|≤A and the sum of absolute Fourier coefficients of x−b over the field vector is at most W by the first six digits in [bias.md](../terminal/bias.md) and the top-digit calculation in [imagehash.md](imagehash.md), including 1.5 for centering the top. Use even n and the polynomial

    G(x) = Σ_{k<n} (r(x−b))ᵏ/k! + exp(rA) ((x−b)/A)ⁿ.

It majorizes exp(r(x−b)) term by term on the remainder in absolute value. For x<b the truncated sum can be smaller than the exponential. For an upper bound on its **excess** one must also consider x>b. Taylor's remainder has the sign of (x−b)ⁿ at every real x, so the truncated part is always at most the exponential. Extend the positive polynomial once by the usual field-to-grid density. Under that grid the mean is b, and the last term has expectation below 2⁻³⁰. Indeed use |y|ⁿ≤(n/(eh))ⁿ(exp(hy)+exp(−hy)) with y=x−b. By Jensen this error is also relative to the exponential moment. Submultiplicativity gives the absolute Fourier sum bound

    Σ_{k<n}(rW)ᵏ/k! + exp(rA)(W/A)ⁿ.

| upper r | n | h | Fourier sum below |
|---:|---:|---:|---:|
| .000105 | 14 | .00097 | 2⁹² |
| .000201 | 24 | .00126 | 2¹⁶⁴ |

All the estimates in this note are checked arithmetically by [seedprice.py](seedprice.py). In particular the full sum costs at most 2⁷⁸⁷² even if no saving is taken for small S.

## Removing the L2 range indicator

At each L2 response column write z for the 128 logical integers. Use digits l,m in [−8,7] and the integer h with z=l+16m+256h. In the 48 products use these three digits with **unbounded h**. In the response energy use h reduced to [−8,7] modulo 16. These definitions agree with the actual digits on passage. The latter square is at most h² and still satisfies the high-plane upper bound used in [linearphase.md](linearphase.md). Replace the L2 selection by a fresh prospective mask with its original density. Use this extension and drop the range test while the integrand is positive, **before** the Fourier decomposition. It would be invalid to drop this indicator from a signed term.

The response tilt σ in this integral is at most .096·54.25·10⁻⁶/.88. The response weight per column is bounded by exp(σ·224·192). Together with the centered V tilt even the product of these bounds on all 1024 columns is <2⁹⁷⁰. The deterministic subtraction of the low-plane mean can be ignored in this estimate.

## A uniform column estimate

Fix a nonzero λ in S, and choose i with λ[i,b] nonzero for some b. Use the at least 170 indices k with 512i≤3k and 3k+2<512(i+1). The three addresses in each such column are disjoint, including across all selected k. After the indicated Y comparison, hold all entries except the independent uniform logical digits of rows 24 through 28 in these columns. Their addresses are checked in seedprice.py. No new conditions on the five masks are necessary. In one column the response has the form

    z = τ + Σ_d c_d · P x_d

over the integers with negacyclic reduction, x_d uniform logical digits in [−8,7]¹²⁸ and the masks c_d of weight 31. Here and below the estimates are uniform over the translation τ, even when it uses the actual setup. For the three functional values at j=3k−512i and the next two positions write γ₀,γ₁,γ₂. Against the unrestricted uniform-U marginal they are independent and uniform in the **same** linear space of functionals, the image of the displayed map defining Π. Consequently

    θ = γ₂/256,    α = γ₀−θ,    β = γ₁−16θ

are again independent and uniform in that space. Division here is in the prime field. The phase on this column is e_q(θ(z)+α(l)+β(m)), where e_q(t)=exp(2πit/q).

Expand the periodic part e_q(α(l)+β(m)) on (ℤ/256)¹²⁸. Its absolute Fourier sum is ≤16¹²⁸ by Parseval. Each scalar squared digit of the energy extension has period 16,256,4096 respectively and is at most 64. Its absolute Fourier sum is at most 64 times the square root of its period. Thus on the common period 4096 the periodic exponential weight has Fourier sum ≤exp(σ·224·64·(4+16+64)). The absolute coefficients in these estimates do not depend on θ. For any resulting real-frequency shift δ the remaining expectation in the five independent x_d has absolute value

    ∏_d |E_x e_q(θ(c_d · P x)) exp(2πi δ·(c_d · P x))|.

The translation contributes only a phase. Drop the fifth factor. Average the product over θ, using Hölder with fourth powers. Each fourth moment is at most (513/12288)¹²⁸. To see this, expand four independent copies. Orthogonality at θ forces the difference y=x₁+x₂−x₃−x₄ to vanish. In detail, for y≠0, c_d · P y is nonzero by the short sign injection and its coefficients are at most 31·60 in absolute value. A further packing gives a nonzero vector bounded by 3720, a unit on both small signs since 2·3720²<q. A nonzero λ[i,b] therefore detects it as U[512b+j] varies. This proves the orthogonality claim even for a dual supported on a single CRT sign. At y=0 the scalar collision probability for two sums of two uniform 16-letter variables is (16²+2Σ_{j=1}^{15}j²)/16⁴. It multiplies across 128 letters.

Thus after removing translation phases the mean absolute envelope per selected column is below

    exp(σ·224·64·84) · (16·513/12288)¹²⁸ < 2⁻⁶³.

The mean is taken after forming the envelope, not at an arbitrarily fixed seed. All 170 envelopes use disjoint setup addresses under the marginal and multiply. The retained translation, other rows, opening restrictions and earlier setup need no conditional independence. At each fixed prospective mask the bound is the same, so average the masks without a union cost. With the absolute Fourier sum and even the full deterministic weight charged again the result costs <2^(7872+970−170·63). The earlier selection and digit densities fit inside the stated error.

## The constant term and the energy cutoffs

Use the positive projection first, dropping restrictions that involve the released Y grid. This includes the individual energy and operator tests on those Y products. After the expansion only the constant term needs the sharp response price of linearphase.md. On that term restore the **aggregate** caps for indices 65 through 108. The original separate indicators for T₁[0:65] may stay. The price of all the following grid failures is below 2⁻²⁵⁰⁰ before the deterministic weight 2⁹⁷⁰.

* The physical energy cap is 44·687165. The independent-grid mean is 44·128·4816. Hoeffding uses a sum of squared ranges 44·128·416·64², since 416=32+4·96.
* At each odd frequency use 44·128·22500. By [highraw.md](highraw.md) the exponential bound there at 10⁻⁴ on the independent grid is raised to the 44th power. Sum over 64 conjugate representatives. Charge product 109 entirely by its deterministic bounds as in [generaltrace.md](generaltrace.md).

These caps give exactly the original Schur ceilings. No earlier mask comparison needs a Y-dependent restriction in the low integral. Every other part of the constant term is the original prior estimate with V paid by tilt9.md, using only the retained data there after forgetting Π. These conclusions use the original zero-frequency term of the polynomial, for which the uniform-grid comparison above is valid. They do not give independence of the response images conditional on the setup.

## What remains

In a proposed use of this comparison separate frequencies in S first and average the complement on the actual uniform fibers retaining X₂, Y₉ and its products. A sufficient complementary estimate is that for each fixed λ outside S the joint mass where its scalar functional on the response products vanishes on the remaining directions is at most 2⁻⁹⁰⁵⁰. Here one may take 2⁻⁵⁴⁰⁰ at r≤.000105. This is the probability that the **linear part** vanishes, including when the actual value on the fiber is nonzero. The resulting absolute errors are small by the 970-bit deterministic bound and the table above. The condition concerns each fixed λ separately. No union over all field duals is needed. The proof of this estimate, or a smaller weighted sum of the same errors, is open in this argument.
