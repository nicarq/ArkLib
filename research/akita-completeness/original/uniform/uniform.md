# Uniform probability at the mean

Work with a fixed actual physical source, integers lifted to reals. For independent inner-shell masks in dimension d=128 at weight 31, the centered response energy
```
Y = ‖Σᵢ Lᵢ cᵢ‖² − 31 Σᵢ Eᵢ
```
satisfies Pr(Y≤0)>.02812, independently of any shape conditions on the source. Here Lᵢ stacks negacyclic products by cells of row i, Eᵢ the sum of their squared coefficients. No nondegeneracy of the off-diagonal or diagonal terms is needed. This gives an energy test only. L4 can subtract its encoding cost and T has none for cap-passing outputs. The [L5 Fourier bound](range5.md) handles the remaining range check under one column test. This is a written mathematical proof with finite integer checks. [Fourth.lean](../Fourth.lean) checks the final one-sided implication with the constant 4.849.

## The diagonal variance lemma

Use the full signed shell of 31-sparse vectors in dimension d with uniform supports and independent signs. Write P₀, E₀ for its law. Put I={max over odd ℓ of |c(ω^ℓ)| < 13−351·2⁻⁴⁸} with ω=exp(πi/d). The conditioning probability θ=P₀(I) is ≥α=.7115. For any symmetric zero-diagonal negacyclic H and D=cᵀHc,
```
E₀[1_{Iᶜ} D²] ≤ B E₀ D².
```
The scalar B is certified by the calculation below. This is the new finite ingredient.

Define Rₐ=Σⱼ cⱼ c_{j+a}, where the sum is over j=0,…,d−1, and extend c antiperiodically with c_{j+d}=−cⱼ. Because H is symmetric negacyclic with zero diagonal, D is a linear combination of Rₐ for 1≤a<d/2. Indeed R₋ₐ=Rₐ, R_{d−a}=−Rₐ and R_{d/2}=0. Raw sign averaging gives E₀RₐR_b=d (31)₂/(128)₂·1_{a=b}, since an edge must occur twice. Use the polynomial P from round.json, ascending integer coefficients divided by 2¹³²⁰. uniform.py checks P≥0 on [0,961] and P≥1 from 168.9999 to 961 by clearing denominators in (1+t)^124 P((l+rt)/(10000(1+t))) for consecutive interval endpoints in units of .0001, subtracting 1 inside before clearing on upper intervals. The bound 31²=961 follows by triangle inequality. Thus the average over odd roots multiplied by 64 is an upper bound for the indicator of Iᶜ because conjugate pairs coincide.

Let 𝔄 denote average over odd roots, so 𝔄(ω^n)=χ(n)=0 unless d divides n, then (−1)^(n/d). The matrix computed by tilted.gram divided by its scale has entries
```
𝔄 E₀[Rₐ R_b P(|c(ω)|²)] / E₀ Rₐ².
```
Its maximum absolute row sum multiplied by 64 is at most B. Symmetry and 2|xy|≤x²+y² give the variance lemma. The scalar calculation similarly gives θ≥1−64 E₀ P(|c(ω)|²). Below is a derivation of the entries including every scaling factor.

## Evaluation of the weighted matrix

Introduce indeterminates x,y,z and tⱼ=xωʲ+yω⁻ʲ. Write
```
F=∏ⱼ(1+z cosh(tⱼ)),   U(t)=∂ₜ log(1+z cosh(t)),   V(t)=∂ₜ U(t).
```
For the full-shell expectation of signs with support count recorded by z, F is the generating series. Coefficient [z^31] divides by binom(128,31) to average. The diagonal derivative (k!)²[x^k y^k] inserts |c(ω)|^(2k). F is radial through total degree 248 since in log F only even powers occur and Σⱼω^{mj}=0 for nonzero even m with |m|<256. Write F_{i,k}=(k!)²[z^i x^k y^k]F. Newton recurrence on the 128 factors gives
```
i F_{i,k}=128 Σ_{h=1}^i (−1)^{h+1} Σ_{j=0}^k binom(k,j)² F_{i−h,k−j}
                       ·2^{-h}Σ_{r=0}^h binom(h,r)(2r−h)^{2j}.
```
This is tilted.radial, initialized F_{0,k}=1_{k=0}. Define pₙ(z)=∂ₜⁿlog(1+z cosh t)|₀ for positive even n. The coefficient of z^h is the final sign average above with 2j replaced by n, times (−1)^{h+1}/h, by the logarithm expansion. Integrality follows since the sign moment counts assignments of n labeled factors to h indices with even occupancies, and cyclic renaming of the indices acts freely for n>0. tilted.deriv uses these integers.

Under the product tilt, the first moment at j is Uⱼ=U(tⱼ), and centered second moment Vⱼ=V(tⱼ). Products of moments at distinct sites factor as formal series. Therefore the factor multiplying F for the insertion of RₐR_b is
```
(Σⱼ Uⱼ U_{j+a})(Σⱼ Uⱼ U_{j+b})
+ Σⱼ Vⱼ(U_{j+a}+U_{j−a})(U_{j+b}+U_{j−b})
+ 1_{a=b} Σⱼ Vⱼ V_{j+a}.
```
The three terms count zero, one and two paired centered factors respectively. This formula includes the two possible single-vertex pairings on an identical edge. The extension U_{j+d}=−Uⱼ and V_{j+d}=Vⱼ gives the correct wrapped signs. Only even total degrees appear in every site sum, so each sum over j selects zero net harmonic and contributes d, again because 248<256.

Let Uₘ denote harmonic m, the terms of U(x+y) with x-degree minus y-degree m, and analogously Vₘ. These subscripts now indicate frequencies rather than sites. For m≥0 and l≥0 the coefficient of x^{l+m}y^l is p_{2l+m+1}/((l+m)!l!) in Uₘ for m odd, and p_{2l+m+2}/((l+m)!l!) in Vₘ for m even. Negative harmonics swap x and y. Let brackets [A] denote the functional Σₖ Pₖ(k!)²[z^31 x^k y^k](FA) for Pₖ the numerator of the polynomial coefficients. For positive odd m,n write
```
Aₘₙ=[UₘU₋ₘUₙU₋ₙ],
Bₘₙ^±=[UₘU_{±n}V_{−m∓n}],
Cₘ=[VₘV₋ₘ]  (even m≥0).
```
The matrix numerator has entries
```
Σ_{m,n odd>0} (2d² Aₘₙ +4d(Bₘₙ^+ + Bₘₙ^-))(χ(ma+nb)+χ(ma−nb))
+ 1_{a=b} d (C₀+2 Σ_{m even>0} Cₘ χ(ma)).
```
Indeed paired positive and negative harmonics contribute 2cos per factor in the first product. In the single-vertex term each neighbor sum contributes 2cos independently for both signs of its harmonic, then two choices per relative sign. Averaging cos cos contributes half the two χ terms. In the last term paired harmonics give 2cos except at zero. The denominator is 2¹³²⁰·128·binom(126,29). Only pairs a,b of equal 2-adic valuation contribute, since m,n are odd.

For clarity, the linear algebra in tilted.py first contracts F with the polynomial into L[k][i], the bracket applied to z^i(xy)^k/(k!)². All z-products truncate at 31. The local function U(m,k) returns the z-polynomial for the derivative (k!)²[x^k y^k] of a harmonic pair UₘU₋ₘ or VₘV₋ₘ determined by parity. Aco contracts one such pair with L using the squared binomial for products of radial terms. For B with relative sign η let s=|m+ηn|/2. Terms of UₘU_{ηn} have bidegrees k±(m+ηn)/2. The V factor contributes the complementary bidegrees up to t,t. Bco uses the resulting binomial pair binom(t,k+s)binom(t,k−s). Splitting the U pair between its two factors contributes binom(k+(m+ηn)/2,l+m)binom(k−(m+ηn)/2,l) with l the y-degree of Uₘ. This yields exactly B in the code. small.py compares the same evaluator against exhaustive sign and support enumeration using integer negacyclic polynomial evaluation at (d,w)=(8,3),(8,5),(16,3).

## Assembly of the shape-free bound

For the rest of the proof use B=.372, α=.7115, p=31/128, aⱼ=(31)ⱼ/(128)ⱼ in falling factorials, a=a₂. Conditional means of each mask vanish by global sign, conditional covariance is pI. Indeed signed shifts and odd substitutions preserve I. For distinct i,j put g=gcd(j−i,d), u=1+d/g, v=(1−u)i. Substitution X↦Xᵘ followed by multiplication by Xᵛ fixes coordinate i and negates j. Shifts equalize the diagonal, whose sum is 31.

Let Hᵢⱼ=LᵢᵀLⱼ off diagonal, Hᵢᵢ=LᵢᵀLᵢ−Eᵢ I on diagonal, fᵢⱼ=‖Hᵢⱼ‖²_F. These blocks are negacyclic. They have equal squared row and column norms fᵢⱼ/d, the diagonal blocks have zero diagonal, and every singular value occurs at least twice by conjugate pairing of odd roots. Hence ‖H‖²_op≤f/2 and tr((HHᵀ)²)≤f²/2.

### Pure diagonal terms

For a single diagonal quadratic D=cᵀHc, E₀D²=2af, E₀D³=8a₃ tr H³ and
```
E₀ D⁴ ≤ M (2af)²,
M=[36a₄+(48(a₃−3a₄)+8(a−6a₃+9a₄))/d]/(4a²)<8.257.
```
To see this, expand over unordered edges of weights 2Hᵢⱼ. In the third power only triangles contribute. In the fourth the cases are one edge four times, pairs of doubled edges meeting or disjoint, and cycles on four vertices. With S=2f, P=8ΣᵢⱼHᵢⱼ⁴ and R=16f²/d the exact sum is
```
aP +6a₃(R/2−P)+3a₄(S²−R+P)+3a₄(16 tr H⁴−2R+2P).
```
Here R sums the squared incident sums of squared weights over vertices. The trace counts all ordered length-four cycles, so subtract 2R−2P for repeated opposite vertices. Apply P≤8f²/d and tr H⁴≤f²/2 with nonnegative coefficients.

If f>0 let β=E₀[1_{Iᶜ}D²]/(2af)≤B. Cauchy on the discarded fourth moment gives, with E now denoting conditioning on I,
```
E D⁴/(E D²)² ≤ θ(M−β²/(1−θ))/(1−β)²
                ≤ ((√M−β)/(1−β))² ≤ K_D=((√M−B)/(1−B))² <15.867.
```
The middle step follows from M(1−θ)+β²/(1−θ)≥2√M β. When θ=1 the result is immediate. For independent centered Dᵢ their sum has fourth moment at most K_D times squared variance, since K_D≥3 covers all two-pair terms. This already handles no cross terms, including the deterministic case.

### Cross terms

When W=Σ_{i<j} fᵢⱼ>0, normalize Y by √V, V=4p²W. Use Dᵢ=cᵢᵀHᵢᵢcᵢ/√V and D=Σ Dᵢ with sᵢ=E Dᵢ², s=Σsᵢ. For each nonzero edge put
```
eᵢⱼ=fᵢⱼ/W,   dᵢ=Σ_{j≠i} eᵢⱼ,   Cᵢⱼ=Hᵢⱼ/√fᵢⱼ,
Zᵢⱼ=cᵢᵀCᵢⱼcⱼ/p,   X=Σ_{i<j}√eᵢⱼ Zᵢⱼ.
```
Then Y/√V=X+D, E X²=1, E XD=E XD³=0 by independent global row signs. For an edge oriented from i let C=Cᵢⱼ, Q=Eⱼ Zᵢⱼ²=‖Cᵀcᵢ‖²/p. The matrix R=CCᵀ−I/d is zero-diagonal symmetric negacyclic, with ‖R‖²_F≤1/2−1/d and largest eigenvalue ≤1/2−1/d. Since ‖c‖²=31,
```
E Q=1,  E(Q−1)²≤v=2a(1/2−1/d)/(αp²),   v<2.
```
This uses the raw second moment for cᵀRc and division by α. For a raw linear form E₀(cᵀy)⁴=3a‖y‖⁴+(p−3a)Σ yⱼ⁴. Transfer one row of Z first and apply this formula. The first term uses E Q²≤1+v. For the second transfer the other row too. Each column of C has squared length 1/d, so Σₖ E₀ (Cᵀc)ₖ⁴≤(3a+p−3a)/d=p/d. Thus
```
E Zᵢⱼ⁴ ≤ J=3a(1+v)/(αp²)+(p−3a)/(α²p³d).
```
In E X⁴, meeting pairs of doubled edges have cost ≤1+v by Cauchy on conditional second moments, disjoint pairs exactly 1. Simple four-cycles have expectation bounded by 1/2, since integrating the four covariances gives the trace of four oriented C factors, two bounded in operator norm by 1/√2 and two in Frobenius norm by 1. The product of the four square root edge weights is ≤half the sum of the two opposite-edge weight products. Each disjoint pair occurs in at most two such cycles. Including 24 orders this adds at most 12 times the disjoint pair sum. Combined with six orders for doubled edges, every distinct pair costs at most 18. Hence E X⁴≤F=max(9,J).

### Mixed terms

First, for a given endpoint i,
```
E Dᵢ² Zᵢⱼ² = E Dᵢ² Q ≤ w sᵢ,
w=(1+4a₃(1/2−1/d)/(ap))/(1−B).
```
Indeed E₀[(cᵀHc)²(cᵀRc)]=8a₃ tr(H²R) by the same triangle count, or by polarization. The trace is ≤f(1/2−1/d). Upper-bound the numerator before conditioning using Q≥0. Lower-bound the denominator E₀[1_I(cᵀHc)²] by (1−B)2af. Their ratio cancels θ.

For Rᵢ=E[Dᵢ cᵢcᵢᵀ], shift invariance gives constant diagonal of sum zero. Testing against the unit normalization of Rᵢ by Cauchy and using the transferred second moment for this zero-diagonal symmetric test matrix gives ‖Rᵢ‖_F≤√(2asᵢ/α). Thus
```
|E DᵢDⱼ Zᵢⱼ²|=|tr(CᵀRᵢCRⱼ)|/p² ≤ q√(sᵢsⱼ),     q=a/(αp²).
```
Only coincident edges contribute to E X²D² by global row signs. Nonendpoint squares factor and mixed diagonal products involving a nonendpoint vanish. Using 2√(sᵢsⱼ)≤sᵢ+sⱼ, set L=Σᵢdᵢsᵢ≤s to obtain
```
E X²D² ≤ s+(w+q−1)L.
```

Only triangles survive in E X³D. For the diagonal term at i in such a triangle, integrating the other two rows gives the trace of three oriented C factors against Rᵢ divided by p. Two factors are bounded in operator norm by 1/√2, one in Frobenius norm by 1. The result in absolute value is ≤√(q sᵢ/2). The sum of square root edge products over triangles meeting i is at most dᵢ√(1−dᵢ)/√2, since by Cauchy the sum of eᵢⱼ eᵢₖ for unordered distinct neighbors is ≤dᵢ²/2 and the sum of eⱼₖ away from i is 1−dᵢ. As Σdᵢ²≤Σdᵢ=2, summing over i and six orders yields
```
4|E X³D| ≤ 24√(q/2) √(s−L).
```
In particular large L, which makes the earlier mixed term costly, reduces this term.

### Conclusion

Complete the square in √(s−L) against −6(w+q−1)(s−L) to obtain
```
E(X+D)⁴ ≤ A+6(w+q)s+K_D s²,
A=F+24²(q/2)/(24(w+q−1)).
```
The rational checks give K=16.5≥max(A,K_D), 4(K−A)(K−K_D)≥max(0,6(w+q)−2K)². Thus E Y⁴≤16.5(E Y²)², including W=0 as shown above. If E Y²=0 then Y=0. Otherwise normalize to Z=Y/√(E Y²), take j=√(2K/3), and use
```
−Z(Z−j)²(Z+2j) ≤ ((9+6√3)/4) j⁴ 1_{Z≤0}.
```
This follows by maximizing (1−t²)(2+t)² on [−1,1] with −Z=j(1+t). The left expectation is ≥3j²−K=K. Consequently Pr(Y≤0)≥9/(K(9+6√3))>.464/K>.02812.

## Reproduction

Run `python3 -B uniform.py` here with Python 3.10 or later. It uses only tilted.py, finalcheck.py and round.json. All numerical assertions use exact integers or rationals with an upper square root. Run `python3 -B small.py` for the small exhaustive checks. The search for interpolation nodes does not enter the verification.

## Optional extension past the mean

The conditioned variance is at least
```
V_low = 4p²Σ_{i<j} fᵢⱼ + .628·2aΣᵢ fᵢᵢ,
```
by the retained second moment, even for W=0. With σ²=E Y²>0 and 31E−S≤δ√V_low, the event Y/σ≤−δ suffices for passing the cap S. For Z=Y/σ and j>δ use the polynomial −(Z+δ)(Z−j)²(Z+2j−δ). Its cubic term vanishes and its positive lobe, where −Z=j+(j−δ)t with |t|≤1, is at most 4.849 j²(j−δ)² by the same maximization as above. Thus
```
Pr[energy≤S] ≥ (3j²−16.5−(1+j²)δ(2j−δ))/(4.849 j²(j−δ)²).
```
If V_low=0 the sufficient test requires the original mean cap. shifted.py checks that after subtracting the following inner costs and multiplying by .9927 the complete probability remains ≥1/40.

| Level | δ | j | Inner range cost allowed |
|---|---:|---:|---:|
| L4 | .022 | 3.36 | .000265 |
| L5 | .005 | 3.33 | .00234 |
| L5 | .010 | 3.34 | .00175 |
| L5 | .015 | 3.35 | .00115 |
| T | .024 | 3.37 | 0 |

For L4 use fᵢⱼ≤128² Eᵢ Eⱼ, including fᵢᵢ by orthogonal projection removing the diagonal. Thus √V_low≤80E and the extended cap condition gives E<28000000. The L4 secant at that energy gives <.000265 as in the previous range check. For L5 compute the cost using range.md. For T the deterministic payload bound still uses only the output cap.
