# Mixed moments from separate T1 marginals

The comparison here replaces the paired and isolated slot tests of mixed.md. It applies when all S1 rows 65 to 109 contain a complete active label. In fact the mixed part needs only two live T1 halves on the low side of each match, at block indices from 16 to 28. At each such block the other address is a T1 cell as well. By its own comparison it is either zero, or has a marginal full-digit test. No joint projection of the pair is needed. The point and other T1 rows may have arbitrary dependencies permitted by the original experiment.

Write X for the doubled low energy with the half-parity term removed, as in positive.md. Use the two carried coefficients −26.11 and 5.70 in C, with the actual doubled weights and cosines at phases 2π(z+1/2)/256. Each polynomial term retains the common raw L2 masks. At fixed earlier coins, the event estimates below use a reached event of mass p, removed exceptional prefixes and zero padding as in integration.md. In particular all average costs of conditional errors are weighted with the actual prefix masses.

## A Gaussian integral

Fix a low label a modulo 16 and signed integer labels k on the carried output. Put d equal to the sum of their squares after combining all labels at the same output index. In one block let x and y be the logical digit inputs at the two addresses. Put B equal to the composite of packing and the signed convolution transpose from the carried output to the mask variables, so z=By. Its 128 rows are the shift forms in the signed-mask comparison. Write H=BBᵀ. Packing has mutually orthogonal rows of squared lengths one and two, of total 224. Each column of the folded shift map for k has squared length d. Therefore tr(H)=224d.

Put θ=π/128. Let φ_v(x) be the raw mean over the single block's mask m of
~~~
 exp(2πi a·(m*P_pack x)/16) exp(i θ m·v).
~~~
Here * denotes the negacyclic convolution. Constants from the scalar phase have unit modulus. For an even fourth moment on the independent x grid a sufficient bound is
~~~
 E_x |φ_v(x)|⁴ ≤ R(a)
~~~
where R is the probability upper bound for P_packᵀ G(a)D=0 modulo 16, and D the sum of four independent signed masks. Indeed expansion and x orthogonality give the condition on the alternating sum of masks. Negating a mask preserves the distribution, and the v phases can be discarded in absolute value. This calculation holds pointwise in v. The four masks are indices of an expansion of a power.

For any ν>0 write P_z for the normal law with mean z and covariance νI. Every mask has exactly 31 nonzero signs, hence
~~~
 φ_z(x)=exp(31νθ²/2) E_{P_z} φ_V(x).
~~~
Let Q have mean equal to the independent-grid mean of z, with covariance ν(I+85H/(2ν)). When y is identically zero take H=0 in this smoothing comparison. Hölder at exponent four gives
~~~
 |φ_z(x)|² ≤ exp(31νθ²) (E_Q |φ_V(x)|⁴)^(1/2)
                (E_Q (dP_z/dQ)^(4/3))^(3/2).
~~~
Now apply Cauchy to the reached expectation. For the first factor use the one-half x comparison, with fourth moment R(a). For the second use the one-half y comparison. Both transfer through nonnegative integrands. The combined cost from the two marginal square roots is at most τ, including the first-pass comparison. The center of Q does not depend on the observed x or y. The resulting bound is valid even if both logical inputs are functions of the very same tape.

Diagonalize H, with eigenvalues h_i. Set α_i=85 h_i/ν and u_i=1+α_i/2. In these coordinates let z'_i be the deviations of z from the center of Q. Completing the square in the scalar Gaussian integral gives
~~~
 (E_Q (dP_z/dQ)^(4/3))^(3/2)
   = product_i [u_i⁴ / ((4u_i−1)/3)³]^(1/4)
       · exp(sum_i (z'_i)²/(ν(4u_i−1))).
~~~
The independent balanced digit minus its mean is a sum of independent fair signs with coefficients 1/2,1,2,4. Its moment generating function is bounded by exp((85/4)t²/2), by cosh t≤exp(t²/2). Thus the vector z' has its linear moment generating functions bounded by a centered normal with covariance (85/4)H. The same comparison holds for exp of a positive semidefinite quadratic, by writing it as an average of exponentials of linear functions against an independent standard normal. Apply this to twice the displayed exponent before taking the Cauchy square root. The resulting factor is at most
~~~
 product_i (1−α_i/(4u_i−1))^(−1/4).
~~~
Every denominator is positive. Combining the two products gives the fourth root of a product of
~~~
 F(t) = (1+t/2)⁴ / ((1+2t/3)² (1+t/3))
~~~
at t=α_i. The logarithm is increasing and concave. Its second derivative is −4/(2+t)²+8/(3+2t)²+1/(3+t)², whose numerator on the common positive denominator is −t(4t³+36t²+99t+84). Therefore
~~~
 E_reached |φ_z(x)|² ≤ τ sqrt(R(a)) exp(31νθ²) F(85·7d/(4ν))^32 .
~~~
For d=0 use the x comparison directly with factor one. In cert/smoothing.py shape takes the minimum for ν=100,200,…,2600. It uses π≤355/113 and exp(x)≤(1−x/2^48)^(−2^48), rounding upwards at each squaring. Use two blocks and Cauchy to bound the reached mean of the absolute product by the same expression. Other block factors have modulus at most one. For the mean over a selected event use this result divided by p. No Gaussian is used in the honest experiment.

## Fourth-moment counts

Let v be the minimum 2-adic order of the low label, n the number attaining it, and μ the binary order at one after division by 2^v. The same divisibility argument as in mixed.md implies the following. For v=0, D vanishes modulo four, and if n is odd it vanishes modulo eight and hence as integers. For v=1 and n odd it vanishes modulo four. For v=1 and n even D is even, and D/2 modulo two belongs to the binary code of order r=128−μ. When n=2 the possible orders r are 64 and orders at least 96. For r=64 the halves agree. At r≥96 the four quarters agree, by multiplying by (1+X)^96 modulo two. The order 64 fraction is at most 1/72 on the enlarged low Fourier sum, from the weight bound in mixed.md.

For a single low frequency of order four, the map preceding the packing transpose is a signed shift times four and an odd unit. The required condition modulo four after removing the factor four says that D vanishes modulo four on each singleton, and the two entries on each paired coordinate are both zero or both two modulo four.

The C++ program cert/return_counts.cpp counts these upper bounds by ordinary generating functions in four variables. A single-site polynomial A counts the 81 choices of four entries in {−1,0,1} with total zero modulo four, marking each nonzero by its own variable. Define B similarly for total two modulo four. For the integer test use A₀ with integer total zero. All legal supports have 31 positions and avoid coordinate 127, by the colex cutoff. Each mask has exactly 2^129 possibilities. Take the coefficient at (31,31,31,31), divided by 2^516, in each expression.

| Count | Expression |
| --- | --- |
| integer | A₀^127 |
| mod4 | A^127 |
| pair | A · (A²+B²)^63 |
| quartet | A³ · (A⁴+B⁴)^31 |
| packed | A^32 · (A²+B²)^48 |

For the last expression allow all 128 coordinates. The others use the forced absent coordinate and the repeated block that contains it. These are upper bounds obtained by forgetting the remaining colex restrictions. Each polynomial is symmetric under permutation of the four variables. The program accumulates masses at sorted powers and applies the transition from a representative of each orbit. Sorting the target gives the same transition on the orbit from every representative. All counters are integers, with overflow assertions and truncation when a power exceeds 31. The outputs are hexadecimal integers. cert/smoothing.py takes upper square roots.

For v=1 and n=4 an elementary tilted count suffices. At scalar weight z=45/100 for each occupied entry with its sign averaged, the one-coordinate masses from A and B are Z=1+3z²+z⁴/2 and Z−1. For a specified parity word of D/2 of weight j allow independent sites, dropping the cardinality constraints after weighting. Its probability is at most Z^127 ((Z−1)/Z)^j /(2^98 z^31)^4. Sum over code(128,r), and use the order fractions and worst-first filling in mixed.md. These are the only even n needed for the mixed powers through degree six.

## The remaining low frequencies

At a grid digit x put f(x)=x²−E_*(x² | x mod 4). Its four conditional means of x² are 24,21,20,21. The low scalar with parity removed is f(x)+2cos(πx/2). Use doubled weights t_i=2w_i and define
~~~
 L=sum_i t_i f(x_i),     A=sum_i 2t_i cos(π x_i/2),     X=L+A .
~~~
Write m_j and z_j for independent grid moments of L and X. The averaging operator on the independent grid that retains x_i mod 4 separately for all coordinates projects onto exactly the low frequency vectors with entries divisible by four. Denote the projected L moments by C_j, and the projected X moments by B_j. These are functions on all possible residue inputs. The actual low response need not be independent conditional on its residues. Evaluate those functions on the true response purely as a decomposition of its polynomial.

Let D=C₂−m₂, T=C₃−m₃. Expanding independent centered sums on each conditional grid gives
~~~
 C₁=0,    C₄=m₄+6m₂D+3D²+J₄,
 C₅=m₅+10m₃D+10m₂T+10DT+J₅ .
~~~
For J₄ and J₅ use the sum of t_i^j times the corresponding conditional scalar cumulant minus the unconditional scalar cumulant. These cumulants are g₄−3g₂² and g₅−10g₂g₃ in centered moments g. Their deterministic bounds in lowdiff take the largest scalar difference separately and sum the weights. Also
~~~
 D = sum_i t_i² (160 cos(πx_i/2)+40(−1)^x_i).
~~~
The coefficients follow from the four conditional variances 576,336,256,336 and unconditional 376.

Use norms on the joint event, side weights and raw masks, with zero padding. Write a=||A||₆, d₂≥||D||₃ and d₃≥||T||₂. Compute their ceilings with the ordinary low grid moment test of mixed.md using the three single-site functions 2cos(πx/2), g₂(x mod 4)−g₂ and g₃(x mod 4)−g₃. For D and T replace t_i² by 4t_i, and t_i³ by 16t_i respectively in those upper estimates. For second and fourth moments of independent centered sums only second and fourth moments enter with nonnegative weights. In the absolute Fourier comparison the enlarged site weights still bound every assignment before applying the order fractions. Thus this enlargement is valid. For D interpolate its second and fourth norm bounds using ||D||₃³≤||D||₂ ||D||₄². The parity part of D similarly has third norm at most 320 times the doubled half-parity fourth norm, writing its coefficient as 40 t_i².

Put b=E_* A². The third norm of A²−b is at most (a⁶+b³)^(1/3) since both terms are nonnegative. Expand B_j=sum_i binom(j,i) A^(j−i) C_i. For j=1,…,5 write
~~~
 B_j−z_j = α_j A + β_j D + W_j ,
 α=(1,0,3m₂,4m₃,5m₄),   β=(0,1,0,6m₂,10m₃).
~~~
The code lowdiff uses the preceding identities and the triangle inequality to bound ||W_j||_(6/j). It centers the A² terms by b before taking absolute values. For example the residual at j=4 is
~~~
 3D²+J₄+4AT+6m₂(A²−b)+6A²D+A⁴ + m₄+6m₂b−z₄ .
~~~
Every product uses Hölder with degrees assigned as 1 for A, 2 for D and 3 for T. The remaining powers need at most six in total.

## Summing with the actual carried factors

To compare a term X^j C^s with z_j C^s, where j,s≥1 and j+s≤6, first separate X^j−B_j. It has exactly the v=0,1 frequency strata. For each signed carried frequency assignment its error bound is small0 times shape(d) divided by p. The small0 factor sums the enlarged low Fourier masses times the square roots of the counts above and τ. Also use the elementary cap by ||X^j−B_j||₁, bounded via the pure grid moments and the preceding residual bounds. For j=1 and 2 use the second moment of X here. For the linear A and cosine component of D use the packed count with the full Fourier masses 896 and 160(32·4+96·16) respectively. The C factor of any one frequency is bounded by one before its scalar coefficient is included.

Use the partition enumeration of distinct sites for C^s. The scalar coefficients at a site of multiplicity l are obtained by exact convolution of the two cosines to power l. For labels of magnitude less than K, use classify with the sum d of squared resulting frequencies and the enlarged site weight sums. If a site's label has magnitude at least K, for K=5,6,7 or 12, its multiplicity l is at least three. There is at most one such site, since s≤5. Extract it, paying the sum of its absolute coefficients and weights, and leave the other positions as the power (C−C_i)^(s−l). This is an exact decomposition by the multiplicity of the distinguished site, with coefficient binom(s,l). The sixth norm of C−C_i is at most y+4 sum |a_i|, using the sixth norm ceiling y on the original C and the two amplitudes a_i. For X^j−B_j now pay its norm of order 6/j, bounded by mixed_cap. For one linear low character pay one before its amplitude. This handles the terms large in the code. K=12 extracts nothing.

For W_j use its norm times y^s. For A and D one may also use their norm bounds times y^s instead of the character comparison. The parity part of D uses this latter bound in the split comparison. The total mixed error uses the best K and the binomial factors as in charged. Pure X powers retain the original one-block estimates. This supplies the e_j of positive.md without requiring any matched or isolated earlier-mask slots.
