# The contribution of a dense E1 cell

The additional factor used in phases.md is uniform in the data before the E1 point, on the augmented single-label test of activation.md. In particular it does not depend on the earlier T1 observations. Let k_i be m nonzero labels of magnitudes one or two at distinct sites. Keep the first 121 shifts of the absolute sign estimate. At an integer power s it is enough to upper-bound
```
 exp(−λ S),   λ=.245 s/4,
 S=sum_{a=0}^{120} (1−cos(π v_a/64)).
```
Here v_a is the signed integer linear form in the packed digits at shift a. Use the polynomial
```
 P=sum_a A v_a² − B v_a⁴,    A=1204/10^6,    B=242/10^9.
```
Since 333/106 < π < 355/113 and 1−cos x ≥ x²/2−x⁴/24, one has S≥max(P,0). The cosine inequality follows by integrating cos x≥1−x²/2 twice.

For c>0 put b=exp(−λc), d=(1−(1+λc)b)/c². Then
```
 exp(−λ max(P,0)) ≤ Q(P)= b−λ b(P−c)+d(P−c)² .
```
For P≥0 this is Hermite interpolation at zero and c, with c repeated. The remainder has the sign of the third derivative times P(P−c)² by Rolle's theorem, hence is nonpositive. For P<0 the right-hand side is at least Q(0)=1 since Q is decreasing to the left of c. In particular Q is a nonnegative test of the digits.

The Fourier mass of any one balanced digit as a function of one field word is at most 500, by earlierenergy/dense_e1.py and its comparison in earlierenergy/earlier.md. Put
```
 L=1000 sum_i |k_i|,    R=121(A L²+B L⁴).
```
Each packed coefficient reads at most two digits. Submultiplicativity of normalized Fourier mass bounds the nonconstant mass of Q(P) by (λb+2dc)R + dR². The conditional character estimate costs at most 11/q^4 times that bound. On the independent uniform field comparison enlarge the 128 relevant words to full digit grids at density (2^32/q)^128. This is legitimate for Q(P) by nonnegativity.

## Grid moments

For a given shift form v=Σ α_j D_j on independent uniform balanced digits. For each label of magnitude k it may read one input with coefficient magnitude k or two with magnitude k. Two labels of magnitudes k and l hitting the same physical sum/difference pair contribute coefficients of magnitudes k+l, |k−l|. Zero coefficients may be discarded. Enumerate all these possibilities by progressively selecting the first remaining label as a singleton, an unmatched member of a pair, or a pair with one remaining label. Each D_j+1/2 is symmetric, with absolute centered moments given by the finite alphabet. Thus even moments of v through eight follow by convolution and translation, trying every half-integer mean from −sum |α_j|/2 to its opposite in unit steps. The absolute value of the mean suffices.

Set l=sum α_j² and t=sum k_i². Over all 128 shifts the sum of l is 224t by orthogonality of the packing rows and the counts 32 singletons, 96 paired. At one shift t≤l≤2t. Consequently the retained sum is between 210t and 217t. For each possible l record the lower and upper means of A v²−B v⁴ and its upper variance. Optimize their sums over 121 shifts subject to that one interval. After allowing nonnegative real multiplicities, an extremum can use one l or two with the interval constraint tight. This gives the two mean endpoints and an upper sum of single-shift variances in curvature.py.

Each independent input digit occurs in at most 2m shifts. Therefore the variance of P is at most 2m times the sum of the individual variances. To see this, take an orthonormal basis on each digit containing the constant and expand the centered functions in the resulting product basis. A nonconstant basis element can have a nonzero coefficient only from functions containing its whole support. Fixing one index of that support leaves at most 2m functions. Cauchy on their coefficients and Parseval give the claim.

Write V for this variance ceiling and u,v for the endpoints of the mean interval. The resulting conditional upper bound is
```
 min(1,(2^32/q)^128 · (max(Q(u),Q(v))+d V)
             + 11/q^4 · [(λb+2dc)R+dR²]).
```
Use the smallest such ceiling over integer c from 1 through 99. The two initial intervals 1−x/2^28 and 1/(1+x/2^28), squared 28 times with outward rounding, enclose exp(−x) at every x used.

For a group retaining e=1 or e=2 E1 cells, take exponent es in this calculation. The product of their s-th powers is bounded in expectation by the geometric mean of their es-th moment bounds, without any independence. The result enters the event bound with a 1/s power. For a position interval the available dense rows are determined by activation.md. Count a block only if the corresponding row is retained at every address in that interval. A 64-position interval may touch two adjacent rows within a block. The shift in E1 row index between block 14 and block 15 is 32. The code bounded in cert/measure.py implements the test. For the coarse decomposition take the worst bound among the magnitude-one and magnitude-two labels and improve it on the subset with only ones. In the refined comparison keep the count of each label. These are estimates of a raw point. The prover performs no new test.
