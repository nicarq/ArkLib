# L4 source energy with every prospective L3 mask priced

Use the original ideal coefficient experiment, the affine exposure order, 12×512 source layout, 40-fold first-passing comparison and notation of e4.md. This result replaces **all** selected support and selected Gram tests there by four earlier-source averages. It retains the other tests of version B. There is no assumption of fresh masks after selection.

## Statement

On the original event that L4 is reached, require the following.

1. The T₂ and four reduced outer/opening outputs B₂,D₂ and two first compression reductions have successive conditional ranks 38400,512,256, in the common setup tree. The corresponding two suffix ranks after T₃ are 512,256. Require C₃≤0, automatic under full conditional T₃ rank.
2. The actual single-attempt L3 admission probability is ≥1/40. Require U₃≤800000 and the L3 affine span test of [bias.md](bias.md). Its endpoint bound is used as a separate premise.
3. Keep the actual Z₂, O₂ and binary suffix of X₃ and replace all logical T₂ digits by their grid means −1/2. Let A be the square-root-weighted response matrix on this vector as in e4.md, now using **all** 1536 shifts (12 rows times 128). For S comprising independent colex-prefix 31-subsets from each row, and ε comprising 372 independent fair signs, define a deterministic function of the frozen input
       Z_h(T) = ( E_S (E_ε exp(T (‖A_S ε‖²−603000000)))^h )^(1/h).
   Require log Z_h(T) bounded by the last column in this table.

       K     T·10⁹     h       log bound
       0       97      1          8.80
       1       94      1.40       7.75
       2       90      1.65       5.90
       3       84      1.85       4.00

Then the joint probability of reaching L4 satisfying these tests with E₄≥25,033,103 is ≤ exp(−96.33)+2⁻¹⁶². No price is claimed here for the complements of 1–3. In particular the Z tests are earlier-source moments, not an assertion of uniformity over prior sources. They involve no actual T₂ digits, opening point or selected L3 mask. A separate finite sufficient calculation for them is in ambient4.md. Run python3 -B all4.py alongside e4.py, terminal.py, classes4.py, spectrum.py, rare4.py for the rational implication. All rates below are natural logarithms.

## The common allocation

The Hölder split in e4.md is made after fixing one prospective mask. The sole remaining sign-dependent factor there, after the three powers, is exp(t‖A_S ε‖²). Let a class of supports have probability ≤exp(−r) in the **prospective** law. With t≤T in one table row and bound M in that row, Hölder on supports and interpolation between 0 and T give
    E_{S,ε} 1_class exp(t‖A_S ε‖²)
       ≤ exp(603000000 t −r(1−1/h) + (t/T) M).
Indeed for fixed S use Jensen on the concave power t/T, then apply the same inequality on S after raising to h. The probability of the class need never be estimated conditionally on a successful response. Retain every later event until the relevant bound has been made. Use the original comparison densities for T₂, its binary suffix, T₃ and its suffix only once, as in e4.md. The good opening endpoint is imposed before charging selections. The same excluded set of probability ≤2⁻¹⁶² is used throughout.

## Low digits and rounding

Only the four complete T₂ donor rows 7,8,9,10 enter the spread classification. Write (dₙ,dₚ) for the binary distance tests of aggregate.md on aperiodic and periodic input, respectively. Here periodic means invariant under shift by 64. A row is strong if it meets (14,8), medium if it meets (10,4). Every row meets (4,4). The spectrum count of aggregate.md uses the exact count upper bound on supports in the full 128-site shell with an unfavorable binary test, divided here by the prefix size 2⁹⁸. There is no filter or other density adjustment. The resulting negative log lower bounds for one row failing strong or medium are 25.8927 and 35.3732. Four rows are independent. Discard fewer than two medium rows by a union over four triples, paying <exp(−101) **including** the first-passing price 40. The other alternatives are as follows.

    c    condition                                 r≥     u·10⁶     K_J
    0    all four strong                             0      200      600
    1    two or three strong                        24      200     1100
    2    at most one strong, at least two medium    74      160     2500

For the opening comparison of [three.md](three.md), permute rows 7–10 between the two triples as a function of the prospective supports only. Place one strong row in each pair for classes 0,1, or one medium in each for class 2. These four rows have identical full T₂ layouts. The point scores depend on the same two sets of face positions; permuting these rows changes no point exclusion or lane count. Thus at every one of at most 64 protected columns use the other pair for low digits. At all unprotected columns use all four. The extra opening charges at u are respectively 2.84 and 7.89 from open-law/{three,bias}.md, using the latter at the smaller cutoff U₃≤800000. Keep the whole low factor in both opening branches.

classes4.py applies the restricted Fourier sums of aggregate.md at modulus 32 and the 16-value donor law as in e4.md. The even price uses 1/3000. Use pairs of profiles (strong,strong), (strong,(4,4)), (medium,(4,4)) respectively, doubled for four donors. These lower profiles are valid whenever the actual row meets them. The routine fee only uses these profiles and the universal low projection, with no appeal to a bound from a filter. The product is at most fee(pair)^64 fee(four)^448 by the comparison checked in low.

For the signed rounding J of e4.md, the single-coordinate estimate is unchanged. We detail the replacement second-moment bound. For one column let Vᵢ=E zᵢ² under the full T₂ grid at fixed signs. For i≠k, weight a character by zᵢzₖ. The L² norm of this multiplier is at most √(3VᵢVₖ) by Cauchy and the fourth moment bound for a constant plus a sum of independent scaled signs, since each digit has such a representation. Only constant, one-variable and two-variable terms occur in the multiplier. Project the character onto those orthogonal subspaces of the product law, expanding each single-digit factor into its mean and a centered part. The squared projected norm equals the probability of at most two inclusions among independent events with probabilities one minus the squared character means.

Two nonzero even frequencies still require both frequencies 16: otherwise every donor has at least one forced inclusion, by the Smith factors and odd-weight convolution. For the 16,16 term use Cauchy directly, contributing 1/4 in units of √(VᵢVₖ). With at least one odd frequency count the odd sites before Pᵀ among the four complete donors. A singleton or mixed pair yields at least one odd output per odd site. Two odds together force at least one nonzero even output, since otherwise the two input indices vanish modulo 16. If there are at least n odd sites, the L² comparison factor including √3 is bounded by
    P(n) = √(3 max_{e=0,1,2} Pr[Bin(n−2e,1−.638²)≤2−e]).
Here e counts the odd-odd pairs that force inclusions; three or more kill the projection. A single odd input frequency gives 31 odd sites per donor. Two odd inputs separated by a lag other than 64 give at least 12, 8 or 2 sites per strong, medium or arbitrary donor respectively. Thus n=48,28,20 works in the three classes. For lag 64 in class 0 use n=24 by the periodic distance 8. There is only one such neighbor for any i. In classes 1,2 use the deterministic bound (31/2)² there. With the sawtooth Fourier sum ≤37 as in e4.md, define L*=1/4+37²P(24) in class 0 and (31/2)² otherwise. The resulting bound on E J_column² divided by Σ wᵢ Vᵢ is
    2(31/2)² + 2L* + 224(1/4+37²P(n)) ≤ K_J.
This uses w≤2 for the diagonal and the permutation of lag 64. Use this K_J in the quadratic Taylor charge in e4.md. No reserved digit needs to be fixed in this Hölder factor.

## Operator and trace prices

Use the sign-independent D and Dₜ inequalities defined in e4.md. A support belongs to a band when it first satisfies both displayed limits.

    band i      D       Dₜ     lower rate for failing this or an earlier band
      0       12000     7200              7.1
      1       12500     7850             13.0
      2       13000     8850             20.8
      3       13800    10500             33.9
      4       15000    12500             48.1
      5       19220    19220              —

At the last band use directly ‖M₀‖²≤4·5·31², and tr((M₀M₀ᵀ)²)≤‖M₀‖² tr(M₀M₀ᵀ). This suffices whether or not an autocorrelation test holds. The preceding rates follow from the two independent calculations below and a union bound. The underlying events may be dependent.

### Maximum over signs

At one fixed odd f write Y=max over all mask signs of the modulus of the Fourier sum. For any angle θ put A(θ)=Σ_{j∈S}|cos(πfj/128−θ)|. At a direction θ₀ realizing the maximizing vector, A(θ)≥Y |cos(θ−θ₀)|. Use 128 equally spaced directions modulo π starting at π/256. The two directions in either sense, indexed by k=1,…,64, have angular distances at most kπ/128 from θ₀. Therefore at v>0
    exp(vY²) ≤ mean_θ exp(vA(θ)²) / mean_{k=1..64} exp(−v·961 sin²(kπ/128)).
For the numerator introduce a real standard Gaussian G. The negative half of E exp(√(2v)GA) under the prospective prefix costs at most 1/2. For G≥0 enlarge the sum to all 31-subsets while retaining the denominator 2⁹⁸. Each angle gives the same multiset of absolute cosines because f is odd. At a fixed G the sum over subsets is the degree-31 coefficient of
    ∏_{j=0}^{127}(1+z exp(√(2v)G |cos((2j+1)π/256)|)).
The routine angular bounds the Gaussian integral on [0,22] by step 1/2. For fixed A the log of the integrand is a quadratic with second derivative −1, at most step²/8 above its chord. Thus the trapezoidal sum inflated by exp(step²/8) suffices. Both endpoints get full weight. For G>22 the logarithmic derivative is below −8 since 31√(2v)<14, so another copy of the last ordinate times step covers the tail. The bound 1/√(2π)<.399 suffices. Angles use integer half-angle enclosures. ef uses 16th roots of exponentials via the Taylor upper series and four squarings, rounding up at each operation.

For any donor row set of five, use independence and Markov on ΣY²>D/4. There are two sets of five, and the four-row set is contained in both. Union over 64 conjugate frequency pairs. Thus with a the computed one-row exponential moment the price is 128 a⁵ exp(−vD/4). Use v=.05,.06,.06,.08,.08 in order.

### Autocorrelation test

For one of the three donor sets of size n=4,5,5 write
    Bₖ=Σ_r |Σ_{j∈Sᵣ} exp(2πikj/128)|².
By Parseval the sum of squared summed overlaps is Σ Bₖ²/128, B₀=961n and Σ_{k≠0} Bₖ=H=128·31n−961n.

We first show a full uniform 31-subset has real subgaussian parameter 24 for k=64 and parameter 12 in every real unit direction at the other k≠0. Pair the sites into 64 antipodal pairs. For a direction with projection x on one site, the generating polynomial for that pair is 1+2z cosh(tx)+z². At k=64 use |x|=1. Otherwise mean x² across the 64 pairs is 1/2 by summing characters. The mean of cosh(tx) is at most (1+cosh t)/2 by the power series. For any prescribed numbers of singletons and doubletons, the average product of the singleton cosh factors is bounded by this mean raised to the singleton count, by elementary symmetric mean monotonicity. Thus conditional on s singletons we can bound the MGF by that of k′·s fair signs scaled by 1/k′, where k′=1 or 2 respectively. There are binom(64,i) binom(64−i,31−2i) 2^(31−2i) subsets with i doubletons. The routine moment_proof sums these two mixtures and compares all even moments through degree 84 with a Gaussian of variance 24/k′. Higher even moments follow inductively by the maximum magnitude 31 and (2·42+1)·12>31². The mixtures are symmetric, proving the stated positive-series comparison.

Consequently the prospective MGF at t>0 with 48t<k′ satisfies by real or two-dimensional Gaussian linearization
    E exp(t Bₖ) ≤ (binom(128,31)/2⁹⁸)^n (1−48t/k′)^(−nk′/2).
For k=64 pay B₆₄>b by this bound with t=i/1000. Otherwise discard at most b² in Σ Bₖ². For each other nonzero k use
    Bₖ² ≤ L Bₖ + exp(tBₖ) max_{y≥L} y(y−L) exp(−ty).
Here t=j/1000, and the maximum occurs at y=(tL+2+√((tL)²+4))/(2t). With R=128·12152nDₜ/1664−(961n)²−b²−LH>0, sum the 126 exponential expectations with the displayed multiplier, divide by R, then add the real exceptional term. This is trace in all4.py. The rational upper endpoint for y exceeds the true value by ≤1/(tP), P=10¹², so the exponent is rounded up by 1/P. SCHEDULE contains the exact (L,i,j,b) choices. Combine prices for the three donor sets with those of D. No independence of the different frequencies is used.

## Final table

The first index c denotes the spread class. Use the first eligible band i from the displayed rows for that class. The rate r is the larger of the lower rate for the class and the rate for failing the preceding operator band i−1 if that earlier failure is required. In particular the first row of class 1 includes all bands through 3 and uses only the rate 24. The final class uses only rate 74. Use g as the rounding weight in e4.md, and the last column to select the full-source moment test.

    c   i   s·10⁷   100g   K
    0   0     890     9    0
    0   1     864     9    1
    0   2     861     9    1
    0   3     827     8    2
    0   4     821     8    2
    0   5     757     8    3
    1   3     824    10    2
    1   4     818    10    2
    1   5     755     9    3
    2   5     735    10    3

Apply the three powers of e4.md with these constants. In particular the coefficient on ‖A_S ε‖² is t=p/(1−2vD)+j and that on G is p(1+v Dₜ/(1−2vD))+j. The moment bound above replaces the entire conditional sign calculation from e4.md. The code verifies t≤T in each row. It includes the 40-fold price in each integral and adds exp(−101) for the discarded medium test, already including selection. The finite calculation bounds the sum by exp(−96.33). Add the single endpoint exception separately.
