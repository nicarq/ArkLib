# Two real products suffice for a first-plane tail

Use the reached, unmodified stock law of Challenge.lean at a fixed input and ordinary query. A cohort of mask.md consists of the 128 physical columns starting at 448+128a modulo 1024 for a=0,…,7. Split the wrapping cohort a=4 into its two halves. Take any predetermined n=8,16,32,64,128 columns of a single part. Use two T₁ products with indices congruent to a modulo eight, jointly uniform on a good submeasure, with **no retention requirement at all** on other variables. Equivalently it suffices to dominate the marginal of the two groups of n packed cells by 1.001 times the independent raw radix-16 digit grids. Conditions entirely on the input for this are given below, including dense rank one and arbitrary rank.

For each column write D for the actual weighted first digit energy of the selected L2 response, with wᵢ=1 for 4|i and 2 otherwise. For k=1,2,4 and the entry u below the probability on this submeasure of

    average over the n columns of (D−4928)₊^k > u^k

is at most 1.01·2^−151 including the L2 selection price. For k=1 the proof uses the **signed mean**, giving average D≤4928+u instead of this positive-part claim. For k=2,4 the positive-part statement holds as written. For example at n=128 the mean is at most 7970. Use a union bound to request simultaneous tests.

    n       k=1     k=2     k=4
    128     3042    3997    6078
     64     3633    4358    6614
     32     4347    4913    7198
     16     5213    5682    7835
      8     6271    6655    8528

Run geom.py and rootatom.py with Python 3, assertions enabled. These check the numerical parts. The proof of the comparison follows.

## Translations chosen using the entire grid

First use a single fresh L2 proposal. A selected passing path can be bounded this way with factor 1.01 by carry/argument.md. Apply that domination before dropping the passing indicator, using the integer digit formula on every proposal. On one part the two specified products use two different mask rows, each fixed throughout the part. Fix the earlier history and all other mask rows. Write X for the two packed grids, M for the two fresh masks and Y=M X+D′ for the response modulo 16. The same notation covers any translations D′ determined by the earlier data and other masks, including the grids themselves. No other mask row enters M X. The actual propagation through the chosen products is exactly negacyclic multiplication by M in the two packed rows.

On ℤ/16 define g(x)=(x−8)²−43/2−(−1)^x/2 on representatives 0,…,15. Its normalized Fourier coefficients are nonnegative. The centered square has nonnegative nonconstant coefficients by the cyclic second difference, as in mask.md. Its coefficient at 8 equals 1/2 by averaging even and odd positions. Thus g removes just this coefficient and the constant. Put

    Z(y)=Σᵢ wᵢ g(yᵢ),
    F(y)=n⁻¹ Σ_cells (Z(cell)/9408)^k.

Then |F|≤1 and F(0)=1 since g(0)=42. The Fourier coefficients of F are nonnegative, for every k here. Also D−4928≤Z(Y+8) on each cell. For k=2,4 its positive part is at most |Z|, whereas for k=1 use the signed inequality. Consequently the indicated bad event requires F(M X+D′+8) > a where a=(u/9408)^k.

For the given history and translations let B consist of the M satisfying this strict inequality, and q_B be its fresh probability. With M′ an independent copy, the nonnegative Fourier coefficients summing to one give by Cauchy

    q_B² a² ≤ E[1_B(M)1_B(M′) F((M−M′) X)].

Indeed the left is bounded by the modulus squared of the average of 1_B F, and squaring each Fourier coefficient's inner average separately removes the translation. At fixed M the conditional probability that **both** supports of M′ match those of M is κ=2^−196, by StockSampler.laterMask and colex injectivity. This part costs at most κ q_B. Applying Hölder with an even i≥2 to the rest gives

    q_B² a² ≤ κ q_B + q_B^(2−2/i) H(X)^(1/i)
    H(X)=E[1{some support differs} F((M−M′)X)^i].

In particular, whenever q_B>2^−152 one has κ/q_B<2^−44. The checker verifies 1/a²<2^32. Therefore

    q_B ≤ 2^−152 + H(X)^(1/2) a^(−i) (1−2^−12)^(−i/2).

This applies at every translation separately. It is important to remove matching supports at cost proportional to q_B before taking the i-th moment.

## The output subgroup and its moments

Let R=(ℤ/16)[X]/(X¹²⁸+1), α=1+X. By valuation.md the packed grid image contains α⁹⁶R and α¹²⁸ is twice a unit. For a support difference the mask difference is nonzero modulo two, hence αʳ times a unit for r<128. At each cell the independent grid law therefore makes the difference output uniform on a subgroup containing α²²⁴R. The outputs of distinct cells are independent at fixed masks under this grid. For the nonnegative spectrum F^i, replacing the subgroup by this smaller product subgroup only increases the average, by inclusion of the annihilators.

The subgroup α²²⁴R equals 2α⁹⁶R. It contains 4R, and its elements modulo 4 are twice arbitrary period-32 binary vectors, since α⁹⁶=(1+X³²)(1+X⁶⁴) modulo two. Thus for each of 32 independent residues modulo 32 choose p=0 or 2 uniformly, then each of four entries independently uniform in p+4ℤ/16. On this subgroup g(x)=(x−8)²−22. In geom.py, digits computes the moments of this variable through 192, and mul convolves moments of independent sums by the binomial formula. Four entries sharing p have the same weight, giving eight unit-weight classes and 24 double-weight classes. This proves that law(n,k)[i] equals the moment of (Σ_cells Z^k)^i there. For each displayed u the checker finds an even i with ki≤192 and

    E_grid H(X) ≤ law(n,k)[i] / (n·9408^k)^i ≤ 2^−310 a^(2i).

Averaging the pointwise bound on q_B and using Cauchy with grid density 1.001 gives total ≤2^−152+√1.001·2^−155(1−2^−12)^−96 < 2^−151, before selection. This uses the marginal before imposing any other passage or later test.

## Input-only conditions, any native rank

At a fixed returned root mask take a nonzero row t<65 of X₁ with t≡a modulo eight. It is fixed before setup. Take t′∈[65,109) of the same residue containing all eleven big digit slots of some active T₀ product, in the layout starting at 16768. Then T₁[t],T₁[t′] have the required joint comparison. Indeed the earlier row product is uniform by its nonzero short multiplier. For the other row, observe all touching native products and this first product. On these affine leaves loss of rank on a big sign puts the second row in the span of the observed rows on that sign. With r≥1 the sign rank of the wholly contained native products, this span has dimension at most r+3 including the two partial products and the first product. Its rows are fixed independently of the setup. At most 8^(2048(r+3)) short rows are in that span by pivoting and short sign injectivity. Their digits determine all wholly contained native readings, of joint scalar rank at least 1024(r+1). The union over both signs costs <2^−40958 on the earlier native marginal by geom.py. Integrate the second product on successful leaves and drop this rank indicator to integrate the first product, then use density (2³²/(2³²−99))^4096. This requires no lifting or exterior test. Alternatively use two earlier nonzero rows whose multipliers are linearly independent on both signs, for instance with incomparable supports.

For a sufficient condition on the returned-root requirement choose a native position p whose six response positions 6p,…,6p+5 all lie in the desired earlier row t<60. One nonzero native multiplier there forces a nonzero response, since the multiplier is a unit and the expanded mask is nonzero. Three nonzero multipliers give failure <2^−143 and four or more give <2^−158 for one prospective root attempt by the count below. Use the first-passing factor below 1.01, independently of the setup. This is valid even when the multipliers are all proportional. When exactly two contribute one only gets ≤2^−128 from a single choice of p. Other earlier rows can be used if present. In particular if every native entry is nonzero then every cohort has an eligible t and t′ irrespective of the query or the rank of the native rows.

## Exact root mask count

The rootMask law on length 64 has 31 entries ±1 and ten entries ±2. Its 128-bit input is injective by the two colex rankings, the complementary ordering and the signs, using 2^87≤binom(64,31)binom(33,10). Multiplication of an expanded mask by any active native slot is injective on the additive ambient space, since that slot is a unit. Normalized averaging over additive characters of the degree-2048 ring gives second moment 2^−128 for the modulus of the characteristic. The fourth moment counts equality of two sums of two independent masks divided by 2^512. Expansion is additive and injective and sums here cannot wrap modulo q. Enlarge the count to all signed supports while retaining denominator 2^512. By Hölder, four active multipliers give a bound equal to this fourth moment for any target atom of the sum; other factors have modulus at most one. With three use the geometric mean of fourth and second moments by exponents 4,4,2.

For the enlarged law count ordered pairs by the five numbers v of sites of each absolute sum 0 through 4. All multinom(v)·2^(64−v₀) signed outputs of this type are equally frequent by symmetry. For a fixed first mask let (a,b,e),(c,d,g),(f,h,r) be the overlap counts of magnitudes 2,1,0 of the second on the sites of magnitudes 2,1,0 respectively of the first. The row and column totals are 10,31,23. Pick the second magnitudes by three multinomials, and its signs on the zero sites in 2^(f+h) ways. If signs agree on k of the a double-double sites, j of the b+c mixed sites and i of the d single-single sites, then

    v=(r+a−k+d−i, g+h+b+c−j, e+f+i, j, k).

The three binomial factors give the remaining signs. Multiply by the number of first masks. After collecting total counts Tᵥ for each v, the numerator is Σᵥ Tᵥ²/(multinom(v)·2^(64−v₀)). This gives <2^−158.5 after normalization, with the 158-bit threshold checked by the integer test.

These are realized low-plane estimates. They do not assume independence with the middle or high response, the T₂ digits, the actual opening, or the suffix. Those quantities still need accounting in an L3 score.
