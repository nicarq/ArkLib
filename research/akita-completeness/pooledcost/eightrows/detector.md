# Low digits on a qualifying interval

Use [the row geometry](geometry.md), a fixed tested character and an interval of L low positions meeting its exposure conditions. Work before conditioning on any acceptance event. Keep recomposition on all complete positions, including those outside the interval. Low digits on this interval are a separate linear projection of W.

The [parameters](rowlimits.py) for each length give a cap on the residual r, the moment parameter j and a squared norm cutoff T. The [checker](rowbounds.py) verifies the bounds at these parameters. Let N = 2048L. Freeze the tape and the other masks. At k=1 vary twelve whole masks. At k=2 fix the supports on eight masks and vary their signs. Responses before digit decomposition are integral linear in these variables, with no field wrap.

## Two reductions of a minor

Put m=1537 and 249 respectively. For a low digit l let X equal l when T=0, and otherwise

    2l+1                      for k=1,
    l+1−parity(l)             for k=2.

For k=2 parity takes values in {0,1} and is fixed by the supports. At T>0 the independent reference alphabet is centered with second moment b=85 for k=1 and b=21 for k=2. Apply the detector to hits with Σ X² ≤ T N, for N=2048L. Handle all other outcomes separately. When T=0 use every hit.

Over the field the span of the projected X columns at these hits has dimension ≤ floor(r/k)+m. Indeed subtracting the response of one reference hit leaves recompositions in a linear space of dimension ≤ m−1. Use [WidthRank.residual](../pool/modules/WidthRank.lean) on those differences, then restore one constant column. This also accounts for the deterministic translations in X. Modulo 16 the columns factor through m because each low digit equals the corresponding linear response modulo 16. For T>0 and k=1 use modulus 32 instead since each low digit has been doubled and a constant added. Call this modulus d. For k=2 combine each pair as a Gaussian integer x + i x′, reducing modulo the prime above q with i mapping to σ. This prime has norm q. Its generator has magnitude √q. At k=1 reduce the integer entries modulo q. Consider the matrix of these columns, one per hit. At a nonzero minor of order s > m+floor(r/k) the required determinant inequality would be

    q^(2(s−m−floor(r/k))) d^(2k(s−m)) ≤ H^(ks),

with H=TN at T>0 and H=64ks otherwise. The first H bounds the squared norm of any restricted column, including a paired one. The left side is a lower bound for the 2k-th power of the absolute determinant. Lift each rank factorization to the integer or Gaussian ring. In the determinant expansion each nonzero term uses at least s minus the factorization width many error columns, each divisible by the corresponding modulus. The two divisors are coprime. The right side follows by Hadamard. For each case the script supplies s and checks the strict reverse. The real rank of the original columns is at most k(s−1), since a complex span of dimension s−1 has real dimension 2(s−1).

For k=1 use the centered, variance-one normalization of the uniform grid −8,…,7. For k=2 the parity at each site is fixed by the supports at this tape. Subtract that parity in {0,1}, divide by two, and use the centered variance-one normalization on −4,…,3. In either case call the normalized vector x. Subtracting the fixed vector can increase the span by at most one dimension. There is a real orthogonal projection P of rank c=N−1−k(s−1) killing every normalized hit vector. It may depend on the tape, the masks frozen above, and the supports when k=2.

## An even moment on the independent grid

Use the nonnegative test

    F(x) = (xᵀ P x/c − 1)^(2j)

with the listed j for k=1 and j=2 for k=2. At hits it equals one. On the independent reference grid write x=Rε using independent uniform signs for the four or three binary digits of each symbol. The rows of R have disjoint supports and norm one, with coefficients proportional to the corresponding binary weights. Thus B=Rᵀ P R is a projection of rank c. Write A=B−diag B. Then xᵀPx−c = εᵀ A ε. The symmetric matrix A has zero trace and operator norm at most one by −I ≤ A ≤ I. Moreover

    tr A² = c−Σ Bᵢᵢ² ≤ c − (3/5)Σ Pᵢᵢ² ≤ c − (3/5)c²/N ≤ d

where d is the ceiling of the penultimate expression. The 3/5 uses the sum of fourth powers of either normalized bit vector.

In each even moment replace signs successively by standard independent Gaussians. Each replacement only increases the expectation, by expanding the even power of a scalar linear function plus constant with the other variables fixed. Diagonalize the resulting Gaussian quadratic form. The logarithm of its moment generating series has zero constant and linear terms and coefficient 2^(t−1) tr(A^t)/t at t≥2. In absolute value this is at most 2^(t−1)d/t. Exponentiating preserves coefficientwise domination by the positive series for a centered chi-square of d degrees of freedom. Its moments obey

    H₀=1, H₁=0, Hₜ=2(t−1)(d Hₜ₋₂ + Hₜ₋₁),

by differentiating the series. Hence the grid means of F and F² are at most μ=H₂ⱼ/c^(2j) and v=H₄ⱼ/c^(4j).

The Fourier transform on the independent grid is on (ℤ/16)^N or (ℤ/8)^N with uniform normalization. Every monomial in F depends on ≤4j sites. Thus by Parseval and Cauchy the mask mean of F at fixed conditioning data is bounded by

    μ + √v · (Σ |ψ(λ)|²)^(1/2) ,

where ψ is the conditional mask characteristic function and λ ranges over nonzero labels supported on ≤4j sites. This bound is uniform over P and remains valid for an empty hit set.

## Averaging conditional squared biases

For k=1 expand the square using independent copies of the twelve whole masks, taking their difference δ row by row. At k=2 take copies of the eight sign masks at the same supports and put δ=(m₁−m₂)/2 on each row. In either case all fixed offsets cancel, including the fixed parity correction at k=2. The nonnegative sum of squared biases depends only on the selected native words and on the fixed supports when k=2. The unknown projection P has disappeared. By Jensen and grid enlargement on the selected words, a bound S on the reference average of this sum gives hit probability at most

    μ + √(2vS).                                               (1)

This uses the joint uniformity in the [interval argument](geometry.md#qualifying-intervals) only for those words. Masks and supports have their original distributions. The reference enlargement costs less than two over all selected words together.

The sites in the interval are in C=16L lanes of length 128 by stride 16. For a single row the square expansion produces labels from negacyclic multiplication of λ in each lane by δ or its reflection. Reflection and negacyclic signs preserve all the multiplicity and divisibility estimates below. Use modulus 16 at k=1. At k=2 use modulus 8, or multiply each label by two when evaluating a modulus-16 weight. In a lane at most sixteen digits are top layers, since the slot uses eight consecutive layers. Correlations between layers of a word are treated by the following estimate.

### Single-word bounds

For the uniform centered 32-bit word the lower balanced radix-eight digits are independent uniform on −4,…,3. The last equals a uniform choice from −2,…,1 shifted by 1 when the recomposed lower integer is negative. Its sign test depends on the highest nonzero lower digit. Put ω=exp(2πi/16) and use the weights W,V from [rowbounds.py](rowbounds.py) for lower and top labels. The absolute expectation of the word character is at most the product of its weights.

Here are details of the refinement of [the earlier digit bound](../slots.md). Write x for a uniform lower digit. At every t≠0,

    |E ω^(tx)| ≤ .845 Wₜ,
    |E 1[x<0] ω^(tx)| + 1/8 ≤ Wₜ.

The expectation of a phase on the lower digits times the negative-sign indicator has modulus at most the product of lower weights by recursion. A leading negative digit fixes the sign and a zero digit continues at cost 1/8. At a zero label one may condition on the corresponding digit. For top label c≠0 let d꜀ be the modulus of the average over its four consecutive choices. For the highest nonzero lower label t put

    A = max_{s=0,1} |E ω^(tx+c·1[x<s])|.

The finite checks give d꜀≤V꜀ and d꜀ max(A,.845 A+|1−ω^c|/8) ≤ V꜀ Wₜ. With just one nonzero lower label mix over the lower sign using A. With more, use s=0 and charge the correction at x=0 by the preceding indicator bound. There is at least one additional .845 factor on the uncorrected term. Higher zero labels can first be fixed, and if they decide the sign the separate digit bounds suffice. With no nonzero lower label the bound d꜀ suffices. The check evaluates squared absolute sums by enclosing cosines of multiples of π/8 using nested rational bounds on square roots. For nonzero c divisible by four the top sum vanishes exactly.

Consequently the sum over all lane label vectors with entries multiples of h of the s-power of these product weights is at most

    Dₕ(s)=(Σ Wᵢ^s)^112 max(Σ Wᵢ^s,Σ Vᵢ^s)^16,

with each sum over multiples of h. This expression permits fewer than sixteen top entries. Use absolute values only after averaging each selected word. The mask differences and the selected words are independent across the selected rows in the reference calculation. The average squared bias of λ is bounded by the product over rows of

    Aᵣ(λ) = E_δ product of digit weights on the output labels in this row.

We can bound the sum of these products on any frequency family by the geometric mean of the individual sums of the powers Aᵣ(λ)^u, u=12 or 8, by Hölder. In particular differences in layer locations between rows need no alignment.

### Controlling one strong lane

Call a lane strong if its λ entries are not all divisible by four, and let t count these lanes. For t≥1 apply Hölder over the strong lanes with exponent t, dropping all other factors bounded by one. In one strong lane the label polynomial has either an odd coefficient or twice an odd coefficient after removing a common factor two. In the first case the output determines δ modulo 8 at k=1 or modulo 4 at k=2. In the second case it determines δ modulo 4 at k=1 or modulo 2 at k=2. This follows from the prime 1+X in the integral ring ℤ[X]/(X¹²⁸+1) whose 128th power is associated to two, as in [the ring argument](../../foldlaw/argument.md). A polynomial nonzero modulo two has order below 128 at this prime. The same holds after reflection.

In the first case δ is recovered exactly from the output, since the coordinate ranges are [−2,2] and [−1,1]. The second case merges signs of entries ±2 or ±1 respectively. Use p=a/b>1 and its conjugate p′. The bound on the lane is

    ||law of the recovered classes||ₚ Dₕ(tp′)^(1/p′),

by Hölder on the output vectors, with h=1 or 2 at k=1, and h=2 or 4 at k=2. The output classes may refine the recovered classes, which can only decrease their p-norm.

For k=1 let a₀ count positions used by both masks with the same sign, b₀ those with opposite signs, and c₀=31−a₀−b₀ those unique to each. With j=0 in the first case or j=b₀ with merging, there are at most

    binom(128,b₀) binom(128−b₀,2c₀) 2^(b₀+2c₀−j)

vectors, each with probability at most

    binom(2c₀,c₀) binom(128−b₀−2c₀,a₀) 2^(a₀+j) / 2²⁵⁸.

The nonzero locations determine b₀ and c₀. This allows all supports in the numerator only. For k=2 let a₀ count unequal signs and j=a₀ without merging, zero with merging. The number of vectors is bounded by binom(128,a₀)2^j, and each costs at most binom(128−a₀,31−a₀)/2^(129+j), averaging over the original supports. The function maximum in the script takes the worse of the two Hölder estimates for a given t, writing the result Mₜ. One may truncate t in this calculation because weights do not exceed one. Put M₀=1.

### Small numbers of strong lanes at k=1

Put H=4j. For each t bound the number of labels by

    Nₜ=binom(C,t) Σ_{i=t}^H binom(128t,i) 15^i B(N−128t,3,H−i).

This counts even the zero vector when t=0. The crude contribution Nₜ Mₜ^12 suffices at t≥6.

For smaller t choose an integer 6≤s≤10. Separate δ with equal supports, of probability 2⁻⁹⁸. For the rest write v for the binary order of δ in 1+X. This lies in 1,…,125 since the parity difference has even weight at most 62 and nonzero vectors of the ideal of order 126 have higher weight. Its probability at a given v is at most

    pᵥ=min(1, 2^(128−v−98),
       2⁻¹⁹⁶ Σ_{j=0}^31 Cᵥ(2j) binom(2j,j) binom(128−2j,31−j)),

where Cᵥ(i) counts binary words of weight i in the length-128 ideal of order v. This is the support count of [the earlier support calculation](../../lowcost/singlelow.py). At length n=2m, orders v≥m repeat each word of length m and order v−m twice. At v<m the two halves have sum in the smaller ideal of order v, and the first half is arbitrary. Each summed word of weight i gives 2^i binom(m−i,j) words of weight i+2j. This proves the code recursion used here.

For this δ, multiplication modulo 16 has kernel on each lane equal to eight times the binary ideal of order 128−v. Indeed δ has integral order v<128 at 1+X and 16 has order 512. The kernel is the ideal of order 512−v modulo 16, giving exactly the stated binary multiple. Thus each output has a preimage coset whose vectors of total weight ≤H are at most

    Rᵥ = ceil(z^(−H) (Σ C₁₂₈₋ᵥ(i) z^i)^C),     0<z≤1.

To justify centering the coset, the product weight z^(number of nonzero coordinates) has nonnegative Fourier coefficients because every scalar weight is z+(1−z)1[x=0]. Summing over a coset retains only characters trivial on the kernel, and at zero shift all those terms have phase one. The script chooses a rational z separately for each bound, rounding the kernel sum upward to a multiple of 2⁻⁴⁸ before taking its C-th power.

For fixed δ of order v the sum of s-powers of the weights over these λ is thus bounded by

    Uᵥ = min(Nₜ, binom(C,t) Rᵥ D₁(s)^t (1+3·.180^s)^(128(C−t))).

Outside strong lanes only multiples of four can occur. Apply Minkowski in the λ variable to the δ average of weight vectors and use Aᵣ≤Mₜ for the remaining powers. The total contribution for each row, hence for the Hölder comparison over rows, is at most

    Mₜ^(12−s) (2⁻⁹⁸ Nₜ^(1/s) + Σ pᵥ Uᵥ^(1/s))^s.

Use the least of the bounds checked for this t and sum over t. All roots in the calculation are rounded up by integer arithmetic. Only displayed logarithms are approximate.

## The k=2 spectrum

Use j=2, so the label support is at most h=8, and C=N/128 lanes. Use the preceding M₁ and M₂. Use their eighth powers. Call a lane weak if it has a nonzero label and all its labels are multiples of four on the modulus-eight grid. Strong means at least one label not a multiple of four. When there is precisely one strong lane, call the lanes with its same offset modulo 16 and position distance one or two **near** that lane. There are at most four near lanes. All other weak lanes are called far. With no strong lane all weak lanes are far.

A far lane shares no native word with a strong lane. The offset modulo 16 is preserved by the mask strides and all native layers begin at multiples of 256. At distance three or more between slots the closest layers are separated by at least 17 layer indices, more than the eleven layers of a native word. Different products supplying a selected interval have disjoint sets of independent words. This statement is about the independent reference grid used after Jensen. The near lanes are necessary because a top digit can couple to a lower digit of the same word.

If any far lane gives nonzero output modulo eight in a row, the word average is zero. Its phase uses only parities on every shared word and these parities are jointly uniform, including the top parity. When a far lane carries just one label, getting zero output forces every sign flip in that row to vanish, costing 2⁻³¹. For any nonzero far lane, divide its labels by four. The resulting binary word has weight ≤8. Every nonzero word in the length-128 ideal of order 113 has weight greater than 12 by the code recursion above. Thus the word has order at most 112, and its product with δ can vanish modulo two only if δ has order at least 16. Its support then has even parity in every residue class modulo 16. For a mask support occupying j such classes this condition has probability 2⁻ʲ over the independent flips. Counting supersets of occupied classes and allowing all supports in the numerator gives

    M* = Σ binom(16,j) binom(8j,31) / 2¹¹⁴.

Each 31-subset occurs once for each of the 2^(16−j) supersets.

Write B(n,a,h)=Σ_{j≤h} binom(n,j)a^j. Bound the number of ways to put m labels on far lanes, each occupied at least twice, by

    D(m) = Σ_{i=1}^{floor(m/2)} binom(C,i) binom(128i,m).

All labels in a weak lane have just one possible nonzero value. Put

    P = C Σ_{t=1}^h binom(128,t) 7^t B(512,1,h−t),
    Q = Σ_{m=2}^h D(m)
        + C Σ_{t=1}^{h−2} binom(128,t) 7^t Σ_{m=2}^{h−t} D(m) B(512,1,h−t−m).

Then use

    S ≤ P M₁⁸ + Q (M*)⁸ + B(N,7,h) (M₂⁸ + 2⁻²⁴⁸).

In order, the cases are one strong lane with no far lane, at most one strong lane with some far lane and no far singleton, at least two strong lanes, and the remaining far singleton case. The first two counts include arbitrary weak labels on the near lanes. The expression uses the same Hölder step across mask rows as detector.md. Although actual layer indices can differ across those rows, the bound uses the same conservative distance-two neighborhood on all of them.

## Total bound

With S the appropriate spectrum sum and μ(c), v(c) the preceding grid bounds, use

    A(c) = μ(c) + √(2v(c) S).

On the above hits the contribution to probability is at most A(c). At T>0 the complementary norm event has probability at most A(N)·(b/(T−b))^(2j). Indeed the same nonnegative polynomial with the identity projection there exceeds ((T−b)/b)^(2j). This second use also drops all hit restrictions. The [calculation](rowbounds.log) adds the two charges. The binary search for c is only a way to find a successful certificate. Every chosen c receives the final direct check.
