# L5 without a spread hypothesis

This calculation sums **all** selected L4 mask possibilities in the original ideal-coefficient experiment. It uses the affine tree, rank tests, notation, packing, low projection and reserved opening estimates of l5.md. The binary spread parameter in that document becomes an integration variable here. No mask class is discarded.

## Results

Let R, T, O be the response, image and opening contributions to the physical L5 input. Use C₄ for the T4 omitted-coordinate correction of original/images.md. Retain condition 1 of l5.md, the full conditional ranks of T3, joint B3,D3, and the first reduced compression outputs. With that condition and reaching L5, the following are **joint** probability bounds.

| Additional requirement | Event | Upper probability |
|---|---|---:|
| none | R+T−C₄≥43,652,000 | exp(−96) |
| actual L4 admission ≥1/40 | R+T−C₄≥43,594,000 | exp(−96) |
| Opening interface below | R+T+O≥47,009,140 | exp(−96.99) |
| Opening interface and admission ≥1/40 | R+T+O≥47,009,140 | exp(−101.62) |

The first two lines require no opening comparison and respectively leave 3,357,140 and 3,415,140 for O+C₄. The third line prices all 4096 attempts and is sufficient for cap/31. The fourth uses the sharper geometric price. Additional exclusions used by the opening proof must be charged separately. The ranks are not proved here. Alternatively, with total rank deficiency D across the three readouts, one can add D log(4294967197)/.000040 to the corresponding energy threshold. This is enough because all the tilts below are at least .000040.

**Opening interface.** Apply the independent full-group comparisons for rows 4,5,6 in l5.md, with the response tilt unchanged under the three-way Hölder step. In either of the two face layouts, allow an extra log cost g(s) beyond ρ^(8·128)[F(s)^32 F(2s)^96]^8 for all opening terms and C₄ taken together. The values g(.000080)=15.26, g(.000060)=11.27, g(.000040)=7.48 are the supplied opening budget for U₄+C₄≤1,700,000. This integration takes that separate result as a premise. It explicitly charges the worse main/earlier response multiplier in each Hölder factor. There is no assertion that the endpoint condition or U₄+C₄ limit holds throughout. The uniform translation premise must cover the high-plane replacements. If the opening calculation has an exceptional set determined by a common endpoint, intersect this assertion with the good endpoint and charge the exceptional probability once separately.

## Ten classes of actual row masks

Work on a single prospective attempt before selection. Conditional on a full pool the mask rows are independent uniform on the actual rounded acceptance set. To see this, first condition on all proposal acceptance indicators. Within successful positions the values are independent uniform accepted values, so the same joint law holds for the first required number on every such indicator pattern. The probability of pool success is bounded by one. The accepted set contains fraction ≥.7115 of the full weight-31 signed shell by the inner count in original/uniform/uniform.md. For a support event its probability for one row is thus at most its full-shell probability divided by .7115. Retain the exact filter bound ‖C‖²_op≤339/2 on every accepted multiplication matrix C.

For each mask let u be a binary 128-vector and call it periodic if shifting by 64 gives the same vector. Say the mask meets (dₙ,dₚ) when |u|+|Cᵀu| is at least dₚ for nonzero periodic u and at least dₙ for nonperiodic u, with binary arithmetic. Assign the first pair it meets in this list, indexed 0 through 9:
```
(22,20), (20,16), (18,16), (18,8), (16,8),
(14,8),  (12,4),  (10,4),  (8,4),   (4,4).
```
The last property is automatic. Both weights have the same parity as C is odd-weight. A singleton has image weight 31, and C is invertible modulo two. Only rows 4,5,6 need a class.

### Counting the probabilities

For n a power of two the binary cyclic algebra is 𝔽₂[X]/(X+1)ⁿ. Its ideal Hₖ of dimension k comprises the multiples of (X+1)^{n−k}. A vector of rank k here means membership in Hₖ∖H_{k−1}. Its cyclic shifts span dimension k. Let E(n,k;x) be the ordinary weight enumerator of Hₖ. At k=0 it is 1, and E(1,1;x)=1+x. Writing n=2h,
```
k≤h : E(n,k;x)=E(h,k;x²),
k>h : E(n,k;x)=Σ_w [x^w]E(h,k−h;x) · (2x)^w(1+x²)^(h−w).
```
Indeed when k≤h the two halves are identical. Otherwise the sum of the halves belongs to H_{k−h} in length h and the first half is arbitrary. This proves spectrum.spec and gives counts N(k,w) of rank exactly k by subtraction. In length 128 the periodic case is k≤64.

For a fixed u of rank k the map from the mask support to Cᵀu is binary cyclic convolution after a coordinate reversal. Its kernel up to reversal is H_{128−k}. For an odd-weight mask, Cᵀu has rank exactly k. For 0<x≤1 a coset of a binary linear subspace has weight enumerator at x no greater than that of the subspace. Indeed the indicator of the coset is the sum of dual characters divided by the number of characters, each with a sign. Its sum against x^weight has the terms (1+x)^{128−w}(1−x)^w before signs, all nonnegative. Dropping the signs gives the subspace. In particular a coset contains at most
```
Bₖ = min_{x∈{.01,.02,…,1}} E(128,128−k;x) / x³¹
```
weight-31 supports. No independence of support coordinates is used.

Pairs (u,Cᵀu) of rank k occur in simultaneous cyclic orbits of size lₖ, the least power of two ≥k. In fact X^l−1=(X+1)^l for powers of two and the period divides 128. Every violating mask therefore supplies at least lₖ pairs if it supplies one at rank k. The probability of not meeting (dₙ,dₚ) is at most
```
Σₖ Bₖ/lₖ · Σ_{r+a<d(k)} N(k,r) N(k,a) / (.7115 binom(128,31)),
```
where d(k)=dₚ for k≤64 and dₙ otherwise. This is aggregate.probability for the next class. Use 1 for class 0. The ordered triple price is the product of the individual prices **before** first-success selection. It is not a claim that the actual chosen masks have the product law.

## Sharper Fourier factors

Keep all definitions of l5.md for a single column. The vector u=y mod 2 of a Fourier frequency has weight r. Let b be the number of complete antipodal pairs among its positions. Then u is periodic exactly when 2b=r. In the pivot argument for a given donor write A for the active set, a=|A|. The minimum active size is
```
l=max(2,dₚ−r) for periodic u,   l=max(1,dₙ−r) otherwise.
```
The periodic case uses that Cᵀ preserves periodicity. For ordinary distance d let m_d(n) be the maximum dimension allowed on n sites by the shortening inequality G in l5.md. In the subspace U from that argument, the periodic part has dimension at most b, since a periodic vector supported on supp(u) can use only its b pairs. A linear complement consists of zero and nonperiodic elements. Hence one can take
```
m*=min(a,r,m_min(dₙ,dₚ)(a+r),b+m_{dₙ}(a+r)),   k=r−m*.
```
The resulting bound without the light-position discount equals
```
(p₁/p₀)^r a₀^128 (a₁p₀/(p₁a₀))^k (εp₀/a₀)^a.
```
It is used only when k≤128−a. The number of patterns with r,b, already discounted by 1/2 for every light position, is the coefficient of x^r y^b in
```
(1+x+x²y/4)^16(1+2x+x²y)^48.
```
This counts all 64 antipodal pairs, including the 16 light pairs.

There is a useful rotational improvement. Average over rotations of u by multiples of four, which preserve r, b and the light-position discount. For each fixed donor Cᵀu rotates the same way. If it has weight w then exactly w/4 of its occupied sites on average are among the 32 singletons of the pack. At least half the rotations have ≤w/2 singleton sites. On any rotation with a nonvanishing contribution no pair contains two odd sites, so a equals twice w minus the singleton count. Thus on at least half the rotations either the contribution vanishes or a≥3l/2. Replace the maximum over a≥l by half the sum of this maximum and the one over 2a≥3l. No randomness of the masks is asserted by this reindexing of a finite Fourier sum.

For each r and periodicity flag, take one pivot donor in turn. Each other donor contributes at most ε to the power of its own minimum active size. The minimum of the resulting upper bounds for the sum at that r and flag is valid. Add the common all-even part once. These operations are profile and fee in aggregate.py.

## A second estimate for the rare classes

The following estimate needs no spread assumption. A further small improvement uses dₙ≥10 when available. Work on one column with n=1,2,3 independent low donors as in l5.md. Translations are arbitrary. Write
```
f(x)=r(x)²−341.5,     Z=Σᵢ wᵢ f(zᵢ),
```
where r is the balanced residue modulo 64. The following estimates concern the grid with donor digits uniform on the 32 values −16 through 15.

### Scalar Fourier moments

For j≠0 the absolute Fourier coefficients of f are vⱼ=1/(2 sin²(πj/64)). The cyclic second difference of the square is 2 except at the endpoint where it is 2−128, proving the formula and the alternating signs. Thus Σ vⱼ=682.5 and the odd and nonzero even portions sum to 512 and 170.5, by evaluating at 32 and 0. Set v₀=0. Parseval gives Σ vⱼ²=V=93434.25. With g(x)=(f(x)−f(x+32))/2, Parseval also gives
```
Σ_{j odd} vⱼ(vⱼ+v_{j+32})=mean_x [(1+(−1)^x)g(x)²]=88064≤V,
```
since all odd coefficients have the same sign.

Nonzero even frequencies of a single scalar vanish: the 32-even residue obstruction would require a parity annihilator of weight one, ruled out in l5.md. For an odd frequency Cᵀu has weight 31 for each donor. Hence |E f(zᵢ)|≤682.5 ε³¹ and E f(zᵢ)²≤V+682.5² ε³¹ using the Fourier convolution for f². In particular E Z≤1.

### Pairs and signed autocorrelation

Fix positions separated by j≠0. In E f(zᵢ) f(zᵢ₊ⱼ) the two-even part costs at most .25 since both frequencies have to be 32. The mixed part costs at most 2·512·170.5 ε³¹. For the two-odd part fix one donor c and let
```
b=31−|supp(c)∩supp(Sʲc)|,      ρⱼ=⟨c,Sʲc⟩
```
with S the signed negacyclic shift. Then b≥1 because an odd-sized subset cannot be invariant under a nontrivial cyclic shift of a power-of-two length. The two shifted rows of C have 2b exclusive odd sites. Every surviving product accordingly has modulus ≤ε^{2b}. If b≥11 this contributes ≤512² ε²²<14 over all odd frequencies.

For b≤10 the overlap 31−b exceeds 2b. At any overlapping position the transformed coefficient is even. Unless divisible by 32, this coefficient must be paired with an odd position to avoid a nonzero even transformed input frequency. Therefore the two odd frequencies h,l must satisfy l≡±h modulo 32. Fix one of these orientations. Let q be the number of overlap positions where the signed terms add modulo 32 instead of canceling. Then |ρⱼ|=|31−b−2q|. If q>2b the contribution vanishes. Otherwise each of the q positions requires a different odd partner. The two resulting odd frequencies at such a pair cannot both be ±1 modulo 64: half their sum or difference would make the even entry 0 or ±1 modulo 32, impossible here. At least one of these two factors therefore has modulus ≤.214 by 1/(32 sin(3π/64)). Consequently the modulus is bounded by ε^{2b}(.214)^q. In the other orientation exchange q and 31−b−q. Within one orientation the sum of frequency weights is precisely Σ_{h odd}v_h(v_h+v_{h+32}). It is important here to include both possible lifts modulo 64.

The signed autocorrelations satisfy Σ_{j≠0}ρⱼ²≤31·339/2−31² by the actual filter and the operator norm bound for the multiplication matrix. Also |ρⱼ|≤29. Otherwise the only possible larger value is 30. With the appropriate sign σ, ‖c−σ Sʲc‖²=2. The triangle inequality gives |ρ_{hj}|≥31−h² for h=1,…,5. The order of j modulo 128 cannot be ≤8, since its half-order shift is skew and would give zero for one of the first four. Hence the ten nonzero residues ±hj are distinct and their squared bounds already contradict the sum-of-squares estimate.

Enumerating the 10 possible small b and the q values in aggregate.check_variance gives a two-odd charge ≤14+Vρⱼ²/5000 and maximum individual modulus ≤.168. If the chosen donor has dₙ≥10 then b≥4 for j≠64 by the two-site test. At j=64 the correlation is zero. In this case the charge improves to 14+Vρⱼ²·375/10⁷. Each additional donor contributes an extra factor ≤.168 to the two-odd estimate. Summing over offsets uses Σᵢ wᵢ wᵢ₊ⱼ≤Σᵢ wᵢ²=416. The code checks
```
E Z² ≤ (74,46,41)·10⁶ for n=(1,2,3),
E Z² ≤ (46,41,41)·10⁶ if any donor has dₙ≥10.
```

### Bounding the large values of Z

Fix one donor and all translations, including other donors. Modulo 32 the logical digits are fully uniform. As in terminal.md the output modulo 32 is independent uniform within parity classes conditional on the whole parity vector. If x is the balanced residue modulo 32 in [−16,15], its larger lift square modulo 64 is (32−|x|)². Accordingly Z≤U=Σ wᵢ(32−|xᵢ|)²−224·341.5 with conditional MGF bounded by the product of the larger parity means at each site.

For z≤a the bound exp(tz)≤1+tz+z²(exp(ta)−1−ta)/a² follows from the integral remainder after the linear term. The quadratic majorant is nonnegative on the whole line, since its squared coefficient is at least t²/2. Thus for β>t,
```
E exp(tZ) ≤ 1+t+E Z² (exp(ta)−1−ta)/a² + exp(−(β−t)a) E exp(βU).
```
Use a=76000, β=.000860 for one donor and a=77000, β=.000900 otherwise. Divide by exp(−224·341.5t) Φ(t)^32 Φ(2t)^96 to compare to the normalized Fourier envelope. The code uses an upper exponential for the numerator and a lower positive Taylor sum for the denominator. The smaller certified normalized factor is used independently for each column. The input mask itself is never changed.

## Assembly and checking

Run `python3 -B aggregate.py`, with spectrum.py, l5.py and terminal.py beside it. For each ordered class triple choose the best of the three tilts. For each target row the branch cost includes the high-plane envelope and the product of the normalized donor factors over all columns. For the opening interface use the geometric mean of the three branch costs after taking the worse of the two face layouts separately on each row. Multiply by the fixed carry exponential, the unnormalized Φ factors, the T3 density cost and the corrected T4 image MGF. Add the opening budget when applicable, and apply the exponential threshold. The class probability multiplies this entire bound. Choosing the tilt independently per class is valid on the disjoint union before taking first-success selection. Sum the 1000 upper bounds and multiply by 4096 or 40. The first-success calculation requires no independence between the class and the selected response.

All threshold assertions are rational. The shared fixed-point unit is 10^220, with upward rounding on upper factors, downward rounding in lower denominators, and checked integer cube roots. Printed logarithms are diagnostics only. The largest term with all opening charges corresponds to classes (0,6,0), not the most common class (0,0,0).
