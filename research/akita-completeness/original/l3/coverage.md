# Audit and a history bound for the unmodified L3 search

All archive paths below refer to research/akita-completeness at 6e9f3ab2d. This is a mathematical argument with exact finite checks. It does not claim kernel verification or verify the antecedent archive proofs from scratch.

## Results

Fix any admitted request and ordinary query before the shared ideal setup in historymass/README.md. Use the original direct fp32 schedule with the radix interpretation of reference/model.py. Write H₃ for reaching L3 and exhausting its 4,096 attempts. Scores on the left of the following statements use the actual selected earlier values and selected L2 masks, before integrating the one shared opening point.

* For X **exactly as in pooledcost/directscore/README.md**, Pr[H₃ and X≤3800] ≤ .003971520758. The archived threshold there was 2832. This uses no special test of physical row 9.
* In pooledcost/switching/README.md replace structural-zero surcharges (2400,2050,2000,2000) by **(1539,1303,1250,1232)**, leaving the clamp, live branch and all other terms unchanged. Denote this score by Y. It is pointwise no larger than that archive's X† because the clamped polynomials are increasing. Then Pr[H₃ and (Y≤4800 or X≤3790)] ≤ .003973826553. With 3800 in place of 3790 the bound is .003998962759. There is one charge for this union.
* The full probability is at most .004 **if** the raw expectation of min(5522500,(X−1850)₊²) is at most 16102.066657. The old directscore sufficient condition used a clip of 2365320 and an allowance of 7573.512832. Other sufficient tests appear below. These moment hypotheses remain open. The indicated intersections are joint probabilities, with no division by a reach or score probability.

Run from this directory with Python assertions enabled.

    python3 -B table.py
    python3 -B audit.py
    python3 -B verify.py

The checksum in bridge.py pins the input Fourier table and the archived slices table. The checks use only rational or integer arithmetic. The old live margin entries are read from pooledcost/switching/switch_prices.log as previously established bounds. The new direct result needs no such entries in its proof. Its executable check can also be run alone by calling verify.direct() and the associated score and tails functions. Searches under exploratory are unnecessary for verification.

## Audit of review.md

I found no error in the Fourier bound or its table. Rerunning table.py, certificate.py, benchmark.py and eaton.py in this directory matched the original outputs byte for byte. The table SHA-256 is 1c2162674cec7ac98cac950381641d6c09b836bb243d2420bed8afc7f3d58360. The following checks address the points where a constant, phase or quantifier could change the result.

1. The 128-site packing in law/prefix.hpp uses two singletons and three pairs for each of 16 offsets. The pair norm is 2(x²+y²), its two magnitudes sum to 2 max(|x|,|y|), and they agree modulo 2. Each plane of the physical layout in pooledcost/balanced/opening.md uses digits in [−8,7] or a smaller range. In law/response.hpp the independent mask per row uses bits 0–30 for signs and 31–128 for the rank. Index j of the rotated row visits input j−k modulo 128, with a deterministic negacyclic sign. For a single scalar, all 372 signs remain fair and independent conditional on supports. A pass accepts [−528,495]. No factorization across columns or rotations is used. audit.py independently checks each cylinder's extreme colex ranks by summing binomial coefficients, the complete tiling of [0,2⁹⁸), exclusion of 127, exchangeability of 123–125, the packing arithmetic and the threshold split.
2. The Fourier transform of the periodic upper function with positive exponent is the geometric factor 1/(1−q exp(iθ)) plus the padding terms exp(−idθ). The inversion sign merely conjugates the transform of the real tilted law. The signed expectation has real part cos(aθ) cosh(−a log q), imaginary part sin(aθ) sinh(−a log q). The ratio of geometric kernel with real numerator 1−q cos θ and imaginary numerator q sin θ to 1+q²−2q cos θ has nonnegative numerators on [0,π]. This validates the endpoint division in kernel. Rectangular multiplication by the positive hyperbolic factors and the quadrants used in cos_range are consistent. audit.py independently encloses the 1,024 roots by the Machin identity π=16 atan(1/5)−4 atan(1/239), alternating series and a degree-40 cosine Taylor estimate with derivative bound one.
3. On the accepted frequencies, grouping pairs inside each optional population takes the absolute value **after** summing the two singleton coefficients. When excluding the pair currently compared, a monomial of degree m occupies at most 2m sites. Its extension to an untouched singleton has factor at least 1 and to an untouched pair at least 3/2, so the count by physical sites gives at least 3/4 per site. Reverse multiplicity is at most m+1 even after earlier replacements by (1+u)². This verifies the needed A_{k−1}≥A_{k−2}. Each uncovered large optional entry requires a distinct missing companion. The improved bound h₁₆−1 can replace .26 in the final estimate for those entries and for the forced positions, with all comparisons unchanged.
4. For the power-mean check the derivative is nonpositive precisely when A/C is at most (a^r−b^r)/(b^(r−1)−a^(r−1)) on a>b. This ratio is a weighted mean of r s/(1−r) over s in [b,a]. Since b≥1, the cylinder criterion suffices. The six remaining u coordinates are shared by all good cylinder ratios. Convexity of their weighted sum of exponentials justifies the common-corner maximum. In audit.py I separately bounded each exponential using 80 Taylor terms and a geometric upper remainder for positive argument, with even Taylor upper bound at negative argument. This gives K≤1.000219048400410 and H≤13.311130048264839 independently, sufficient for the reported constants. The table still uses its own slightly larger K.
5. In the chord g, the negative lower endpoint is safe because it is above −372. Differentiating twice gives the stated lower bound using monotonicity of f′ and f″. The factor p/2−2D/128 is strictly positive. Rounding B upward widens a valid chord while keeping the actual expected argument fixed. The convexity check applies to the unrounded scalar function on the whole interval of the cap. Rounded endpoint values dominate it. Thus different tilts at adjacent intervals, a minimum at a common endpoint and the final suffix minimum are valid. The amplitude λ weights equal the share of actual energy and are common to both thresholds and every frequency. At V=0 use zero directly. At the saturation end a price 512 covers an entire column's union, even when it does not bound the sum of scalar probabilities. The final divide-by-512 occurs after union over each column.
6. The DeepMind declarations at a83cc06 have the hypotheses stated in review.md. In particular the equal-weight comparison at RademacherComparison.lean lines 506 and 549 requires independent signs on each side and an even C² test with convex second derivative. The Gaussian version at 1264 requires integrability. KmtRadTail.lean line 1011 indeed uses the witness V₀=(2400M)² in its proof. The Eaton program's positive-part linear dominance checks, balancing, deletion expectation including 127, coordinate rounding and final two-integer interpolation agree with the written proof. The 341-sign cubic lower bound is correct **for fixed thresholds 496,529**. If a claim of optimality allows moving to the first lattice hits 498,534 for this example, the cost drops to approximately 1.05237. audit.py proves a lower bound 1.0523666817 even then, so this qualification does not affect the obstruction to that replacement. The example is an allowed geometric vector. It makes no reachability claim.

## Pricing at the true history

Here are the details for the two score statements. Use the bands of lengths n=(80,160,32,240), image counts m=(5,4,5,5), binary caps B=(0,224,224,0). In column j let L,M,H be low, carried middle and high pair energies and S the actual sum of image energies. The high pair is zero on an invalid decomposition. The columns use the same layout and invalid extension as pooledcost/directscore/README.md. The averaged high statistic is G_c=avg_j((H_j−c)₊/10000)^4. The positive score part is R(x)=((x₊)²+.32849x₊−.89736)₊² at x=(L+M−19264)/800. Take P_i in ascending powers from COEFF in bridge.py, exactly the four archived polynomials.

For X add P_i((S−4816m_i−194)/(400m_i)) to R before averaging. For Y add P_i(max(−5/2,(S+z−4816m_i−194)/(400m_i))), where z is the new surcharge on a structural zero of the row-9 source and zero otherwise. These rules do not inspect the fresh point, rejected tapes or the selected index.

Let C_k be the smaller of the new Fourier price and columnlaw/sparse/levels.txt, using 512 beyond a table's last cap. The latter has the digest of directl3/direct.py. Prices are in billionths. Fix earlier setup and history, one prospective L2 index and masks. For X use C in every column. For Y use C on the structural-zero branch and precisely the archived live estimates on the other branch. When retaining the live comparison, pay its exceptional event once as in pooledcost/rotations/grid.md. All tables concern one fresh L3 attempt. For a passing point let q be its actual failure probability, setting q=0 on failure of the earlier stage. Take W=q^4096 times any permitted pre-point event and p=E_point W. All inequalities below hold for the same p. They allow candidate-index dependent binary terms because the cap is uniform in that index.

On a pass set k=ceil((L+M+H+B_i+S)/50). For nonopening columns the charge y is C_k/10⁹ through k=2862, then 513. For opening columns construct G from the first two C entries and append max(C_k,2G_{k−1}−G_{k−2}). This increasing convex guide dominates the prices. With L*=16384 define the tick value X₀(E)=L*G((E+49)/50)/10⁹ using linear interpolation. For k≤2363 the actual energy is bounded by 50k+O, where O is the opening energy. On integers the guide at this argument covers the actual staircase. Its value does not exceed 450L* for O≤14336. For larger k use a zero surrogate inside the block plus 512 units outside. The zero surrogate's charge is ≤1, hence a total payment of 513 suffices, retaining the logarithmic term.

The comparison is exactly pooledcost/directscore/columns.md applied to the new guide. For rate r in each opening band use N=ceil(100L*/r), β=1+1/N and Q=2³²−99. On the auxiliary four-digit grid put U₀=56Σd² for four independent digits uniform in [−8,7]. The code charges() checks

    (2³²/Q)^4 (E_grid β^(ceil X₀(50k+U₀) − b))^8 ≤ 1

at a nonnegative integer b for each individual knot. Its powers use upper integer rounding with unit 2^−70 for positive and negative exponents. The negative odd case uses floor division, so 2 floor(i/2)+1=i. The exact inequality above is checked at the chosen b, independently of how the binary search locates it.

For each block of eight use the same rate across the block and v=ceil((N+1)log(1/p)/8). Since β^v≥p^(−1/8), the product of the eight shifted grid inequalities pays at most p after the single four-word density. The fourword/README.md hinge comparison on good prefixes, with tick sum T₀ and b₀=Σ(b+v), gives

    E_point(T₀−b₀+N)₊ ≤ Np + [9/(2Q²)](8·450L*+N).

Indeed (N+t)₊≤Nβ^t for all integers t and the eight grid coordinates are independent on the comparison grid. The error is ≤8·2^−39 by the code. For p≥2^−39 and W≤1 this yields E_point W T₀≤p b₀+8p. Thus y=ceil(10⁹(b+2)/L*)/10⁹ covers both the error and rounding v. For Y the archived live guide and the new structural guide can share one block because they obey the same convexity, tick cap and rate bounds separately. No independence between actual columns is required. Summation gives

    E_point Wq ≤ p(avg_j y_j − γ log p)
    γ = [80(N₀+1)+160(N₁+1)]/(512·8L*).

For a row (T,r₀,r₁,f,c) from TEST in verify.py or ARCHIVE in bridge.py, merge the nondecreasing first differences of R(u/800) and f(u/10000)^4 for nonnegative integers u. Summing the smallest d yields their minimum total cost C_f(d) at arguments adding to d. A pass requires their arguments (L+M−19264)₊ and (H−c)₊ to add to at least d=(50k−49−B_i−S−19264−c)₊. Therefore the column score plus high penalty minus T y is bounded below by the minimum of

    P_i(image argument) + C_f(d) − T y

over all k and integer S satisfying max(0,50k−49−B_i−86016) ≤ S ≤ min(14336(m_i−δ),50k−B_i). Here δ=1 on the structural-zero branch only. The image and merged terms each have nondecreasing first differences, checked on their entire domains. The latter remains convex after reflection and truncation at zero since it starts with nonnegative increments. Thus neighbor checks suffice for the returned minimum at each knot. band() uses exact integer cross multiplication and downward rounding in millionths. The structural-zero slacks in verify.log compare against the lesser of the old live and old structural margins **band by band**. All are positive, so every old level and log coefficient remains valid for Y.

Let ℓ be the band-weighted average of the lower margins, in ordinary units. Convexity gives p·p^(1/4096)≤E_point Wq since W≤q^4096. Using p^(1/4096)≥1+log(p)/4096, each row yields

    v + h log p ≤ score + f G_c,   v=T+ℓ,   h=T(γ+1/4096).

The code rounds v down and h up in millionths. The headerless direct and switch lines in verify.log give the row index followed by these two scaled integers.

## Selection, intersections and the remaining statistic

The raw measure keeps one prospective proposal at each of L0, L1 and L2 before the point and gives zero cost on earlier stops. As in pooledcost/balanced/opening.md and pooledcost/guards.md the comparison factor is F=1000421/995000, from the earlier selected-value density 1.000421 and the L2 geometric sum ≤200/199. For a common nonnegative bound A on p uniform in the candidate index, the selected intersection is bounded by e+F E_raw A. The exception cost e is 205/10¹² for X alone or 2306/10⁹ with Y. This step integrates the point separately at each prospective success and pays the sum over previous failures only after a common bound. Both events inspect just the common earlier data and masks. This uses the shared ideal setup throughout.

Use the archived pooledcost/highpair/proof.md and curve.csv bounds E_raw G₇₅₀≤μ=(377591/10⁷)^4 and E_raw G₉₅₀≤ν=(319372/10⁷)^4. For a score threshold b and constants α,λ the checker covers [α,1] by consecutive intervals. On each, it verifies at the two ends

    v+h log p ≥ b+f μ(p−α)/λ.

Concavity extends the inequality across the interval. The upper bound t on −log p is checked by p times the positive Taylor polynomial of exp(t) through degree 64 being at least 1. Consequently p≤α+λG₇₅₀/μ whenever the score event holds, and the same bound covers smaller p. With X alone choose α=.000470 and λ=.003480 for b=3800. For the union with Y≤4800, the same bound works on either branch with α=.000360, λ=.003590 at X≤3790, or α=.000389, λ=.003586 at X≤3800. The score() calls in verify.py give all breakpoints and the exact margins. In each case charge e+F(α+λ) once. In particular this does not add probabilities for two overlapping tests.

For unrestricted X use TEST rows 7–9 on [10^−7,.1],[.1,.99],[.99,1], writing a=10^−7 and g=1200000 G₉₅₀. For b=1850,1920,2050,2250 and d=4200−b the endpoint checks give b+d(p−a)≤X+g. Thus p≤a+(min(d,(X−b)₊)+g)/d, also for p<a. The sufficient raw means of the clipped linear part for .004 are respectively 8.100385911, 7.821910167, 7.304740927 and 6.509095943. For the square test use b=1850, D=5522500, r=5000,1175,1175 on these three intervals. The checker gives b+D/(4r)+r(p−a)≤X+g. Since u≤D/(4r)+ru²/D at u=(X−b)₊ and p≤1, one may use

    A = a + min(D,(X−b)₊²)/D + g/1175.

Using ν and the same F,e gives the stated 16102.066657. These bounds control selected costs conditional on raw moment inequalities. They leave the distribution of the shared low and middle response energies and the image energies to be proved for arbitrary fixed inputs.
