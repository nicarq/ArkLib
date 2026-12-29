# Terminal energy without the U₅ test

Fix an admitted request and ordinary query in the original coefficient experiment. With F₃,B₃,V₃ and d₄=0 as in combine.md and pair.md, C₅≤0, and actual admission at least 1/40 at L4 and 1/100 at L5, the joint probability of these tests, reaching terminal, and physical terminal source energy ≥36,624,205 is less than .38 exp(−96). One may replace the L5 floor by 1/200 at .76 exp(−96), or by 1/250 at .95 exp(−96). This proves no probability for failure of these remaining premises. More generally multiply the .38 by max(1,b₅/100) for an L5 selection price b₅. In particular this applies to a geometric selection bound on the event in question. The procedure, filter, setup observation order and nonce rule are unchanged.

Taking all 4096 candidate positions costs at most .38·40.96 exp(−96) < exp(−93). This removes the L5 admission premise entirely. The price bounds the event of reaching terminal with high energy. The separate contribution of L5 exhaustion is bounded in [the range calculation](../precursor/joint.md).

Replay here, after the earlier certificates in finish4.md and pair.md.

    clang++ -std=c++17 -O3 bins5.cpp -o bins5
    ./bins5 > bins5.hist
    python3 -B mat5.py
    python3 -B rates5.py
    python3 -B cert5.py

The main checker uses rare5.py, powers5.py and kernel5.py. All decisive bounds use integers or fractions. The polynomial choices are checked against the unrounded moments. The finite histogram covers every prime-field residue and is used only to evaluate a comparison polynomial.

## Pointwise terminal price

Use the common endpoint ρ with seven uniform K coordinates, Q=|K|=p⁴, p=2³²−99, η=2³²/p. On the fixed leaf before T₄, U=U₅, the first four Z₄-fed opening energies, is determined by this point. The point is independent of all earlier decisions. Use pair.md, opening.md and terminal.md in their given order, charging the corrected T₅, replacing C₅≤0 by zero, paying the original L5 selection, and comparing T₄ at full rank. Charge the common endpoint exception 2⁻¹⁴⁶ once.

For U≤1,780,000 use bias.md with J₅ from combine.md. cert5.small checks the Hermite estimate at tilt .000103 for this cutoff and nominal U=1,580,000, allowing an additional log cost 1.80. On the main branch use the pair price 95.992 and the saving log(4096/100)>3.71. On the skipped principal endpoints of mass ≤2⁻⁵² use the single-row exponent 90.83+3.71 with the entire increment .000103·200000. At ρ₆=0 of mass 1/Q the fallback price 65 of pair.md at b₅=40 and U=1,624,000 gives 64 after log(100/40)<1. Pay .000060·156000 for the increment. Including J₅ failure 2⁻¹⁵³ these bounds total <.155 exp(−96).

For larger U=x keep the point fixed. At ρ₆=0 use exp(−max(0,64−.000060(x−1624000))). Everywhere else on retained points use exp(−r(x)), with

    r(x) = max(0, max_s (A_s − 10⁻⁶ s(x−1580000))).
    s     32    40    50    60    70    80    90    100   103
    A_s   46.50 56.54 67.46 76.53 83.77 89.16 92.71 94.40 94.52

These use the single-row comparison throughout. rates5.py verifies each split.evalsplit exponent at the indicated tilt for each of the three faces. From their average subtract log(100/40), .19, and the log of exp(1580000·s·10⁻⁶) M(3s·10⁻⁶)/M(s·10⁻⁶)⁷, using the image grid M of opening.md. The same chi-square comparison applies at smaller tilts since log M(2t)−2 log M(t) is nondecreasing by convexity. Taking a minimum with one is valid on the original conditional probability.

## Earlier grid and paired geometry

Use the prospective L4 mask law with the original pool filter. The first-success price on the actual L4 admission event is 40. Only successful pools returning the required signed masks matter. In the earlier comparison remove tests in reverse order V₃,B₃,F₃ as in earlier.md, paying η^(128·102) for the binary suffix and T₃. Keep the four earlier opening rows and binary suffix as translations. The first four X₅ rows use exactly two digits L,H of each z₄ column 64r+j with r=0,…,3 and j=0,…,63. As in finish4.md, extend unwrapped integer z=L+64H off pass using the balanced low digit L and unbounded integer quotient. On passage the interval [−2080,2015] gives the actual representation.

For each response column c choose the T₃ cell i with i mod 256=c, 1108≤i<1780, minimizing k=(i−1108) mod 7. Every such k is ≤3. Within each group of seven let k be the last chosen low position. If the unchosen higher lows through position 5 are all zero, dominate the high digit law by mass 1/4 on each of five lifts. Otherwise the sign is fixed by those higher lows. This is a nonnegative comparison before any signed Fourier calculation. Its total multiplier is ≤∏(1+1/(4·32^(5−k)))^128 < exp(.496). The normalized replacement changes only nondonor laws. Thus the selected low cells are independent full 32-grids even after fixing all other cells. kernel5.density5 verifies the layout and total cost <67 including L4 selection. This comparison is used on positive tail contributions. It makes no claim of fresh setup conditional on earlier readings.

As in finish4.md let Aⱼ,Bⱼ be the 128 logical lanes in four rows of P L,P H with P=Stock.pack. For ρ₀≠1 the ratio R=ρ₀/(1−ρ₀) combines them as Aⱼ+R Bⱼ up to a common nonzero scalar. The remaining six axes interpolate over j. The 64 samples are independent on this comparison grid. At R=64, recombination gives the invertible P Cᵢ P map of combine.md on one donor in each row. Every affine codimension-t K event costs ≤32^(−4t), and affine rank d on M samples fails with probability ≤2·32^(−4(M−d)). This estimate holds also for a specified rank-d K-linear map on the logical coordinates.

The 64 pairs of logical lanes have eight physical entries each, all of one final weight w as in finish4.md. Form 16 groups, one per row and block of four consecutive pair indices. Each has eight weight-one and 24 weight-two words. Let G require full affine span at R in every projection to six groups. These are dimension 48 over K. Charge failure at R=64 directly by the grid estimate. On every remaining actual leaf at most binom(16,6)·48 finite ratios fail G, by the nonzero affine minors. These ratios will be paid separately.

## Regular Fourier moments

Work on the prospective comparison grid, conditional on non-Boolean axes. For any character of the 512 opening words fix its K-linear functional h by trace duality. Assume h≠0. For each j consider the K value h(Aⱼ+R Bⱼ). When two copies coincide identically in R they coincide at R=64, costing ≤32⁻⁴. Other collisions have at most one ratio root. Thus some column has conditional collision >c=2⁻¹³ on at most a fraction 64/((Q−2)(c−32⁻⁴)) of ratios.

At all other ratios omit G in the signed character integral and use the recurrence from finish4.md with two halves of 32, exponent 13 and enlargement factor ((Q−1)/(Q−2))⁶. To subtract the complement of G use the derivative estimate 8/Q times its mass at most

    binom(16,6) (48/(Q−2) + 2·32⁻⁶⁴),

except for a constant h value across all vertices, costing ≤(√c)⁶³ by the collision bound and independence. At poor ratios keep G and pay 8/Q times their mass for nonconstant h. Here a derivative of a nonconstant polynomial in the six unrestricted non-Boolean axes vanishes with probability ≤5/(Q−2), and the remaining mean costs ≤2/(Q−2). It remains to price h constant on the paired vertices on G.

Let f be either the sum of the five true low squares minus 5·341.5 or the centered smooth upper envelope f₀ from finish4.md, with absolute Fourier bound A=38000 or 4900 respectively. Put Z=Σw f/28000. In expanding Zⁿ normalize each factor by 896A/28000. Its absolute Fourier coefficients are dominated by a subprobability measure. Choose a group uniformly among 16, then a word in it proportionally to weight, then a prime frequency with mass |f̂|/A. The mass at a particular resulting 512-word vector is computed by summing over the choices. By the field-to-grid estimate and finish4.md, each f has second moment ≤560000 and mean of magnitude ≤.001. For true f the omitted 99 residues give the latter bound. Parseval also bounds each Fourier coefficient by 750.

Given the group hit counts choose six groups S with the largest counts, breaking ties by fixed order. Fix all summed frequencies outside S. If the outside functional is zero, annihilation on G is impossible for nonzero h. Otherwise the outside functional together with the 48 logical coordinates of S is a fixed surjective 49-dimensional map. At R=64 its affine rank failure costs ≤2·32⁻⁶⁰. Outside this failure a nonzero minor limits possible annihilating R to 49 values **independent of the frequencies inside S**. On G, for each such R the required inside functional is unique, because no nonzero difference on S annihilates the affine span. Hence all inside physical frequencies are uniquely determined by invertible trace duality. The determinant step does not require that all 128 logical coordinates span.

To bound the atom in a group with k hits, consider its one-hit subprobability measure. Its characteristic function on a uniform dual argument is real by symmetry and equals the weighted average of 32 independent single-word functions, each of magnitude ≤1, mean ≤.001/A in magnitude and second moment ≤560000/A². The last bound follows from Parseval after taking absolute values of coefficients. Fourier inversion bounds a k-hit atom by the kth absolute moment of this real average. For even k use binomial convolution of 1,.001/A,560000/A²,… with eight weights 1/56 and 24 weights 2/56. Use Cauchy between adjacent even moments at odd k. At k=1 also use 750/(28A) directly. Denote the bounds by cₖ.

kernel5.group_masses averages the product of the chosen six cₖ over the multinomial group counts. It rounds cₖ up on scale 2^(20k). For each possible sixth-largest count l split the groups into k≤5 strictly above l, j≤10 below l, and 16−k−j ties. The strict upper counts use their own factors and 6−k ties pay c_l. The binomial convolutions, tie multinomial and final 16ⁿ divisor count all labeled draws once. Call the result Dₙ. Combining the preceding errors, including the 49-dimensional rank failure, gives for every real polynomial P

    E[1_G P(Z)²] ≤ E_ind P(Z)²
       + Σₙ |[zⁿ]P²| (896A/28000)ⁿ (2⁻²²⁹ + 49Dₙ/(Q−2)).

The constant Fourier contribution uses the mass of G times a nonnegative independent-field expectation. All nonconstant errors are before the price 67. The elementary recurrence, derivative and rank costs are checked by kernel5.spectral. No condition on R is imposed on a signed integral without the subtraction above.

## Polynomial evaluation

For true f use degree 12 at x≥1780000, and for smooth f use degree 19 at x≥1930000. Write μ=1711.5 and 1830 respectively. Then U≤896μ+28000 Z. powers5.fit chooses a monic polynomial P by a three-term recurrence with rounded comparison moments, followed by rounding its coefficients. The resulting polynomial alone matters. The checker verifies positivity of all coefficients about the threshold (x_min−896μ)/28000. Therefore at x≥x_min the preceding bound times 67 and divided by P((x−896μ)/28000)² bounds the regular tail. Use the better available estimate at each x.

For true f the independent expectation is bounded by η⁵¹² times the full-grid polynomial square expectation, calculated by exact binomial convolution. For the smooth function use its definition in finish4.md. bins5.cpp computes a lower integer bin B at every centered field residue using symmetry. The grid is G₀=2²⁰. The bottom contribution g+a for y≥0 is

    d(y) + max(0,(20y−9p)/(2p)) (1024+d(y−p)−d(y)).

Round the multiplier down on the grid. In the four other squares round each of the two nonnegative summands down on the same grid before squaring. Round the total down to an integer B. The maximum error is <1+(2048+4·68·2)/G₀<2. All unsigned shifts and sums fit 64 bits, since reductions precede the 26-bit shift and the total is below 6000 G₀². The checker verifies the four rounded constants, total histogram size and |E B−1824|<1. Thus for Z₀=Σw(B−1824)/28000 the difference |Z−Z₀| is ≤3·896/28000. Use the exact histogram moment convolution for Z₀. In the independent L² norm, expanding P about Z₀ costs at most

    Σ_j (3·896/28000)^j ‖P^(j)(Z₀)/j!‖₂.

Square the sum. This step evaluates the independent comparison only. In particular the Fourier errors still use the smooth function itself.

## Ratio exceptions and Boolean faces

All endpoint masses here are charged on the actual selected leaf. Only the rank failure tests themselves pay the prospective factor 67. Two or more Boolean axes cost ≤4 binom(7,2)/Q². At one Boolean axis other than ρ₀ the 32 active paired samples are tested for affine rank two at R=64 on each pair. Except for this charged rank failure there are ≤2 exceptional finite ratios per pair, so the additional failure mass is ≤12·64·2/(Q(Q−2)). At any other ratio on that face every pair has ordinary full rank.

In the absence of high-axis Boolean choices also test four fixed projections of four groups each, partitioning the 16 groups. Full rank 32 at R=64 leaves ≤128 finite losing ratios. On the exceptional ratios of the larger G test outside these 128, charge by these four projections. The 128 ratios and the case ρ₀=0 will be charged using single pairs. It suffices to verify pair rank at a finite ratio with small joint failure.

For a pair use the first 14 of 64 samples to test rank two at R=64. On success there are at most two finite candidate roots, fixed before the other 50 samples. For any fixed finite R, any nonzero K-linear functional on a pair has atom ≤3·63/32² in one remaining sample. To see this, one of its two logical lane coefficients is nonzero, so its coefficients on all four raw basis sites of that lane are nonzero. In the single donor mask count occupied residues modulo 64. There are at most 31. The sum of adjacent positive cyclic gaps at some occupied residue is at least five, since the sums average at least 128/31. Therefore there is a window of four residues containing only this occupied residue, possibly with multiplicity two. Choose the corresponding offset as in finish4.md. Two physical inputs 64 apart feed just the two raw paired sites at this offset with determinant one or two. A physical input with nonzero raw functional slope exists. Conditional on a paired mate if needed, it varies through a progression of span ≤62. Each affected high quotient jumps at most once. On each of at most three pieces the finite-ratio functional has nonzero slope, and the average inverse progression length is ≤63/32². This proves the atom estimate uniformly. Rank failure on 50 remaining samples costs ≤50(3·63/32²)⁴⁸, by at most one increase after the first sample. rare5.rankcost charges all rank exceptions and roots with the relevant probabilities.

For ρ₀=1 only the high vectors remain. We give details because they need not be well dispersed. For one pair take the affine K-span of its 64 samples. A physical coordinate constant there has absolute centered value ≤64 on the actual pass, by packing the balanced input digits. Its total digit-square sum is ≤1025, below 1711.5. For every other coordinate, take its prime-field linear form on the span directions. The nonconstant forms admit a partition into two independent sets of size at most four. This is immediate at rank zero or two. Here is a proof at rank one.

On the stride-16 pair identify the eight positions with the coefficients of E=Fp[Y]/(Y⁸+1), using Y=X¹⁶ in images/partial.md. Inversion Y↦Y⁻¹ defines the involution star, with fixed field K. The line is Kv for some nonzero v in E. A prime vector h in the kernel of the coordinate forms satisfies

    h* v + h v* = 0,

since the standard dot product with tv is the constant term of h*tv, and the constant-term pairing on K is nondegenerate (diagonal 1,2,2,2 on the given basis). For two kernel vectors h,g this implies h* g−h g*=0. Indeed their alternating product is killed by both v and v*. Those generate the unit ideal, since the algebra is a quadratic separable algebra over K and the two factors in the split case are exchanged by star. This also follows by writing E=K+K Y⁴, where (Y⁴)²=−1 and star negates Y⁴.

Consequently on any coordinate subset S the kernel is simultaneously isotropic for every restricted skew matrix with upper diagonals a,b,c,d,c,b,a and lower entries by skew symmetry, by taking the four alternating coefficient relations. For every nonempty S of nonconstant coordinates the kernel dimension is ≤⌊|S|/2⌋. The finite elimination in mat5.py checks all subsets. A full-rank skew matrix gives the claim immediately. At odd size n a putative dimension (n+1)/2 contains the radical of every rank n−1 restriction by passing to the symplectic quotient. Accumulating those radicals for a,b,c,d∈{0,1,2}, the script verifies that the span either exceeds this dimension or contains a coordinate vector, which would be constant. Gaussian elimination is modulo the actual p.

This gives |S|≤2 rank(S). For completeness choose for each form either its first-copy or second-copy embedding into the direct sum of two dual spaces, with all choices independent. Such choices exist whenever the union of the candidate vectors for each subset has rank at least its size, as it does here. Prove by induction. If a nonempty proper subset is tight, choose there first and use induction in the quotient by its span. Otherwise choose any nonzero candidate for one index, quotient by it and use the slack for each remaining subset. The two copies yield the required partition.

## Exceptional tails and sum

For any of these retained projections each nonzero character on the indicated independent physical words has bias ≤8/Q over the remaining axes by the derivative proof. For this positive upper bound the remaining axes can be unrestricted. Indeed a nonzero form on the K-span directions gives a nonconstant K-valued polynomial inside the trace, since a constant polynomial would annihilate every direction and its K multiples. Rank conditions at the ratio use no remaining axes.

Use the true centered low-square sum with base 1711.5 per word. For a projected block with weight sum W use

    min(1, min_m [ηⁿ E_grid Dᵐ + (8/Q)(38000 W)ᵐ] / [W(x/896−1711.5)]ᵐ),

where D is the weighted sum of the centered low squares, n counts words and m ranges over even 2,…,24. Apply Jensen to the positive part power of the weighted average over blocks, then bound by the even power on each. For uniform weight blocks take weights one within each. For the high-only partition use two blocks of capacity four per pair. Constants are bounded by the base. If a block has fewer nonconstant words the grid bound can add independent centered terms by convexity; the bias and density bounds only increase. The blocks in that case are chosen on the fixed sample, before integrating the remaining axes.

The masses multiplying the resulting n=4,8,128 estimates on the principal branch are respectively 1/Q, (128+1+11)/Q, and binom(16,6)·48/Q. The 128-word blocks have 32 single and 96 double weights. On the ρ₆=0 fallback use the eight-word estimate at mass 1/Q. All these costs are apart from the already charged rank exceptions.

Finally integrate each upper tail against the nondecreasing pointwise terminal price f. Starting at x₀=1780000 with step 2000, charge f(x₁) times the first tail, then (f(xᵢ₊₁)−f(xᵢ)) times the tail at xᵢ, stopping once f reaches one. This follows by telescoping for each possible U. cert5.py gives, in units exp(−96), less than .15484 for the small-U calculation and inherited exceptions, 10⁻²⁵ for further rank exceptions, .04106 for principal exceptional tails, .17846 for regular tails, and .00503 for fallback tails. Every cost bound before taking the minimum with one scales by at most the stated geometric-price multiplier. This proves the claim.
