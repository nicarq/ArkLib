# The terminal opening with arbitrary final bits

This is the character estimate for [the terminal probability](latefree.md). It removes V₃ from the upper-tail calculation for U₅. No lower bound on L4 admission is used. This note does not bound failure of F₃ or B₃. There is no test on the request.

Use [the common suffix experiment](masklist.md) at h=5, including its notation p,K,Q, η, the 64 recombinations and the necessary extension of the linear response off passage. For this proof the law μ is the actual subprobability of reaching X₅ with F₃,B₃. We require nothing about T₄. The first 512 X₅ cells are fixed on each of these histories and are independent of the new point. For the earlier positive estimates take at most 4096 proposals before the grid multiplier. All mask comparisons below apply to the three active rows 4,5,6 only, at cost at most .7115⁻³. Run [projective.py](projective.py) after masklist.py. All extra numbers in this note are checked there.

## What a split costs

Fix a nonzero K-linear form H as in masklist. At low axis u and six remaining axes v let F(u,v) be its multilinear interpolation on the 128 combined column values. At u₀=64/65, the 64 values of 65F(u₀,·) at Boolean vertices of v are the recombinations

    Yⱼ = Σᵣ Hᵣ(P z₄[64r+j]).

A split is a representation of these values by c+g(a)h(b), with the six axes partitioned into two nonempty parts, a,b their respective Boolean coordinates, and arbitrary K-valued functions. A missing axis counts as a split. We claim

    μ[F constant] < 2⁻²⁰⁰,      μ[Y has a split] < 2⁻⁶⁸.

Here and below each statement is for a specified H. These estimates are not simultaneous assertions about all characters of a history.

For the first bound if H₂=0 use j<52 exactly as in masklist. Otherwise use ten draws, with all four prime rows in each of the first seven draws and just three specified independent prime rows in each of the last three. Ask for direct sum of these row spaces. In the notation L=binom(128,31)·2³¹, the forbidden probability per draw is bounded by the sum

    ((Q−1)/(p−1)) 9²⁴/L³ + ((p³−1)/(p−1)) 9³⁴/L³.

This follows by the projected ternary count of masklist. There are now 37 common pivots, each contributing 288 bits over j>0. List the last 8192 bits once at cost 2⁸¹⁹², handle the right edge at (5/4)³⁸⁴ and take the tenth root of the resulting upper bound before adding the forbidden probability. The grid and selection multipliers are outside the root.

For the second bound, use the smaller of the two parts as row indices in a table, in increasing order of their bit patterns. There are u=2ᵏ rows and v=64/u columns with k=1,2,3. Order the columns the same way. The exposure in increasing j respects the order in both individual indices. Fix in advance the first nonconstant row, using the last row if all are constant. Earlier rows must be constant after their first entry. In a later row, take its first value for free. Where the reference row still has its first value, the later row must keep its own first value. At the first change in the reference row take the corresponding later value for free. Subsequently the later row is determined by its affine dependence on the reference row. Whether to charge a position and the target value if charged are determined before its exposure. This works even if the announced row index is incorrect, by defining the predictions by the same rule. It gives at least

    (u−1)(v−2)

predictions. In the one-bit partition it gives either 31 forced positions in the zero half or 30 in the one half. For the other partitions at least 42 are forced, with at most 220 partition and row choices in all.

When H₂=0, keep just j<52 and lose at most twelve predictions. At each forced position use the ordered 32-way donor of combine.md on a nonzero row, for four prime pivots. When H₂≠0 use d=17 simultaneous draws as in masklist. In each of the twelve one-bit cases analyze that fixed case in all draws. For the larger partitions analyze the union as one case, allowing separate choices in different draws. For a given exposure step the draws requiring a target are a subset of the full list. Any subset of the rows of an invertible pivot matrix is independent, so can be solved using a subset of the same pivots. Targets can depend on all past samples.

* If H₁=0, list only 52·128 bits. Use the three segments of recombination row 2 with the single right-edge comparison in masklist. All draws use one fixed pivot matrix from those segments. At a top one loses three bits per pivot. On either half of any one-bit partition a given pivot is a top on at most five steps. On all steps together the upper bound is ten. Even when the prediction times differ among draws, the total loss is bounded by three times these counts times 4d.
* If H₁≠0, list 8192 bits. Use both segments, c=64,…,127 and c=128,…,191, in each active mask row, keeping only T₃ positions. At each of the six right edges decouple any crossing top as in masklist, costing at most (5/4)⁷⁶⁸. This includes the transition from the first segment to the second. Now each j sees fresh low planes and top planes depending at most on preceding steps and their own four-way choices. Use the cell for row 2 in each active mask row unless it is a top, in which case use the row 1 low cell when present. These choices give just four patterns, each defining a stacked row space as in masklist. For a fixed dual prime functional the nonzero multiplier preceding each mask is now allowed to vary among the three components. Project each onto a sign where its multiplier is nonzero. The same joint pivot count applies. Require direct sums for all four patterns. At j=4,11,18 the row 2 top in mask row 4 has no row 1 replacement. For these positions also require a direct sum on mask rows 5,6 of the all-row-2 pattern for the first seven draws. This adds at most ((Q−1)/(p−1)) 9²⁴/L² to the forbidden probability at a step. Among the 4d pivots for the full pattern one can take at least 28 in mask rows 5,6, by extending independent columns. Thus at any of the three indicated positions the loss is at most 3(4d−28) bits, including when a proper subset of targets is requested.

For clarity, in each case with per-step forbidden probability δ, if the success probability of a single draw given the record is a, simultaneous direct successes cost at least (E a−δ)₊ᵈ. The preceding upper bounds list one arbitrary suffix, fix each set of masks and sum over row choices. For a prescribed prediction count s the uncorrected factor is 2^(−20sd). The charges for tops multiply this by two to the total loss. The suffix and boundary costs are applied only once. Take the d-th root, add δ, sum the cases and apply the exterior prices. The checks in projective.split give the stated split bound. In particular the proof never requires the bit string to be independent of a T cell.

## Cancellation on the high axes

Write ψ for the nontrivial trace character of K. We use the classical [Weil bound for Kloosterman sums, Theorem 1](https://www.csun.edu/~sungjin/WeilBound-CharacterTwistedSum.pdf#page=1) with trivial multiplicative character. For nonzero a,b in K the absolute sum of ψ(az+b/z) over z≠0 is at most 2√Q. This external theorem is used in the written proof. It is not part of the Lean audit.

Assume Y has no split. On any set E of at most e excluded values of u we can write the unnormalized expectation as

    E[1_{u∉E} ψ(F)] =
        Q⁻¹ Σ_{u∉E : F(u,·) constant} ψ(F(u,0)) + error,
    |error| ≤ 2/Q^(3/2) + (10⁶+5e)/Q².

There is at most one summand since F(u₀,·) is nonconstant. Here E can depend on all the data before sampling the point. It does not depend on v.

To prove this first take E empty. Integrate any one high axis x, writing F=xA+B with A nonzero in the six other variables. This gives 1_{A=0}ψ(B). The nonconstant irreducible factors of A are multilinear, with disjoint variable sets since separate degrees add. A constant A gives zero. The union of the zero sets can be replaced by the sum with error ≤15·36/Q² by independence on disjoint variable sets and the polynomial zero bound.

For a factor g choose one of its variables y and write g=ay+b, B=Dy+J. On a≠0 its contribution is 1/Q times the average of

    ψ((aJ−bD)/a)

over the remaining five variables, with a≠0 retained inside the average. For a=b=0 the total error is at most 250/Q². Indeed a,b are coprime of degrees ≤5. If one is constant the case is immediate, including when one is zero since g is irreducible. Otherwise choose a line direction where both highest homogeneous parts are nonzero and make that direction the last variable. Their resultant is nonzero by coprimality and has degree at most 50 by the Sylvester determinant. The exceptional fibers therefore have mass ≤50/Q and each has at most five roots. The same argument justifies the graph calculation over K without a geometric irreducibility assumption.

If the rational phase is constant c, then g divides B−c by substituting y=−b/a and using primitivity. Hence g divides F−c. If g involves any high axis, specializing u=u₀ forces a split since the other factor contains x before specialization, and the two factors have disjoint variables. Even a factor becoming zero or constant gives a split. Thus g is the affine factor for a constant low slice and contributes exactly its displayed summand.

If the rational phase involves a variable outside the support of g, it is affine in that variable. Integrate this variable exactly. The exceptional vanishing numerator of its slope costs ≤10/Q inside the average. There is **at most one** factor having a nonconstant rational phase depending solely on its own variables. Indeed in this case B modulo g is a nonconstant element of the coordinate ring on the variables of g only. To see this, expand B in the outside variables, then substitute y=−b/a. Every nonconstant outside coefficient is divisible by g. If two such factors existed, reducing modulo both would equate two nonconstant elements in the separate tensor factors of their coordinate rings over K. This is impossible by extending 1 to vector space bases.

For this last possible factor choose z on which the rational phase depends. Its numerator and denominator have z-degrees at most two and one. Exclude a vanishing leading coefficient of the denominator and a vanishing nonzero two-by-two minor of their coefficient vectors padded to length three. The cost is at most 25/Q inside the average by their total degrees. Then the specialization is nonconstant. A constant denominator gives a linear or quadratic phase, whose sum has magnitude at most √Q by differencing in odd characteristic. A linear denominator gives after translation a constant plus az+b/z on the punctured line. If either coefficient vanishes, the sum has magnitude one by orthogonality or inversion. Otherwise apply the indicated Weil bound. This proves the estimate with room in 10⁶. Removing E now costs at most 5e/Q² on nonconstant slices by the derivative argument, and removes precisely the specified constant terms.

## Preparing the possible constant low slice

Call the pairs of logical lanes in rows 0,1,3 clean. Each pair consists of two K lanes and eight prime coordinates of a common final weight. At j<52 all these rows avoid the last bits. At u₀ any fixed projection of dimension n over K on these rows has affine rank n except at joint cost

    2 · 4096 η^(96·128) · 32^(−4(52−n)).

Here use n≤44 and the ordered donor and stall proof of combine.md. Group the 48 clean pairs into 24 doublets by consecutive pair indices within rows. Test all eleven-doublet projections at u₀. By the script the union of their failures costs below 2⁻¹²⁰. On success choose a nonzero affine minor of order 44 in each. Let E consist of all its possible roots in u across all the chosen minors. Thus e=44 binom(24,11). On failure set E empty and charge any possible constant slice by 1/Q. The rank tests here serve only to define the split of the integral. No event of mass 2⁻¹²⁰ is discarded directly.

Fix k≤11 clean pairs S, and any fixed nonzero outside form H′ supported off these pairs. If H′ is supported on clean rows, use the preceding estimate at dimension 2k+1. Otherwise its row 2 is nonzero. At u₀, the joint μ-mass of successful eleven-doublet tests and H′ lying in the affine span of the selected column functions (allowing a constant term) is below 2⁻¹⁰⁰. Use fifteen mask draws, list 8192 bits, and expose row 2 as in masklist with the right-edge comparison. All selected clean column functions are fixed in this exposure since the list has fixed the suffix. For each draw fit the affine coefficients of the outside values against the selected functions in increasing j. At most 2k+1 positions increase the rank of that design, the first being j=0. Even without consistency on earlier positions, use any linear relation representing a dependent row from the earlier design rows to predict its value. Thus among j>0 each draw misses at most 22 forced positions. Starting from the 4d pivots and their 1152d-bit price of masklist, deleting four equations costs at most 20 bits by retaining a subset of the pivots. The forbidden probability and final price are checked in projective.span.

On the remaining law a nonzero minor of order 2k+1 at u₀ gives at most 2k+1 candidate low slices, independently of the coefficients on S. At any such value outside E the inside form necessary for annihilating the differences of the columns is unique by the clean ranks. For H′=0 there is no such nonzero inside form. This will be used only with the choices of pairs and the outside frequencies fixed independently of the data. No union over outside forms is applied.

## The moment estimate

Let f be a real function of a prime residue with absolute Fourier sum ≤A, each coefficient ≤W in magnitude and absolute constant coefficient ≤W/8. Let Z=Σ w f/28000 over the 512 words before decomposition, and P be any real polynomial. With ind denoting independent uniform prime words, the conclusion is

    E_μ[1_{u∉E} P(Z)²] ≤ E_ind P(Z)²
      + Σₙ |[zⁿ]P²| (896A/28000)ⁿ (2⁻¹⁹⁰ + hₙ/Q).

For hₙ start a count at zero and stop it at eleven. At each of n steps increase it by one with probability 3/4−i/56 if the current count i is below eleven. With I the resulting count, take hₙ=E[(2I+1)(W/(8A))ᴵ]. We use this for W/(8A)<1/3.

Indeed the absolute Fourier coefficients in the nth power after the displayed normalization are dominated by independent hits, each picking a physical word proportionally to its weight and a frequency with mass |f̂|/A. The physical pair has common weight so its internal word choice is uniform. The clean pairs have mass 3/4, with each pair of mass at most 1/56. Select the first eleven distinct clean pairs hit, or all if fewer. Their count dominates I by successive coupling. Conditional on the pair choices, each selected pair's resulting frequency vector has atom ≤W/(8A) by considering just its first hit. At zero use the constant coefficient bound. The remaining hits are convolutions with subprobabilities. Fix all outside frequencies. The preceding rank argument bounds the possible constant contribution by the count of candidate low slices times the product of inside atom bounds divided by Q. The expression decreases in the count.

For any nontrivial fixed frequency, histories with a split and a nonconstant polynomial use the ordinary derivative bound 6/Q on the whole point. After the low exclusions this bound requires care. When the high-axis polynomial is nonconstant for some u, it is constant on at most one slice and summing first over the six high axes gives ≤6/Q even with exclusions. If it is constant on every slice the polynomial is affine nonconstant in u alone. The unrestricted expectation is then zero and exclusion costs ≤e/Q. This last case requires all Yⱼ equal, and is handled below. The ordinary nonsplit estimate was proved above. A globally constant polynomial costs its joint probability. All errors other than hₙ/Q are checked in projective.spectral. The zero frequency in the whole square contributes at most the independent expectation by nonnegativity.

For the exceptional affine-in-u case just mentioned, all the recombinations agree. The proof of the 2⁻²⁰⁰ bound at the beginning used only this necessary condition. Charge the entire event by that price, even when the polynomial itself is nonconstant.
