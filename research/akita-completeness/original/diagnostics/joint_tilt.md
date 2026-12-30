# A joint bound after observing low residues

Start with [the surviving ordered count M](movement.md#what-remains-to-prove) at `db1e4014f`. The sufficient estimate is E[M] ≤ 4054/2¹⁵⁰. Fix the actual earlier tape, points, earlier proposals through X₂, fresh L₂ supports and the auxiliary pairing data. On earlier failure the count is zero. Use the same pre-passage signs, without conditioning on any gate. By [Stock.response](../StockSource.lean) and [Stock.laterMask](../StockSampler.lean), for any selected vector of raw letters we have

    Y = C ε,    εₖ = 1 − 2sₖ,    s uniform on 930 bits.

C has the actual wrapped tap coefficients. On passage Y = ℓ + 16m + 256h with the original balanced digits. The three squares at position t and site i receive weight one for i divisible by four and two otherwise. They enter columns 3t, 3t+1 and 3t+2 modulo 512 [in this order](../columns.md). The offsets and all image readings stay fixed. This includes residual rank zero. For every other rank integrate over the frozen data with their actual mass.

## Five disjoint bases

Choose an r-bit label Z = As + c over the binary field. Suppose the columns contain five disjoint bases. That is, five disjoint sets of r sign indices give invertible square submatrices. The remaining columns may be arbitrary. The rows need not be individual letters. In particular, Y modulo four determines a bit per letter, since Y ≡ C1 − 2Cs modulo four. The resulting bits are observations of the low digits.

**Claim.** Z is uniform, and on every fiber, for every real vector u,

    E[exp(⟨u,ε⟩) | Z = z] ≤ exp(‖u‖²/2).                       (A)

Consequently, any real projection of Y has the usual upper exponential bound with the **same** quadratic form CCᵀ, even if the projection is chosen based on the observed label. There is no reciprocal probability penalty for this conditioning. It does not assert independence or allow the passing filter inside the conditional law. A smaller set of label rows is enough when ranks drop. At r = 0 the statement is the unconditional sign comparison.

**Proof.** One basis proves uniformity by fixing all other bits. For a given z, expand 2ʳ times the label indicator as the sum over all binary y of

    (−1)^⟨y,z+c⟩ ∏ₖ εₖ^⟨y,Aₖ⟩.

Summing the two characters of each bit gives this identity directly. Multiply by exp(⟨u,ε⟩−‖u‖²/2) and average over fair signs. In absolute value each term is a product of factors

    f(v,0) = cosh(v) exp(−v²/2),    f(v,1) = |sinh(v)| exp(−v²/2).

For every real v, f(v,0)⁵ + f(v,1)⁵ ≤ 1. Indeed for v ≥ 0 put t = tanh(v). Differentiation gives v ≥ t + t³/3 + t⁵/5 because the derivative of the difference is t⁶. The following identity yields t + t⁴ ≤ v(1+t⁵).

    (t+t³/3+t⁵/5)(1+t⁵) − (t+t⁴)
      = t³((t−1/2)²(t+1) + (t−5/8)²/5 + 1/192) + t⁸/3 + t¹⁰/5.

Thus the derivative of (cosh(v)⁵+sinh(v)⁵) exp(−5v²/2) is nonpositive. Its value at zero is one. Symmetry gives the absolute-value version.

Every factor outside the five bases is at most one. For each y bound the product of the five remaining block products by the average of their fifth powers. On each block y runs through all bit strings exactly once. The sum of its fifth powers is the product of the per-coordinate two-term sums, at most one. This proves (A).

Four bases do not suffice for (A) in general. Fix the parity of four signs to be even. At equal positive v the left side is cosh(v)⁴+sinh(v)⁴. Its fourth order coefficient is 8/3, exceeding the coefficient 2 of exp(2v²). This concerns the sufficient basis count alone.

## Formal scope

[JointTilt.lean](JointTilt.lean) verifies `fifth_moment`, `five_blocks` and `tilted_atoms`. The last result takes a character expansion with coefficients bounded in absolute value by one, with each read map a permutation on the bit cube. Its conclusion is the normalized exponential sum bound. It covers exactly the five blocks. The identification of the label indicator and deletion of the remaining factors in the absolute sum are the written steps above. No premise giving the desired exponential bound is used. The development is private and independent of the stock comparison build.

## Charging the actual three digits together

Use the five-block label test to pay for large raw responses jointly with low digit classes. For nonnegative site weights W written as a diagonal matrix, take a scale S > 0 with

    D = I − W^(1/2) CCᵀ W^(1/2)/S positive definite.

Condition on any observed label. For Q = Yᵀ W Y,

    E[exp(Q/(2S)) | Z=z] ≤ det(D)^(−1/2).                       (B)

To verify this, average exp(⟨g,W^(1/2)Y⟩/√S) over an independent vector of standard real normals. Completing the square gives the left integrand. Average first over the signs and apply (A) with u = Cᵀ W^(1/2)g/√S. Integrating the resulting quadratic exponential in an orthonormal eigenbasis gives the determinant. Nothing requires C to have full rank. W can instead be any positive semidefinite matrix. In particular the full matrix bound keeps correlations between sites.

Let d be the number of labels equal to one, and n = binom(r,d). Fixing d determines a set of exactly n labels. For each d we can choose S before reading any other information. If p/q is a positive lower bound on det(D), put

    b = 372 − 2r + ceil(log₂(n²q/p)),    Qd = 694 S b / 1000.

The integer b is nonnegative since r ≤ 186. By (B) and 0.694 > log 2, the probability of this d **and** Q > Qd is at most

    (n/2ʳ) sqrt(q/p) exp(−0.694 b/2) ≤ 2⁻¹⁸⁶.

Only when Q is integer-valued may we replace Qd by its floor. This holds for the integer diagonal weights used below. For real weights retain the real threshold. One may minimize the bound over any certified scales, with no union over scales. The scale minimizing Qd depends only on d and the pre-sign data. Use at most 187 slots for d = 0,…,r. For example in the [existing budget](movement.md#pricing-nearly-maximal-lows-without-a-rank-assumption) keep 30400 common tests, 2180 stopped schedules per ordered edge, the previous weighted test and this new family per edge. Their total is 32768. Delete violations on the corresponding charged edges. Equivalently fix this allocation when forming M. No earlier core argument is applied to the deleted set. There is no assumption that an arbitrary formerly defined M has the same distribution after this choice.

This discharges the contribution above these joint caps within the two earlier units. The remaining claim is still **E[M] ≤ 4054/2¹⁵⁰** on the earlier good submeasure with these tests selected. This is a sufficient condition for the original E[K] bound. All unreached or gated-out charges stay zero. No change is made to the shared setup, coverage, q₀, either price test, graph, first-passing weights, (33) or the later histories.

## Integer check on two earlier folds

Run `python3 -B diagnostics/joint_tilt.py` from original with NumPy and the C++ replay toolchain. [The driver](joint_tilt.py) regenerates the same earlier folds and fresh supports as [the preceding experiments](movement.md). Its 512 letters belong to positions 0, 512, 171 and 683 in that order. They send their low digits to columns 0 and 1, middle digits to 1 and 2, and high digits to 2 and 3.

On the first replay choose the first 183 even letters of weight two. Record the bit distinguishing residue 2 from residue 0 modulo four. Group the 930 sign indices by index modulo five. All five ranks equal 183, so take any basis inside each group. At 184 one group has rank 183. At 186 three have rank 185. No optimality over other choices is claimed. On the dense replay the even rows have total rank 65. The experiment takes r = 0 there as a fallback.

To certify the determinant with weights one and two, start with A = diag(S/wᵢ)−CCᵀ. The determinant of D is det(A) divided by the product of S/wᵢ. Multiply A by floor(2³¹/S) before elimination, including that factor in each denominator. At a positive pivot t, with next column v and remaining block B of size k, replace B by

    B − floor(vvᵀ/t) − kI.

The rounded block is below the Schur complement in positive semidefinite order. The entrywise fractional remainder is symmetric with absolute row sums at most k. Thus positive pivots to the end prove positive definiteness by backwards induction, and their product is a determinant lower bound by monotonicity on positive definite matrices. The checker rejects nonpositive pivots. All entries are checked within 2³¹ before each update, so signed 64-bit products and subtractions suffice. Large determinant products use arbitrary precision integers. Small exact two-by-two tests include singular and indefinite cases. The tests also enumerate all 1024 assignments for a two-label example with five bases.

For a positive integer a and residue j modulo four, maximize

    Fⱼ(a) = a (ℓ² + m² + h²) − Y²

over passing integers of that residue. For unobserved bits take the larger maximum compatible with parity. On the 183 selected sites, d of the weights two pay F₂ and the rest pay F₀. Thus the total weighted three-digit energy is at most the floor of (Qd + ∑ wᵢFᵢ)/a, outside the paid set. Minimize this pointwise over the listed a. This sum spans **four** physical columns. It is not the energy of an ordered pair.

| First replay test | Raw cap | Three-digit cap |
|---|---:|---:|
| Ignore labels | 82838616 | 110621 |
| d = 0 | 28315200 | 109276 |
| d = 4 | 39308160 | 109327 |
| d = 45 | 72092720 | 107849 |
| d = 91 | 81750424 | 105496 |
| d = 183 | 28315200 | 99024 |

The maximum three-digit cap over all 184 cases is 109336 at d = 2. The dense fallback gives 118657. These are upper certificates on the fixed earlier data, not estimates of their prior frequency. The reduction from 110621 to 109336 alone cannot prove the price or the graph bound.

## Where the missing dependence matters

On the same first replay, write Lⱼ for the actual two-cell low energy in column j. Consider two relaxations that keep **the joint distribution of all low letters** and the actual earlier offsets. They do not evaluate M. They ask whether site information is sufficient for a uniform conditional estimate of the direct-price miss and the minimum graph charge, before the other gates and prior weights.

Both examples use the following deterministic calculation. Suppose every middle digit is −8 and every raw letter is in range. Then Rⱼ ≥ 28672 + Lⱼ since each column receives two middle cells of combined weight 448. If Lᵢ ≥ 4000, row i hits all 511 other columns since 32672+28672 > 58302. At x = 1167 the sum of the 22 smallest differences between full and zero argument prices exceeds the remaining room at zero argument on this tape. Thus at most 21 columns, including i, may be omitted. This forces at least 491 enabled hits in row i by [the exact row comparison](band_rows.md). Feasibility is determined by the offsets alone and is checked for all 1168 arguments.

If at least 67 columns have Lⱼ ≥ 4000, the price with base 28672 everywhere plus the 67 smallest price jumps from adding 4000 is 499557200917 > 499200000000. The minimum ordered count is at least 67·491 = 32897. The checker verifies the inequalities with the original direct tables. On the true sign law before passage the singleton low residues are uniform on the parity classes by [the three-tap test](movement.md#when-a-low-statistic-can-first-change). Hence 0 ≤ Lⱼ ≤ 28672 and E Lⱼ ≥ 448·21 = 9408. For N the number of columns at or above 4000,

    E N ≥ 512 (9408−3999)/(28672−3999),
    Pr(N ≥ 67) ≥ (E N−66)/(512−66) > 1/10.

These two bounds need no independence of the columns.

### Diagonal raw costs

Given the true lows, use Y′ = ℓ+128 at every site. This gives middle −8 and high 1. The smallest raw variance Vᵢ = ∑ₖ Cᵢₖ² across all 131072 sites is 21280. Every synthetic square is at most 135² < 21280. Hence for every nonnegative diagonal W, Q′ ≤ tr(WCCᵀ). This clears **every** raw upper cap above derived from (B) at the root with these raw coordinates and diagonal W, including caps depending on the selected labels. Indeed −S log det(D) ≥ tr(WCCᵀ) by −log(1−x) ≥ x, and 372−2r ≥ 0. For integer diagonal weights, rounding down does not exclude an integer Q′ below the real cap. The example does not address nondiagonal costs or bounds conditional on a later sign prefix.

At the one sign assignment in the replay the genuine price is 75208853047. Substitution gives 2096497245441 and a minimum count of 251462. These large values occur only in the relaxation.

### Even exact one-site distributions leave a gap

Now preserve the true law of the **whole signed triple at each site** as well as the entire low vector. The construction is different from the diagonal example. No simultaneous claim about its raw caps is needed.

At one site let G mean that the middle digit is −8 and the raw integer lies in [−2184,1911]. Every possible low letter ℓ satisfies

    Pr(G | ℓ) > 1/20.                                               (C)

For proof, on the fixed parity class modulo 256 use the 128 cyclic characters. For h from 1 to 64 let Dₕ be the sum over signs of the squared distances of hCᵢₖ to 128ℤ. The modulus of the characteristic function is bounded by

    ∏ₖ |cos(πhCᵢₖ/128)| ≤ exp(−π²Dₕ/(2·128²)).

The scalar bound follows by integrating tan x ≥ x on [0,π/2), with zero at the endpoint. The exact tap histograms give D₁ ≥ 21280 and Dₕ ≥ 85120 for 2 ≤ h ≤ 64 at every site. The other frequencies are reflections. Thus the total modulus of nonconstant coefficients is below 2 exp(−5) + 126 exp(−20) < 3/100 using π > 3 and exp(5) > 100. By finite Fourier inversion the probability of the residue 128+ℓ modulo 256 is above 97/12800. This residue has low ℓ and middle −8. Since Vᵢ ≤ 32586, the fair-sign exponential bound on |Y| ≥ 1912 is at most 2 exp(−1912²/(2Vᵢ)) < 2/2⁵⁰. Subtract this and divide by the exact low probability 1/8 to prove (C).

Draw the low vector with its actual joint law. Independently use one common Bernoulli variable with success probability 1/20. At site i let P be its true single-site raw law conditional on its own low and let H = P conditioned further on G. On success draw from H. Otherwise draw from (20P−H)/19. These are probability distributions by (C). Use independent draws across sites given the vector and the Bernoulli variable. Both laws preserve the specified low. Mixing gives exactly P, so the unconditional law of each complete signed triple is correct. On success all middle digits are −8 and all raw letters are in range. The simultaneous price and count event above therefore has probability **greater than 1/200** in this comparison.

### Scope of the obstruction

The two examples discard the equation Y = C ε across sites. That is a real restriction even before passage. On this tape [the signed low-energy equations](sign_energy.md) have rank 929 with the all-ones direction in their kernel, and an odd raw row supplies the missing bit via the low residue modulo four. Thus the full set of lows already fixes the sign assignment here. Even at the replayed sign assignment the first substitution differs from the true price, and the second construction admits different middle values for a fixed low vector. At lower ranks the fiber can be larger and must be retained with its actual weight.

This proves a limitation of inferring the joint bill from those statistics. It gives no lower bound on the stock bill or exhaustion. In particular the earlier tape and supports are fixed, the rest of D has not been established, and the first proposal on the true replay is not assigned the synthetic price. A sufficient next estimate must either integrate away the expensive earlier data or use additional shared-sign constraints. A natural use of (A) is a projection chosen after the low labels, involving several positions simultaneously. A separate scalar upper cap at every site cannot replace that calculation.

## A joint projection that excludes two synchronized choices

One can strengthen the comparison and then exclude part of it using the actual shared signs. In the construction of (C), assign probability 1/64 each to the following two **common** outcomes. Every site takes ℓ+128 in the first and ℓ−128 in the second. Both have middle −8, and the high digits are respectively 1 and 0. Both clear the diagonal raw caps since 136² < 21280. These outcomes can be included within the common 1/20 event while retaining the same true one-site laws.

Here are the quantitative details. For either y = ℓ±128, the true conditional atom at y given its own low has mass above 1/64. Use Fourier inversion modulo 1024 on the parity class of size 512, with squared distances now to 512ℤ. In the expression for 512 times the residue mass, the constant term is one. The two frequency-one terms together contribute at least 2·(3/8)·(5/8). Indeed the product of cosines is at least 1−π²Vᵢ/(2·512²) > 3/8 and the phase cosine is above 5/8 since |y| ≤ 136. Use π² < 10 and cos x ≥ 1−x²/2. For frequency two the phase is within π·16/512 of a cosine zero, so the loss for those terms is at most 2/10.

The checked minima of the squared distances summed over taps at frequencies 3,4,5 are 191520, 340480, 532000, and at frequencies 6 through 256 they are at least 766080. Thus the total remaining loss is below 2/20 + 2/100 + 2/20³ + 502/20⁴ by exp(3) > 20 and exp(5) > 100. Divide by 512 and subtract 2/20⁴ for other lifts. Their magnitudes are at least 888 and 888² > 24·32586. The result is greater than 1/512. Dividing by the low probability proves the atom bound.

Remove the two submasses of size 1/64 from each conditional P. In the remainder, reserve a further 1/20−2/64 from G, available by (C), by scaling down its remaining mass on G proportionally. Use the same four branch probabilities everywhere and draw from the normalized remainders. This preserves the proof with probability above 1/200. The two synchronized branches alone give probability above 1/320 for the simultaneous price and count event. They cannot occur in the original law, as the following check shows.

### Shared sign constraints

Use all 131072 rows of the actual matrix C. For any vector a fixed before signs the following bound holds with zero payment, at every rank.

    |aᵀ(ℓ + 16m + 256h)| ≤ ‖Cᵀa‖₁.                               (D)

For a equal to the all-ones vector the right side on the first replay is 32709718, larger than 136·131072. To reduce this allowance, compute b = Cᵀ1 and give site i weight one if (Cb)ᵢ ≤ 8000000 and zero otherwise. This drops the sites contributing most to the squared norm of the original projection. The cutoff was chosen by comparing fixed thresholds on the earlier data only.

The resulting 43875 sites give ‖Cᵀa‖₁ = 2677294, strictly below 120·43875. On either synchronized branch every chosen letter has the same sign and magnitude at least 120. So (D) excludes both. This is a comparison of constraints, not a new payment for an already impossible event. It does not exclude all possible joint middle-digit excursions.

### Less extreme projections

Use (A) with u a scalar multiple of Cᵀa. For V = ‖Cᵀa‖² > 0, the usual two-sided exponential argument gives

    Pr(|aᵀY| ≥ t | Z=z) ≤ 2 exp(−t²/(2V)),    t ≥ 0.

The private Lean lemma `projection_tail` proves this inequality for a finite weighted sum under the exponential hypothesis and positive V. At V = 0 the projection is identically zero. For each label with d ones we can choose a different vector a. Remove hits satisfying this tail test at a positive threshold with

    1000 t² ≥ 2·694 V (187−r+ceil(log₂ binom(r,d))).

After multiplying by the mass binom(r,d)/2ʳ this costs at most 2⁻¹⁸⁶ per d. The bound uses one chosen vector for each exact label, with no maximization after seeing the other signs. For example at the above 43875 sites, V = 10908773206. Taking t to be an integer multiple of the number of sites, the least positive multipliers from this test at d = 0, 1, 4, 45, 91 and 183 are respectively 6, 10, 16, 35, 38 and 6.

For **both** new families reserve 187 slots each per edge, including the rank-zero fallback. Use 1993 stopped schedules per edge in place of 2180, leaving the 30400 common and one weighted-residue allowance. The total stays 32768. This discharges detected joint signed movements as well as the quadratic costs. The estimate for the remaining M still has to handle cancellation, untested directions, and the earlier masses jointly with all gates. These arguments supply no uniform low-rank success probability.
