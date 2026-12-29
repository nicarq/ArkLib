# Earlier low digits in a middle-energy tail

Fix a request and ordinary query before the ideal setup. Work on the unnormalized [fresh path](outputlaw.md) through L1 success and a prospective L2 proposal, optionally intersected with L2 success. Use the actual paired positive RMS R of [spectralbase](spectralbase.md). The following are upper bounds on the mass of R above the threshold, in the form 2⁻ᵇ. They leave the 136-bit objective and the base test B open.

| Early + late | R threshold | b | Power | Norm sum |
|---|---:|---:|---:|---:|
| Full | 1728 | 16.62 | 6 | 3661661216 |
| 7+5 | 1669 | 14.37 | 6 | 4149157642 |
| 6+5 | 1640 | 12.79 | 6 | 4979588924 |
| 5+5 | 1545 | 9.94 | 4 | 3323847497 |
| 0+5 | 3072 | 5.57 | 4 | 35540122570 |

Each line applies for at most ten inactive native blocks. The early counts are of nonzero prescribed multipliers from t<60 at a fixed successful root. Full means 7+1{a<4} early and 5+1{1≤a≤4} late on residue a modulo eight. With the activity requirement the late counts are automatic since each t in [65,109) contains at least eleven complete packets. No hypothesis on the native rank or setup lift is used. Without an early coverage bound, intersect the event with the indicated coverage. The last line needs no coverage. If every native slot is active, the full line holds without an intersection by [orbits](orbits.md), charging the 60 root exceptions at 2⁻¹⁵⁸ each. All prices include room for total exceptional mass 2⁻¹⁵⁰, including leaf tests. Different rows give separate estimates.

For comparison the full U at 1728 in [dual](dual.md) gives about 11.06 bits at power four. The improved direct tap estimate below gives 13.95 bits on the original nine parts at power six, with no earlier low-digit comparisons and just the stated early and late product counts. Retaining four L1 low rows gives the full 16.62 bits even after splitting those nine parts into 27. At zero inactive native blocks the full norm sum is 3659809937.

The proof uses the integer extension off passage of [weighted40](weighted40.md). Run the following command from the universal directory.

    python3 -B steppedmiddle.py

All threshold checks are rational. This is a written comparison and an arithmetic checker.

## Setup comparisons

Use the [spaced groups](spacedlow.md). For every cohort split at the wrap, write p=16k+i with 0≤i<16, and group k by residue modulo three. There are 27 groups of 16w cells where w is 1, 2 or 3. In each group all chosen early and late T₁ products use distinct L2 mask rows. Exactly four other L2 rows, indexed by 0≤b<12 with 3 dividing k+64b, each read the packed low L1 response in w consecutive columns c=(k+64b)/3. The checker verifies that for each such row 48−4w raw L1 rows read the w slots from one complete or partial native packet apiece. These packets are distinct across these rows. With g=0 or 10 missing blocks allowed, take m=48−4w−g active rows.

Take the common good leaves for every used early-late pair from [orbits](orbits.md) and every used late-native pair from [blocklow](blocklow.md). Their combined exclusions cost less than 2⁻²⁹⁹⁹⁹ and any of these pairs admits comparison with independent word grids at density at most 1.001. Use only one pair at a time. No triple comparison is needed.

Take a mode modulo 256 of the middle test, with t nonzero scalar labels in total and r in a given cell. Average the prospective masks at fixed X₂. Keep the early, late and four low contributions in modulus and apply arithmetic-geometric mean separately within each list. Each summand uses one early characteristic to power e, one late to power l, and one low to power four. Drop L1 passage on this product of nonnegative terms. The low row now uses the full integer L1 response taken modulo 16 in each logical position, balanced to [−8,7]. Both T₁ products precede these L1 masks. Omit the early term if e=0.

## A finite tap majorant

In a colex cylinder with n optional positions and k draws put p=k/n, θ=2π/256. For the conditional mask characteristic φ_C at tap arguments bᵢ,

    |φ_C| ≤ ∏_{i optional} (1−p+p|cos(θ bᵢ)|).

Discard the forced positions and average signs. Expand ∏(cᵢ+(1−cᵢ)1{not selected}) with cᵢ the absolute cosine. The probability of avoiding j positions is at most (1−p)ʲ. This proves the bound.

For a power M use

    H(u)=1−a(1−cos u)+b(1−cos u)²,     a=Mp/4.

Choose b≥0 in majorant() so H(2θx)≥(1−p+p|cos(θx)|)ᴹ at all residues x. By symmetry check 0 to 64. At zero this is equality. Otherwise use an upper cosine endpoint for the right hand side and a lower one in z=2(1−cos²(θx)) for evaluating H, using 4b≤a. The checker also verifies 1−2a+4b≥0, so H is nonnegative. Its constant, first cosine and second cosine coefficients are 1−a+3b/2, a−2b and b/2. These are nonnegative and sum to one.

Thus a power of the mask characteristic is bounded by the characteristic of independent integer steps U, one for each optional tap, evaluated at 2θ bᵢ, with step characteristic H. Use U=0 at other taps. On each of the two direct grids use exactly the [dual](dual.md) argument, replacing the exponential in D_q(h) by H(2πjh/64)ʳ. Use M=e or l on the first six cylinders and price one thereafter. The packing transpose, read count t, Fourier Hölder over r labels and Minkowski over cylinders are unchanged. Write B_M(r,t,h) for this direct price per label, taking B₀=1.

## Reducing the earlier comparison to eight taps

For the low factor use Jensen over cylinders at power four. Keep the first four cylinders and charge one thereafter. Their optional indices run from zero to n−1 with n≥112 and p≥29/121. Use H at M=4 and p=29/121 on all of them. The product of 128 factors H, using one where unavailable, is bounded by the arithmetic mean of sixteen products of the factors in a single residue class modulo 16 raised to power 16. This follows by arithmetic-geometric mean and nonnegativity. Each class has eight indices and at most one missing optional tap. Thus use step characteristic H¹⁶ on its available taps. The two cases with zero or one miss have respective masses

    (16(MASS−REST)−MISSING)/(16 MASS),    MISSING/(16 MASS)

with MISSING the sum over the first four cylinders of mass times 128−n and REST the total remaining cylinder mass. Here masses are integer counts in units of 1/MASS.

A label at a given rotation reads eight packed positions in a single residue class modulo 16. All packing pairs stay within that class on the packed side. The transpose therefore uses at most eight logical digits per label, hence at most 8t in total, even if the labels are in different columns. The common sampling of a class acts on the entire earlier row.

## Keep the parity terms together

Expand the sampled product using its independent steps. For fixed steps the result is an exponential of a linear combination of the balanced logical digits d₀(Y) of the L1 integer response Y. At a raw coefficient B the Fourier coefficient at η modulo 16 has modulus ψ(B−16η), where ψ is the modulus of the 16-letter characteristic at modulus 256. The exponentials are mixed with nonnegative weights summing to one.

Keep together all pullback modes whose labels are either 0 or 8. Their sum is exactly the sampled product averaged over **independent uniform logical digits with each parity fixed to its actual value**. This is Fourier projection onto the quotient by even shifts. It is valid pointwise at every Y and needs no independence among the actual parities. This removes the binary valuation error in [bypass](bypass.md) even when many cells are active.

To price that projection, a logical digit of fixed parity has characteristic modulus bounded at argument x by

    .9937^min(dist(x,128ℤ)²,192),

checked on all residues. As in [dual](dual.md), at a packed position with pre-transpose argument 2v use the price

    .9937^(w′ min(4 dist(v,32ℤ)²,48)).

Here w′=1 for a singleton and 2 for a member of a pair. If a raw pair argument clips at exponent 192 it pays both positions. Otherwise the half-sum and half-difference of the two centered representatives are representatives of 2v modulo 64 and the sum of squares identity applies.

Each step occurs in at most t position prices. Apply read-count Hölder at exponent t. In one cell group its labels by rotation modulo 16. If j labels share a class, every one of the eight relevant packed positions uses at most those j distinct steps. At q=t or 2t take the nonnegative-spectrum K_q on ℤ/32 in parity_spectrum(). This majorizes .9937^(q min(4 dist(x,32ℤ)²,48)). For q≥11 use the function itself, checking the signs of its Fourier coefficients. For smaller q use the curve of dual with constant .9937^(48q) and a checked slope. It has nonnegative Fourier coefficients by binomial expansion.

Put

    D_q(h)=Σ_{i mod 32} K̂_q(i) H(2πih/32)^(16j).

Hölder in the probability weights K̂_q with exponent j gives the product of D_q(h)^(1/j) over present labels, using one at a missing tap. The signs of the steps do not matter by symmetry. Each label visits two singleton and six paired positions before any miss. For δ=0 or 1 misses a per-label upper is

    J(j,t,h,δ)=(max(D_t(h),D_{2t}(h))² D_{2t}(h)^(6−δ))^(1/(jt)).

This bound holds uniformly over the entire actual parity vector. Multiply it by the direct label prices B_e B_l using only the early-late grid comparison.

## The other pullback modes

For a nonbinary mode choose a column and a stride lane of highest order. Among such columns use the latest one. At fixed setup average the L1 masks in this character, keep the indicated m active raw factors in modulus, and use arithmetic-geometric mean to retain one to power m. Drop the early T₁ term at cost one. The remaining late and native factors can now use their joint grid.

For order 16 square the conditional characteristic by Cauchy in the support average before raising it to power m/2. Each squared cosine is the characteristic at modulus eight of a step 0 with probability 1/2 and ±1 with probability 1/4 each on the chosen support. At orders eight and four expand the original even power at the respective modulus.

Only a density factor **2¹⁶** is needed for the chosen lane modulo eight, including at width three. After removing the common power of two from the frequency, all later columns have even labels and only need digits modulo four. Each top radix-eight digit modulo four is uniform independent of every lower digit on the word grid. No earlier column can contain the top digit of a word with a lower digit in the chosen column, since the top comes last. In the chosen column each stride lane uses different field words from the other lanes, and at most sixteen of its letters are top digits. Replace those top digits by uniforms modulo eight at density cost at most 2¹⁶ on the nonnegative power. This makes the chosen lane uniform and independent of the remaining relevant digits. At modulus four the chosen lane is already uniform. The same latest-column choice also lowers the 2^(16w) factor in the spaced low comparison.

The reduced frequency on the chosen lane has valuation at most 127 as in [valuation](valuation.md). At modulus eight, orthogonality requires the mask sum to have valuation at least 384−127=257, in particular divisible by four. At modulus four it requires at least 256−127=129, in particular parity zero. The other lanes and columns now contribute phases of modulus one. For order eight the ordinary sum costs at most 2⁻²³⁶ before density by the twelve-mask bound of valuation, using even-power monotonicity. At order four the two-mask bound 2⁻⁹⁸ suffices.

For order sixteen let L(d) bound the probability that the sum of d=m/2 independent masks with the zero-or-sign steps above vanishes modulo four. On the Fourier side its one-mask characteristic at a uniform character is the support average of a product of values 1, 1/2, 0 with probabilities 1/4, 1/2, 1/4 at independent sites. In a cylinder with a ones and b halves among n optional sites the optional value is

    Σ_i binom(a,i) binom(b,k−i) 2^i / (2^k binom(n,k)).

Sum its d-th power with trinomial weights and multiply by ((2^d+2)/2^(d+2)) per forced position. Apply Minkowski across the first six cylinders, using one thereafter. This is lazy() in the checker. It retains the exact colex weights.

For s=1,2,4 let M_s=max_B Σ_{η multiples of s} ψ(B−16η). Absolute Fourier summation on the at most 8t digits therefore costs at most

    E(m,t)=2^16 L(m/2) M₁^(8t) + 2⁻²²⁰ M₂^(8t) + 2⁻⁹⁸ M₄^(8t).

Multiply this error by the late price only. There is one common density 1.001 across both the parity and error sums. Neither comparison holds the actual setup conditional on L1 passage.

## Moments and conclusion

Use the [centered-square expansion](dual.md) with power d, t marked labels and A=629408. For the projected term the per-label weight is B_e(r,t,h) B_l(r,t,h) J(j,t,h,δ). In one rotation class of size eight compute the scalar exponential series with this j and extract the term marked exactly j. Sum over j, raise the result to the fourth power for the four unit-weight classes, and multiply by the twelfth power with doubled degree variable for the double-weight ones. Extract the coefficient marked r for the full cell. This implements precisely the class-dependent overlap count. As in dual, the exact constant is used at r=0 and all nonconstant masses are rounded upward. For the error use B_l alone in the ordinary dual series. At each t take the smaller of the direct charge and the projected charge including the residual cylinders and the error.

Sum over t, multiply by 1.001, take the d-th root and divide by four in each group. Sum the 27 results to get U. On the common good submeasure, by the actual pairing and Minkowski as in dual,

    Pr[R>b] ≤ (U / (10600 (b²−A)))^d.

The checker allows 2⁻¹⁵⁰ in exceptional mass in every claimed comparison. The direct-only line instead uses the nine original parts and the finite tap majorant. The remaining gap concerns the actual energy tail, not just an error in transferring L1 digits. Already at power six most of the upper bound comes from terms with many marked rotations. Replacing an entire row by one representative and using read-count Hölder can still assign large mass to these terms.
