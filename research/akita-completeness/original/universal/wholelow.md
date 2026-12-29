# All unaffected low digits of Z₁ together

Use the actual [fold](../StockFold.lean) and [colex law](../StockSampler.lean) on a request fixed before setup. Fix the returned root proposal. The following is a written comparison with [integer and rational checks](wholelow.py). No rank of the fixed T₁ multipliers F is assumed.

* Under the [weak lift](suffix.md), after the earlier B₀ comparison and T₀ grid extension, the low Z₁ digits of **all 244 columns outside [129,141)** admit a simultaneous upper comparison by independent uniform letters in [−8,7]. This covers 499,712 letters before packing into 3,904 cells in X₂. It also works under [the damaged lift](damaged.md). With the stronger joint surjectivity of T₀ and the attainable full upper coordinates on the tail, use all 256 columns.
* The new factor is at most 1.001 on each retained L1 proposal. The new exceptional mass under a fresh L1 proposal is below 2⁻³⁴³ for the weak or strong lift, 2⁻²⁷⁷ for the damaged lift. Charge the earlier errors, grid extension and stopped L1 factor separately, as in [center](../terminal/center.md). The upper comparison holds retaining the L1 masks and points, the setup prefix of 640 big slots, D₀, substituted B₀ and any designated exceptional T₀ blocks of the damaged comparison. It does **not** retain the other planes, O₁, all T₀, or the upper quotient that may depend on T₀. On the strong lift the last quotient can be held too.
* A local version needs **no root lift**. For any set of c in [0,128), consider only T₀ blocks meeting those response columns in X₁. On their joint linear image suppose some of these blocks are free independently of the others, left fixed. In every c require at least 24 of the raw slots entirely in the free blocks. Then on these columns the same density holds at additional L1 mask cost below 2⁻¹⁴². One may keep the other blocks in this image, the points, root and L1 proposals. There is no B₀ cost in this case. Use the field extension factor η to the number of free field words, η=2³²/q. This applies in particular to a fully onto T₀ with arbitrary placement, even when its restriction to the far tail has rank zero.

All statements use unnormalized measures. To use a uniform upper bound on an exponential integral, first price the additional mask exception on the original bounded event. Replace the selected L1 proposal by a fresh one by [the stopping estimate](../../carry/argument.md). On passing paths extend the low balanced digits by reducing the integer response modulo 16 on all proposals. Remove the passing indicator before using the grid. The comparison applies only after disposing of every other indicator or factor reading the varied data. It gives neither a simultaneous comparison of all three digit planes nor a uniformity claim on a selected nonce.

A second proof with different conditioning is [lowgrid](../terminal/lowgrid.md). That argument gives a tighter density for the weak lift. Here the smaller mask exception and the extension to fewer contributing slots use the distribution of the actual supports. Both arguments are marginal.

## Raw blocks and a character calculation on an entire word

In X₁ the raw strip is [16768,28032) in slots of length 2048. In each response column c exactly 44 rows b belong to this strip, and twelve of them have starting plane at most two. The starting plane in slot 256b+c is

    p = 8(256b+c−16768) mod 11.

A slot consists of eight planes of 256 words. The damaged test can remove at most the six touched rows and row 65 at each c. In the local version the other X₁ entries in the chosen columns belong entirely to the root response and its opening, independent of setup. In the lifted versions use the initial observations and independent B₀ substitution as in [response](response.md). The dependent quotient affects only the omitted columns. The designated free blocks can now be extended to independent centered 32-bit words at their ordinary field density. The nonraw contributions to the selected columns are fixed shifts for the calculation below.

Let ζ=exp(2πi/16). In one centered word its ten lower radix-eight digits are independent on −4,…,3. Given them the top is uniform on −2,…,1 translated by the indicator that the lower block is negative. For arbitrary frequencies y₀,…,y₁₀ modulo 16 the absolute characteristic of this whole word is bounded by

    T(y₁₀) Π_{j=0}^9 G(yⱼ),
    1000 G(0,…,8) = (1000,700,640,310,250,190,260,180,250),
    1000 T(0,…,8) = (1000,970,840,650,590,590,590,590,590).

Extend both functions by evenness. The top may lie in a different slot. For a prefix of the lower digits write B for the mean character and C for its expectation with the negative indicator, minus 4B/7. Initially B=1,C=−4/7. Adding a new highest digit at frequency y gives

    f = Σ_{t=−4}^3 ζ^(ty)/8,     g = Σ_{t=−4}^{−1} ζ^(ty)/8 + 1/14,
    B′ = f B,                    C′ = C/8 + (g−4f/7)B.

The new sign when the digit is zero explains the C/8 term. The checks in taps verify |f|≤G(y), with an additional factor .924 at any nonzero y, and |g−4f/7|+(3/5)/8≤(3/5)G(y). Thus |B| and |C|/(3/5) are bounded by the product over the prefix. When any frequency is nonzero the bound on |B| has the additional factor .924. When all nine frequencies are zero, |C| is (4/7)/8⁹ by the recursion.

For the tenth low digit use instead, with u=ζ^h−1 at top frequency h and v=|f+ug|,

    |Σ_{t=0}^3 ζ^(th)/4| max(v+(3/5)|u|/8¹⁰, .924v+(3/5)|u|/8) ≤ G(y)T(h).

This follows by enumerating the 256 pairs with the outward cosine bounds of [certificate.py](../l3/certificate.py), using the exact value one for y=h=0. Indeed B′+u(C′+4B′/7)=(f+ug)B+u C/8. This proves the whole-word assertion without conditioning on the top digit.

## One set of 128 frequencies

After multiplying these envelopes over words, their product factors over columns and residues modulo sixteen within a column. The true characteristic need not factor. In one such residue write λ∈(ℤ/16)¹²⁸ for the response character. Its pullback in row b is y_b=C_bᵀλ, where C_b is negacyclic convolution by the L1 mask of row b at stride sixteen. It is invertible modulo sixteen since its binary reduction is a unit in the ring with modulus (X+1)¹²⁸. A coordinate e in the row has plane (p+⌊e/16⌋) mod 11. Each usable row has at least 112 cyclically consecutive coordinates away from the top. Use k=24,37 or 44 of the available rows. Select such an interval in each row in advance, using G on this interval and T elsewhere, since T≥G.

For λ≠0 let v be its minimum 2-adic valuation, 0≤v≤3, and β=λ/2ᵛ mod 2. Put z_b=C_bᵀβ mod 2. Over all lifts of these v,β each map y_b is a bijection to all lifts of v,z_b. Sum the product of the envelopes over lifts using Hölder with k equal powers. For F=G,T the two local sums for zero and one bits are

    a_F=Σ_{j≡0 mod 2^(v+1)} F(j)ᵏ,    b_F=Σ_{j≡2^v mod 2^(v+1)} F(j)ᵏ.

Here j ranges over sixteen residues. At k=24 the checker verifies a_G¹¹² a_T¹⁶ <2, b_G≤.721²⁴ and b_T≤1. This gives the corresponding inequalities at every k≥24 by monotonicity of counting-measure norms. Since each a_F≥1, dividing by the a_F at one bits is unnecessary. After taking the k-th roots and multiplying over rows, the sum for v,β is bounded by

    2 Π_b x^wt(z_b on 112),    x=.721.

This is a function solely of the L1 masks, so the independent prospective masks can now be averaged. No independence across c or residues is needed.

## Cyclic support images

For β≠0 let d be the binary rank of convolution by β in the length-128 cyclic ring, equivalently 128 minus the multiplicity of X+1. There are exactly 2^(d−1) such β. The vector z_b is the product of β with the binary support reflected around zero. Its image space is the cyclic ideal of dimension d. Every projection on d consecutive coordinates is bijective on that space. Indeed (X+1)ᵈ annihilates its elements, and both end coefficients of the recurrence are one. Every realized z_b is nonzero by odd support.

For fixed β every atom of z_b has probability at most cap(d) in the script. To prove this, count weight-31 vectors in an affine coset of the kernel of dimension u=128−d and divide by 2⁹⁸. Reflection permutes a whole weight shell and the colex restriction can only decrease this count. Here are the two estimates used in the minimum.

* Choose u coordinates giving an injective projection of the kernel. Every cyclic shift also works by shift invariance. For the uniform distribution on the coset's weight-31 vectors, the log₂ count is bounded by the sum of the binary entropies of the marginals of each projection, by injectivity and subadditivity. Average over all shifts and use concavity. The result is at most u H₂(31/128) < .8u for u>0, as checked by integer powers. At u=0 the count is at most one.
* For a power of two r≤128, first reduce the support polynomial modulo (X+1)ʳ=Xʳ+1. This gives the parities of r disjoint sets of size 128/r. The specified product with β fixes the residue modulo (X+1)ᵈ, allowing at most 2^max(0,r−d) parity patterns. For one pattern with h ones the number of supports is the coefficient of degree 31 in the product of h odd parts and r−h even parts of (1+z)^(128/r). The function parity checks all possible odd h.

Write W for the count of ones in any L consecutive positions of z_b and take x=.845 or .732. To bound E x^W use t disjoint consecutive pieces each of length n≤d, allowing lengths differing by one, and discard leftover positions. Use Hölder with t equal powers. On a piece of length n the probability of i ones is at most

    cap(d) · 2^(d−n) · binom(n,i).

Indeed every prescribed substring has that many possible completions before the atom factor, by the projection onto d positions. For n=d omit i=0. Fill the capacities starting with the smallest allowed i until mass one is spent. This maximizes the bound on E x^(ti). The functions block and power check the lengths, use upward rounding to units of 2⁻¹⁴² and take an upper t-th root by integer comparison. Denote the result by U(d,L,x).

There is a second estimate for L=112. Write W for its count of ones. Take all 128 cyclic windows of length d, letting Wᵢ count ones in the intersection with these 112 coordinates. Then Σᵢ Wᵢ=dW. Hölder bounds E x^W by the geometric mean of the 128 values E (x^(128/d))^Wᵢ. Even for a disconnected intersection of size n, its coordinates are inside a consecutive set of length d. Thus the same block calculation works with tilt x^(128/d), rounded upward first. Use the smaller of the two upper bounds, U_d. This is windows in the checker.

## Saving a rank factor

Let β vary over all binary vectors of rank d. For any row b and any fixed mask the map β↦z_b permutes this set. Pick r≤k rows. With u=min(d,112), Hölder on the sum over β gives

    Σ_β Π_{r rows} x^wt(z_b on 112) ≤ min(2^(d−1), 2^(d−u)(1+xʳ)^u).

Indeed for each r-th power use just the first u of the 112 consecutive sites. In the whole ideal there are exactly 2^(d−u) completions for each pattern. This applies at every mask realization, and the formula also holds at r=0 by the first entry of the minimum. First average the other k−r masks at fixed β, using U_d on each. Thus the expected sum of all nonzero character envelopes for one column and residue is bounded by

    Σ_{d=1}^{128} 8 min_{0≤r≤13} [ U_d^(k−r) min(2^(d−1),2^(d−u)(1+xʳ)^u) ].

The factor includes four valuations and two for the lifts. For k=24,37,44 this sum is below 2⁻ⁿ with n=166,301,367 respectively. Sum over at most 256·16 residue groups. Reject mask tuples where this sum of actual nonzero envelope masses exceeds 1/2000. Markov gives probability below 2^(24−n). On every retained tuple the sum of the envelopes of all joint characters including zero is at most exp(1/2000)<1.001 by multiplying the single-group sums. Fourier inversion proves the asserted upper density. No auxiliary choice in this argument changes the prover.
