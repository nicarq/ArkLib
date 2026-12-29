# A reachable prefix where the conditional middle estimate fails

Fix the coefficient experiment of original/Challenge.lean. Use the stock masks, a single common setup, the digit and packing formulas of StockSource.lean and the physical pair map of columns.md. There are fully occupied native inputs, a query, a passing root proposal and a positive-mass passing prefix through L1 with all these properties.

* The sixty prescribed early rows are active and every t in [65,109) contains a complete active packet. The two-product rank tests of universal/orbits.md hold. Every T₀ product is the nonzero monomial X.
* Every prospective L2 proposal passes. The pre-mask base B in universal/spectralbase.md with zero prices for absent openings of rows 12 through 29 and the full cap for the other openings is .0391977513359375, by replay with the original tilegram.cpp and spectralbase.py.
* Conditional on this actual X₂, the joint probability of P(D′−9632)≤.00230992 and R(M′)>1441 exceeds 2⁻⁴⁶. Even the unsplit correction P((D′+M′−19264)₊) exceeds one jointly with this low bound with probability greater than 2⁻⁷⁴. Both lower estimates hold while every one of the nine individual full-count comparisons of universal/centeredlow.md passes.
* On the events used for these two lower bounds the true L3 rejection probability is at most .399, using the unconditional column table alone.

The example concerns conditional estimates. The setup and early proposals used here are very rare. This gives no failure lower bound at the scale of the unrestricted setup-averaged question. It rules out replacing that question by a pointwise bound at every reachable X₂ with just the indicated conditions. One way to remove these prefixes and a larger class directly is in fallback.md.

## Native table and root

Index each of the 2,560 big native slots by p, each with 2,048 coefficient positions i. Write δ for the big monomial X, and χ for the vector with χᵢ=1 if 4 divides i or i mod 128 is at least 64, and zero elsewhere. Define

    V(c) = 0 for c=0, −4 for 1≤c<192, −1 for 192≤c<256.

For 0≤t<60 and 0≤c<256 put v(t,c)=V(c) if (256t+c) mod 6 is 0 or 1, and zero otherwise. Set v to zero also when t belongs to {0,3} and c<30, or when t belongs to {36,39} and c<2. Write 6p=256t+c. Then c is even and

    zₚ = v(t,c) + 8v(t,c+1) ∈ {0,−9,−32,−36}.

Take the expanded rank-zero root mask m with all signs positive. Its coefficients at 32k are one for 0≤k<31 and two for 31≤k<41. Write βᵢ=χ_{i+96 mod 2048}. The integer negacyclic product mβ agrees with χ modulo two. Indeed at a fixed index modulo 32 the sequence χ has period four with even sum per period. The first 28 taps contribute zero in parity, and the last three odd taps sum to the missing value in a four-term window. The shift by 96 places that missing value at the original index. This is checked on all 2048 positions.

Set b=1{zₚ=−9}, and use the integer polynomial N=(zₚχ−b mβ)/2 at this p. Its coefficients have magnitude at most 30. For r=0,…,7 define aᵣ=⌊(r+1)N/8⌋−⌊rN/8⌋ coefficientwise, and set εᵣ=1 for r<4 and −1 for r≥4.

* The first two native blocks have polynomials δ+bβ and δ with root masks m and −m.
* On the next eight pairs of native blocks use the same polynomial δ+εᵣ aᵣ for both members. Give the first mask all plus signs, the second all minus except the first tap, then multiply both by εᵣ. Thus this pair of expanded masks sums to 2εᵣ at tap zero and zero elsewhere.
* For the remaining 503 pairs use δ and opposite masks.

All masks use rank zero and the free sign bits. Every native slot is nonzero by the finite check on each pattern, and every coefficient has magnitude at most five. Recompose every five native slots at weights 128ʲ into the coefficient table modulo q. The magnitude is below q/2, so the original native decomposition recovers the table exactly.

The sum of all root masks is zero. The integer root response at p is b mβ+2N=zₚχ, which passes. Its six radix-eight digits are v(t,c)χ, v(t,c+1)χ and four zeros. The root query is zero. The opening therefore tests the first five slots at offsets divisible by 32. Those five slots have zₚ=0, so every such reading vanishes.

Use setup value one at index 1536·2048 and zero elsewhere. There z₁₅₃₆=0, so every T₀ is δ. The root A quotient vanishes since the sum of masks is zero and the response in that slot vanishes. The B and D setup windows end by big slot 1408, and all compression outputs vanish. The consistency quotient vanishes because the opening is zero. Hence the prescribed slots and the T₀ packets give the whole nonzero X₁.

## Passage to X₂

Rows 0 through 59 have entries v(t,c)χ. For t mod 6 in {0,1,2}, rows t and t+3 coincide. On the three pairs starting at t=6,7,8 use L1 support rank zero with all plus signs on the first row and all minus except the first tap on the second. On all other pairs take opposite masks. For each c the sum of v(t,c) on those three starting rows is V(c).

The nonzero T₀ positions are exactly the slots 16768+11g for g=0,…,1023, each containing δ. For t=66,…,75 the four rows t+11r, r=0,…,3 are identical. Cancel in pairs by opposite L1 masks. Rows 65 and 109 have disjoint supports whose union is the support of row 76. Use a common mask on 65 and 109 and its opposite on 76. The two remaining rows 87 and 98 cancel. All unused masks can take rank and sign bits zero.

Thus the integer L1 response at c is 2 V(c)χ. It passes, and only its low digit is nonzero. The zero L1 point tests column zero at positions divisible by 16, all zero because V(0)=0 and δ vanishes there. All other setup windows are below big slot 1536. Hence the products, openings and suffix vanish. Stock.pack applied to χ on any 128-word cell gives the all-ones vector. The 16 cells starting at global offset 48c in X₂ are constant 2V(c), and all others vanish.

For the rank tests, every column of the native matrix depends only on the pattern (v(t,c),v(t,c+1)). Every pattern occurring anywhere also occurs on p≥256, checked by enumeration. Thus restriction to those columns is injective on the entire native span on both big signs. The early and late X₁ rows are supported on the first 256 slots. Each prescribed early row has more nonzero slots than any one of the late rows, and all late rows are nonzero. Their projections therefore remain independent on both signs, even modulo the full native span. This includes the specific comparisons using only the touching observations.

## The actual prospective mask tail

Put p=16k+i, 0≤i<16, and c₀=43k mod 64. For c₀≠0 write g=⌊3c₀/64⌋. At p the four active X₂ rows are g+3r for r=0,…,3 with coefficients constant −8,−8,−8,−2 respectively. The exceptional c₀=0 loses only the first of these. Thus every integer response has magnitude at most 31·26=806. High digits have magnitude at most three.

For the fourth row of any group, negate the selected signs and let T be their sum. At rotation i put Zᵢ equal to twice their partial sum through i minus T. That row contributes 2Zᵢ. Restrict to the first full colex cylinder (31 sites out of the first 126), to |T|≤5 and all |Zᵢ|≤5. Finally require the sum H of the rotation weights with |Zᵢ|=1 to be in [120,125].

For each possible odd T start at −T. The program fourth_mask processes the 128 taps with steps 0,−2,2, using only zero on the final two taps. Record the number of nonzero steps, current walk value and the accumulated H after the step. Keep only 31 nonzero steps and terminal value T. Each count polynomial in H is evaluated at 2¹³⁰, enough since for j≤31 the partial counts are at most binom(126,j)2ʲ<2¹²⁹. The number of successful signed masks is

    3826619356751085257186083177034128200,

out of 2¹²⁹ possible masks. Denote this success probability by a.

The other three rows contribute 8 modulo 16 at every rotation, as 93 is odd. The low square is therefore 36 for |Zᵢ|=1 and four otherwise. The packed low energy is 896+32H in [4736,4896]. On the exceptional sixteen cells at p<16 the other rows contribute zero modulo 16, and the low energy is 8064−32H in [4064,4224]. On the three simultaneous fourth-row events we obtain

    P(D′−9632) ≤ (20240·160²+960·832²)/(512·10⁹) = .00230992.

The exceptional low cells map to distinct j=3i for i<16, all of weight 60. In each of the nine parts the undoubled low sum of squares is bounded by 60·(16·752²+112·80²), which is smaller than the minimum 2687030695 of the full-count individual limits printed by centeredlow.py.

For each g=0,1,2 let M(g) be the common middle energy on all cells of that group with c₀≠0. The three variables are independent since the rows are disjoint. The following is a calculation on the original colex law, separating the row of magnitude two.

Sort the 93 selected taps of the first three rows by tap and then row, negating all their signs. The resulting signs are independent fair signs, independent of supports. Let Sₜ be their first t partial sum. At rotation i let t count those taps at or before i. The contribution to the integer response is 8(2Sₜ−S₉₃) by negacyclic wrap. For the fourth row use only that it contributes 2Zᵢ with Zᵢ odd of magnitude at most five on its favorable event.

If y(z) is the square of the radix-16 middle digit, at every such fourth mask the conditional mean given the 93 signs is at least

    Σₜ λₜ min_{k∈{±1,±3,±5}} y(8(2Sₜ−S₉₃)+2k).

Here λₜ sums the probabilities of the tap count t over i with weights 1,2,2,2 repeated. For one cylinder with n optional positions, k draws and f forced taps, the optional count at i has numerator binom(r,j) binom(n−r,k−j) at r=min(n,i+1). Translate by the forced count, sum over cylinders, then convolve three copies before dividing by 2²⁹⁴.

In reach.py each summand in the conditional mean is rounded down to an integer. For each terminal value S₉₃ modulo 32 the dynamic program tracks the positive sign count modulo 16. Its update adds the two predecessors, then shifts the score polynomial by the current rounded value. The residues determine each score because y has period 256. Keep only the terminal count matching S₉₃. Base 2⁹⁴ suffices for polynomial evaluation since every coefficient counts at most 2⁹³ walks. The resulting histograms total 2⁹³.

For h=5600 and 7800, Jensen bounds E(M(g)−h)₊ from below by the mean hinge on this rounded histogram. Divide by 14336−h to lower bound the probability of M(g)>h conditional on any favorable fourth-row mask. Multiply by a and cube for the three disjoint groups. The checker gives joint probability lower bounds above 2⁻⁴⁶ and 2⁻⁷⁴ respectively. All physical columns except j=3i+1 for 0≤i<16 receive both middle cells from those groups, for total weight 20240. Consequently on the first event

    20240·(2·5600−9632)² > 21200·1441²,

and on the second, using D′≥8800 everywhere,

    20240·(8800+2·7800−19264)² / (512·10⁹) = 1.04277492.

## Direct admission at this prefix

All T₂ products vanish, since their setup addresses end before big slot 640. Only rows 0 through 11 can have nonzero openings. On the three favorable fourth-row masks, with the binary allowance, the physical column energy is at most 42720 outside the first 96 columns and 57056 inside. This uses 9792 for low, 28672 for middle, 4032 for high and 224 for binary. The unconditional original/l3/fourier.txt table therefore gives

    1−p₃ ≤ (96 U(57056) + 416 U(42720))/512 = .3981338445625.

Run `python3 -B reach.py` here, or select `joint_response` in [replay.py](../replay.py) to include [the pre-mask price](reachprice.py). The latter runs the existing [tilegram](tilegram.md) checker with the audited root table and the generated input in a temporary directory. The algebraic implications are written mathematics with checked arithmetic.
