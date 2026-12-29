# Rank one with no sparse-block assumption

Consider a nonzero native block of 2,560 large ring elements repeated identically at all 1,024 indices. The 512 packets within that block can initially be arbitrary. Fix the whole input and **any** ordinary query before setup. This is a family of legal requests in [the coefficient experiment](../Challenge.lean). All stages use the original tape. Write D=2048 and R=F_q[X]/(Xᴰ+1), q=2³²−99. A large slot contains D field words.

The root matrix has rank one over **each** factor. Indeed, Xᴰ+1 splits as X¹⁰²⁴±i for i²=−1, each irreducible since q has order 1024 modulo 4096. A nonzero native slot is a unit. Vanishing on either sign would give a²+b²=0 modulo q for every corresponding pair of coefficients, hence a=b=0 by the native bound 64. The common T₀ product t is therefore uniform on R. Fix the selected root mask on any passing root path. This does not change t's law, since the root response depends only on the request and root masks.

Here are three local results. The first two refer to all 43 interior rows, the third to a group of columns. Each exception is a joint probability under the unchanged process. The numbers and indices are checked by [repeated.py](repeated.py).

* Outside probability 2⁻³⁰⁶⁷, the eleven different shifts of the T₁ interior have conditional scalar rank **at least 18,433** on the finer observation below. Only eleven products feed all 43 positions, so the full-row rank hypothesis of the constructed family fails deterministically.
* With the matching-slot condition below these eleven products are **jointly uniform** given that observation. It holds in particular when all 512 packets are identical, including dense packets with every native column occupied.
* For identical nonzero packets, at each aligned group of 64 consecutive L₂ columns all five or six touched T₁ products of index ≥65 are jointly uniform even retaining the touched lower-index products. The joint exception over the eight possible patterns is below 2⁻¹⁶³⁷. Each pattern uses its own conditioning. A stronger simultaneous two-column statement is given at the end under additional hypotheses.

These laws preserve the actual X₁, hence all L₁ decisions, Z₁, E₁ and the consistency quotient. They do **not** preserve arbitrary later products, in particular the other X₂ suffix readings. They do not establish the L3 or L4 exceptional bounds.

## The eleven phases

In [Stock.foldParts](../StockFold.lean), Z₀ and E₀ occupy 16,768 large cells, followed by 11,264 cells of T₀. Its repeated packet of digits is obtained by taking the eight successive 256-word chunks of t, expanding each into eleven signed radix-8 planes, and concatenating in that order. Regroup into eleven large slots d₀,…,d₁₀ of R. This is the same packet at every native block. Row 65 of X₁ starts the packet at local slot 128, rows 66 through 108 are completely inside it, and row 109 ends it at local slot 128.

Let Vᵣ be the sum of Uⱼ over 0≤j<256 with j≡r modulo 11. For an interior row b the T₁ product is

    Yₐ = Σᵣ d₍ₐ₊ᵣ₎ mod ₁₁ Vᵣ,     a = (256b−16768) mod 11.

There are ten multiplicities of four and one of three. The eleven by eleven matrix C(d) in this formula is a cyclic convolution up to reversal. On either factor it is invertible if Σ dₐ ωᵃ ≠ 0 for every eleventh root of unity ω in a splitting field.

To check this, fix a sign and ω. The order of q modulo 11 is five, coprime to 1024. Therefore, over F_{q⁵} the chosen value of X still has degree 1024. In each of the 256-word chunks g of t for which (11g mod 8)<4, vary the lowest digit of every word. The 1,024 coefficients multiplying these digits in the displayed Fourier sum are X⁰,…,X¹⁰²³ in some order, each scaled by a nonzero power of ω. They are linearly independent over F_{q⁵}. Keep all remaining digits fixed. The equation has at most one possible tuple of these low digits.

For a uniform word let h=(q−1)/2. Its signed representative is in [−h,h]. The digits above its low digit are determined by ⌊(x+4)/8⌋, with at most B=⌊(h+4)/8⌋−⌊(−h+4)/8⌋+1 possibilities. Count the choices of all higher digits **before** normalizing, with no conditional uniformity assumption on an incomplete interval. The total loss over the two signs and eleven roots is at most 22(B/q)¹⁰²⁴ < 2⁻³⁰⁶⁷.

## Preserving the whole first witness

Record U on [0,32), and the eleven sums Wᵣ with residues modulo 11 over [0,1408). Also record t and the 2,047 nontrivial coefficients of the upper product of U with Z₀ before digit decomposition. These are linear observations once the root mask and query are fixed. They determine X₁.

Indeed each root B₀ slice reads 11,264 small slots of degree 256. Its multiplier is periodic with period 88 small slots, or eleven large slots, since every t is identical. The E₀ opening is also repeated across root blocks. Thus the D₀ multiplier has period eleven small slots, and in particular period eleven large slots. W fixes both formal products, including their high halves. All root compression products use the first 32 large slots. The remaining quotient is fixed by t and the upper reading. No assumption on the rank of these individual observations is required.

Before the last two readings, V can vary arbitrarily. For each residue add a free vector to one slot in [32,256) and subtract it at a slot of the same residue in [256,1408). This preserves W and the prefix. Recording t and the upper product removes at most 2D−1 scalar dimensions. Thus V retains at least 11D−(2D−1)=18,433 scalar dimensions. This transfers to Y off the singularity event. It need not give nine specific complete rows. The conditional law on each nonempty fiber is uniform on its affine image.

For the **matching-slot condition**, suppose for every residue there is such a pair of slots with identical native multiplier. Their Z₀ multipliers are also equal since the same masks are used for every column. The transfer then preserves t and the entire formal product with Z₀. All eleven V entries remain free. If every packet is identical, take j=40,…,50 and its partner j+220. They agree modulo 5 and modulo 11.

## A fixed subspace and a random digit minor

Take an identical packet at every position. For a physical column p of X₂ the indices of its T₁ cells are

    floor((1024r+p−15808)/128),   0≤r<30,   0≤1024r+p−15808<14080.

There are eight patterns, constant on each aligned group of 64. Every pattern has at most one index in 60,…,64. Its k indices ≥65 form an arithmetic progression with step eight, k=5 or 6. Use only positions in the first half of U[0,256) unless the pattern contains 65, in which case use only the second half. Correct each change at j by an opposite change at j+220 outside this domain. The pair (65,109) never occurs in a single pattern. On the half used, every target has exactly the cyclic multiplier in the formula for Y, including a boundary target.

All rows 0,…,59 of X₁ are shifts of a period-30 vector, since Z₀ has period five and the response has six planes. Preserve the sums by residue modulo 30 in the chosen half. For j from 40 through 50, adding an arbitrary element at j and subtracting it at j+30 moves V along a difference of two unit vectors tensored with R. In the second half shift both positions by 128. All these changes have their outside corrections. The edges run round a connected cycle since 30 is prime to 11. Thus every zero-sum change in V is available, and the first sixty T₁ readings are preserved. If an index 60 through 64 occurs, also preserve that T₁ product. It is one R-linear constraint with coefficients determined before t, since this is a row of fixed E₀ digits. Use the explicit linear lift of the zero-sum changes given by a spanning tree of the cycle. The allowed subspace L has dimension at least nine over each factor. It depends only on the request and root mask.

Over either factor choose k independent columns spanning a k-dimensional part of L, forming the matrix P. For the row list I in the pattern the determinant of C(d)[I,:] P is a nonzero polynomial of degree k in the eleven symbolic d entries. Indeed, diagonalize the circular product over a field with eleventh roots of unity. The reversal is a permutation. The k-row Fourier submatrix on the left has every k-column minor nonzero, by the Vandermonde formula since the progression step 8·256 is prime to 11. The matrix on the right has rank k. In the determinant expansion each choice of k frequencies gives a different monomial in the eleven Fourier coordinates of d. At least one coefficient is nonzero. The Fourier change of variables is invertible.

For clarity, the same proof works with **any** subspace of dimension at least k supplied before t, if its lifts affect the requested products by the given cyclic formula and keep the other required data fixed. It cannot be used if the choice of P depends on t.

To evaluate that polynomial on the actual digits, first enlarge the law of t to independent words in [−2³¹,2³¹−1] at cost ηᴰ, η=2³²/q. Each word has ten independent low radix-8 digits and a highest digit uniform on four values given the lows. There are only five possible highest values overall. Make those top digits independent uniform on all five at cost (5/4)ᴰ. In each dₐ choose three of its first four consecutive 256-word chunks whose digit index is below ten. This is possible since their indices are consecutive modulo eleven. After fixing every unchosen digit the dₐ are independent on each sign, each uniform on 8⁷⁶⁸ distinct values. Indeed the chosen powers are among X⁰,…,X¹⁰²³, independent on that sign. The usual induction on variables for polynomial zeros thus gives probability at most k/8⁷⁶⁸ on the comparison grid. The common cost (5η/4)ᴰ is below 2⁶⁶⁰. Summing over eight patterns and two signs gives less than 2⁻¹⁶³⁷.

On the complement, return to the actual tape and condition on the first witness observations, T₁ rows 0,…,59 and the one E₀ product if present. The displayed changes solve for the requested k products freely on this affine fiber, hence they are jointly uniform. The exception is known before the target values. Do not combine the different lower-product conditioning sets into a single joint assertion.

## Joint readings across a pair, with an explicit nonempty class

Retain the identical packet assumption and add two input conditions. First the common E₀ is zero. Second, if x₀,…,x₄ are the five large native columns of a packet, P=Σ xₕ is a unit in (ℤ/3)[X]/(Xᴰ+1). For example, take zero ordinary query. At positions divisible by 32 set all five native digits to zero. Else use (1,1,1,1,2), with the first digit increased by one at position 1 only. These tuples recombine exactly within the native range. The query selects only the positions divisible by 32 and P=X modulo 3. In particular the example occupies every native column, with 31/32 of the scalar positions nonzero.

Let A and B be the sums of the even and odd slots of the period-30 Z₀ digit stream. Except with probability below 2⁻²⁰¹ on passing root paths, A−B is a unit of R. Its integer coefficients have absolute value at most 120, so the shortness argument for both signs applies. Modulo 9 the six digit powers of 8 alternate sign. Hence

    A−B = P · Σ_b expanded(root,mask,b)     modulo (9, Xᴰ+1).

This uses the actual passed integer response, which has the exact six-plane expansion. A unit modulo 3 is also a unit modulo 9 by lifting an inverse once. Thus vanishing requires all 64 sums of root mask coefficients to vanish modulo 9. We bound that event on a **single prospective** root mask tuple. For a fixed position the chance of belonging to the support of magnitude one is at least

    floor(2⁸⁷ / binom(64,31)) · binom(63,30) / 2⁸⁷ > 12/25,

by the complete blocks in the original colex prefix. Independence across the 1,024 proposals for the blocks gives probability below 2⁻³⁰⁰ for some position having fewer than 128 such signs, by an exact binomial sum. Given supports, distinct positions use disjoint independent sign bits. At every nonconstant character modulo 9 the modulus of the factor for one fair sign is at most cos(π/9)<.94, by the triple-angle formula. Fourier inversion bounds the joint atom by ((1+8·.94¹²⁸)/9)⁶⁴ < 2⁻²⁰². The selected passing tuple has density at most 1.01 relative to the prospective tuple by the [early estimate](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). The sum with this cost is below 2⁻²⁰¹.

On this event's complement, either half of V can now be varied in **all eleven** directions, holding the sixty low products fixed. In addition to the zero-sum transfers, change one slot in each of the thirty residue classes in the half by B on even classes and −A on odd classes, times an arbitrary element of R. Use the interval [40,70) or [168,198) and the outside corrections above. All sixty rows are even shifts of the period, so their responses to this perturbation are AB−BA=0. The total increment is a free multiple of 15(B−A), a unit. The other five low products vanish.

For a pair of physical columns j and j+512 the touched products have step four. The 66…108 products in the pair have distinct phases. When 65 and 109 are absent, vary the first half using invertibility of C(d). When present, 65 and 109 occur together, with ten interior products. First set 65 using the second half. Then set the ten interiors and 109 by the first half, since those eleven phases are distinct. This does not change 65, whose first half is zero. The second half of 109 can depend on the suffix, already fixed in X₁. Thus for each aligned group of 64 pairs all the touched products of index ≥65 are jointly uniform given the earlier observations and all sixty low products. Use the circulant exception above in addition to the mask price. The remaining X₂ suffix is still excluded. The argument does not permit multiplying probabilities across groups or extending the two added input conditions to arbitrary requests.
