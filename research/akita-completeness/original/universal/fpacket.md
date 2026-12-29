# Eight early phases and eighteen joint cells without a native lift

Work in the [packetphase.md](packetphase.md) setting of one packet repeated identically in all slots of every native block. Let M₀,…,M₄ be its five integer native digit polynomials, each of length 2048 with coefficients in [−64,63]. Assume these are **not all equal**. Use any fixed query. Fix the root proposal before the ideal setup, retaining root passage as in [Stock.foldParts](../StockFold.lean).

Outside aggregate mass **below 2⁻¹⁵⁶** over the returned root and setup, any eight members in arithmetic progression of step coprime to 15 among the first sixty T₁ multipliers are independent on both big signs. In particular, for every j<512 and r=16,…,18, the eighteen cells in columns j,j+512 in X₂ rows

    r,r+1,r+2,r+3,24,25,26,27,28

have a joint upper comparison by independent packed digit grids at density ≤1.01 after dropping reach. Each comparison is marginal. The other columns, the remainder of X₂ and later readings are not held. The only restriction involving the input itself in this result, beyond identical packets, is necessary for the eight-phase claim. If all five digits agree the six-plane stream has period six and its even shifts have rank at most three.

## A short cyclotomic calculation

By StockSource.lean and StockSampler.lean the passed root response columns are

    Zₖ=m(X³²)Mₖ mod (X²⁰⁴⁸+1),

over the integers, where m of length 64 sums the 1024 expanded mask rows before the stride. Let D₀,…,D₂₉ be the six successive balanced radix-eight planes for each k. This stream repeats in F[0:60]. A change of row shifts it by 256, generating all fifteen even shifts.

For each parity h and each scalar index a<1024 take the polynomial

    P(T)=Σ_{j<15} (D_{2j+h,a}+i D_{2j+h,a+1024}) Tʲ

over the Gaussian integers. Suppose one such P has nonzero value at a primitive fifteenth root ζ. Its norm from ℚ(i,ζ) to ℚ is a nonzero integer at most 900⁸. Indeed the degree is 16, and conjugate pairs give the product over eight primitive roots of the squared absolute evaluations at fixed i. Their sum is at most 15·15·32 by Parseval on all fifteen roots.

On either big sign specialize i to the appropriate square root of −1 in the prime field. Among the eight primitive fifteenth roots in the sign field none can annul P. For detail take the free integer algebra with relations i²=−1 and Φ₁₅(ζ)=0. Multiplication by P has determinant equal to this norm. Modulo q and over a splitting field it diagonalizes by evaluation at both choices of i and all eight primitive roots, since q is prime to 60. Three zeros force rank loss at least three modulo q and divisibility of the determinant by q³, impossible by size. But a single zero for one choice of i forces four by Frobenius, since i is in the prime field and q has order four modulo fifteen. Since powers Xᵃ for a<1024 are a basis on each sign, all eight frequencies of that parity of the full stream remain nonzero there. The 256 visible positions contain all residues. Fourier projection and Vandermonde give independence of any eight indicated shifts.

## Pricing absence of every primitive component

Suppose every P vanishes at ζ. Then in the periodic stream every parity is a sum of a period-three and a period-five stream. In particular over the integers the product of the two shift differences by six and ten annihilates D. Evaluate the cyclic list at 8 modulo either

    p=18837001,  b=631.

Both are primes, 8³⁰=1 and neither 8⁶ nor 8¹⁰ is 1 there. Hence Σ Dⱼ8ʲ=0. By the actual digit expansion, setting B=8⁶ gives

    m(X³²) Σₖ Bᵏ Mₖ(X)=0  mod (X²⁰⁴⁸+1).

Separate the 32 residue classes in the stride. For a fixed such class let N(Y) be the length-64 vector of the corresponding recombined native coefficients. Then mN=0 modulo Y⁶⁴+1. The following choice of field and factors is made from the input alone.

* If some N is nonzero modulo p, choose it. There are four irreducible factors of degree sixteen since p has order sixteen modulo 128. As p≡1 mod 8, each is Y¹⁶−ω with ω of order eight. Choose a factor active on N. The summed mask vanishes there. For each j<16 fixing m_{j+16},m_{j+48} determines mⱼ,m_{j+32} as integers on the event |mᵢ|≤1500. Indeed differences u,v satisfy u+ω²v=0, so u²+v²=0 modulo p, and 2·3000²<p.
* Otherwise in every scalar coefficient subtract the fifth native digit from all five, since Σ Bᵏ vanishes in both fields. The four remaining differences a,h,c,e lie in [−127,127] and their range together with zero is at most 127. The checker enumerates these by matching a+hB to −B²(c+eB) modulo p. The first map is injective on the stated box. Precisely 50 nonzero tuples survive, all nonzero when recombined modulo b. Take a stride class containing one. Its N modulo b has entries in the alphabet formed by these residues and zero.

  At b the four irreducible factors are Y¹⁶−tY⁸−1 for t=100,165,466,531, by direct division and order sixteen. If only one factor were active then (Y¹⁶−tY⁸−1)N would vanish modulo Y⁶⁴+1. In each class of positions j+8k the eight entries would satisfy a second-order recurrence with parameter −t, also in the list. Enumerating the first two entries in the alphabet shows no nonzero such string. Hence m vanishes on at least two factors. Fix the final 32 coordinates of m. Reduction modulo the two factors determines the first 32 coordinates modulo b.

## Stock probability

The event max |mᵢ|>1500 costs at most 128 exp(−1500²/(2·4096))<128·2⁻²⁰⁰ by conditioning on magnitudes and using independent signs. In either case above, after fixing magnitudes and the signs of 32 coordinates, the other 32 summed coordinates must take specified values modulo b, even in the first case where they are determined exactly. Apply Fourier inversion for each of those 32 coordinates and Hölder over magnitudes as in [packetphase.md](packetphase.md). The bound is

    (mean_{j mod b} (.392+.484 cos(2πj/b)³²+.124 cos(4πj/b)³²)³²)³² < 2⁻¹⁶⁹.

The magnitude bounds there apply at every coordinate. [fpacket.py](fpacket.py) uses rational upper cosine bounds. Union over 4096 prospective proposals and add the phase-comparison loss below.

## Joint comparison

For the first four rows the eight T₁ indices have step four and lie in F[0:60]. For the last five rows both columns use ten distinct phases among T₁[66:109]. Given the common native product T the first eight products remain independent uniforms because changes on [0,256) are arbitrary with compensating changes at +275 preserving T. Moreover through these first eight readings the eleven residue sums V in [phase10.md](phase10.md) still admit all zero-sum changes. Differences between positions j and j+30, for j=0,…,10, preserve F and span the zero-sum differences on residues modulo eleven. Apply the same exterior compensation to preserve T. The space W of phase10.md now has dimension at most one per sign and is fixed before T. The identical degree-ten minor argument therefore gives **any ten** phases simultaneously uniform through the eight earlier products, outside native mass at most 2⁻⁶⁷⁷. This is uniform at the returned root since root passage does not see setup. Each addressed cell is a packed digit slice of a different product. The price (2³²/q)^(18·2048)<1.01 suffices. No comparison through the L1 or L2 passage indicators has been assumed.

## Conditions giving more shifts

Each of the following extra frequencies adds to the count of independent shifts on both signs.

* If Σ Mₖ is nonzero over the integers, at least one DC or primitive-third frequency survives on each sign. Otherwise all the Gaussian parity polynomials vanish at all third roots, so for every scalar the sums of the digits at each residue class modulo six vanish. This implies m(X³²) Σ Mₖ=0 over the integer negacyclic ring. The ring is a domain and m is nonzero by the eight-shift conclusion. To transfer a nonzero Gaussian frequency to either sign, note the DC norm is at most 7200, and the primitive-third norm at most 3600²<q by the earlier argument. Thus neither vanishes on specialization.
* If Σ BᵏMₖ is nonzero modulo 331 or if some corresponding stride class is active on two degree-sixteen factors modulo 151, all four primitive-fifth frequencies survive on **each** sign except for an additional mass below 2⁻¹⁵⁷. Indeed 8 has order ten or five respectively. Absence of the primitive-fifth component in characteristic zero gives zero on substituting 8 into the stream by the same cyclic-shift argument. One degree-32 factor at 331, or two degree-16 factors at 151, determine 32 coordinates modulo that prime. The preceding Fourier computation applies at that prime. Choose only one such test from the input. Some Gaussian parity polynomial therefore has nonzero primitive-fifth norm, bounded by 1800⁴<q². Thus at most one primitive-fifth evaluation could vanish across both signs, but a single zero would force four by Frobenius.
* An input supplement replacing the first bullet with at least **two** additional frequencies uses the polynomial Σ Mₖ. Require that some stride class be active on either two degree-16 factors at 73, or one degree-16 factor at 73 and one degree-32 factor at 19. If every primitive-third component vanishes, evaluating the stream at 8 modulo 73 and 19 gives zero because 8 has order three or six. Equivalently each parity has zero at every primitive-third root before substituting the square of 8. The mixed or double count of packetphase.md costs another 4096·2⁻¹⁶⁹. The primitive-third norm bound then preserves both frequencies.

These additions are cumulative except that the third replaces the first. Both signs have at least twelve shifts in the second case, and at least fourteen if the last two apply. If in addition the sum polynomial is a unit modulo 3, [repeated.md](repeated.md) gives nonzero difference of the even and odd sums on both signs except for mass below 2⁻²⁰¹, which supplies the DC mode. Thus all fifteen shifts and also the first Fourier test of [fgrid.md](fgrid.md) hold on these fixed input conditions. The combined loss for this last assertion is below 2⁻¹⁵⁵ including the native exception, since the three selected mask prices each apply to just one choice of the indicated arithmetic test. No condition on the ordinary query is used.

With twelve shifts use rows 16,…,21 paired at j,j+512. The zero-sum variations even preserve both signs of the first sixty F products, so the ten later phases can still be added. This gives eleven independent pairs in the same marginal sense. The density remains below 1.01.
