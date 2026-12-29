# Three high response rows including the zero opening

Fix any repeated nonzero native block and ordinary query as in [high68.md](high68.md). The following conclusions require no exterior lift, F-rank assumption or nonzero-opening condition.

* If the native support is contained in big positions [0,469), all three intrinsic increments of high68.md hold. On a high band b=4,…,9 disjoint from that support, the products of X₂ rows 6,7,8 project jointly through the other rows, simultaneously for all such bands, together with the 42 products of [high42.md](high42.md). This always includes bands 8 and 9.
* In particular support in [0,256) gives all **60** high products through every other T₂ reading, X₂ and the first 256 setup positions.

The joint exception in either assertion is below **2⁻¹⁵⁴**, including high42.md. The support restriction concerns the native input positions, not a new condition at any admission stage. The two improvements below can also be used with more general rank conditions. See [sparse68.py](sparse68.py).

## A substitute for the row 6 quotient

Use the common full formal B₀ comparison of high68.md. Hold t, U on [0,256), D₀ and the reduction of B₀, leaving the 255 upper words uniform. Choose one pair of consecutive X₁ columns c, either (141,142), (143,144) or (146,147). On X₂ row 6 take the sixteen low cells per c as there. All other rows below 23 are fixed on those cells. No response reads the first quotient there, and no other response reads the B₀ upper words. The second compression data encountered are determined by the reductions and the prefix. The two slots of 2048 digits contain a full period of 2816 upper digits because all eight slices agree. Recovering both slots by odd support modulo 16 thus determines the 255 words.

On rows 15 through 22 the cells all come from one raw F product per row. The three choices use the progressions a,a+8,…,a+56 with a=1,2,3 respectively. A sufficient fixed-input condition is that for one progression the eight corresponding X₁ rows include at most one distinct nonzero multiplier. Equal multipliers give identical arrays since the same digit offsets are used. Then the predecessor span has dimension at most 14+1 on either sign. More generally one may require dimension at most 15 directly before observing the upper words, using any fixed qualifying pair on that marginal. The probability of one sign dependence for one prospective tuple is at most

    2^(15·512) / q^255 < 2⁻⁴⁷⁰.

With support below 469, the expanded root response occupies at most 469·6≤11·256 big positions. Thus F[11:60] vanish and the third progression always qualifies. Row 7 already has its intrinsic increment from high68.md. For a nonzero root opening, the D₀ test for row 8 holds using a nonzero short digit chunk beyond position 639 since t is unaffected there.

## A rank bound for translated formal products

The remaining case uses the first compression product of the repeated B₀ reduction. Here is a bound allowing corrections that are arbitrary fixed linear maps. Take nine independent degree-below-128 polynomials hᵢ with independent coefficients uniform on {0,−1}. For each i take the image in degree at most 254 of

    x ↦ hᵢ x + Aᵢ x,    deg x < 128,

with arbitrary fixed linear Aᵢ. Write M for their sum and P for an already fixed space of codimension d in the same 255-dimensional codomain. If d>63, except with probability below 2⁻¹⁹⁰,

    dim(P+M)−dim P ≥ ceil((d−63)/2).

To see this, draw an independent copy with the same Aᵢ. If both fail, the pairwise differences of the maps give images of total dimension below 255−63 after adjoining P. The translations cancel. The nine difference forms, homogenized to degree 127, must all vanish or have a common homogeneous divisor of degree at least 64. Indeed for common divisor degree g the multiplication image has dimension 255−g. Divide it out and work over the algebraic closure. Two linear combinations of the resulting forms can be taken coprime by avoiding the finitely many roots of one nonzero form when taking the second. Their images overlap precisely in multiples of their product, giving the claimed dimension including the case of constants. Rank is unchanged by scalar extension.

The difference coefficients are independent with atoms at most 1/2. Given one nonzero form, its 127 labelled projective roots with multiplicities give at most binom(127,64) choices of 64 roots. Each other form must be divisible by that degree-64 factor, imposing 64 independent scalar equations even with roots at infinity. Pivoting on the binary differences charges 64 bits. The double failure probability is therefore at most

    9 binom(127,64)·2^(−8·64) + 2^(−9·128) < 2⁻³⁸⁰.

Two successive groups of nine, conditioning on the first group to choose P for the second, reduce codimension from 255 to at most 159 and then 111. Neither group needs a rank hypothesis on the translations.

## Row 8 when the common root opening is zero

Now D₀ and every H-branch entry are zero. Use the earlier marginal of the B₀ comparison to replace its common reduction by an independent field vector y of 256 words. Retain t and the setup prefix through big slot 255 on that marginal, then forget the prefix except for t and F[0:11]. The F multipliers are given by the root response. The other F[11:61] vanish by the support restriction and zero opening. No root high product or L1 passage is being held. For rank pricing use a prospective L1 tuple.

With these readings held, use increments on the first 32 big positions preserving t and the eleven F readings. There are at most twelve ring equations per big sign. Choose pivot positions on each sign. If both ranks are twelve, a common pivot exists since nonzero entries are short units on both signs, and the common nonzero column can be extended in both bases. Thus their union has at most 23 positions. On at least nine remaining big positions vary freely, correcting the pivot positions by fixed linear sections separately on each big sign. The sections do not depend on y.

Let V denote the formal width-128 first compression product on the negative bits of y repeated eight times, before taking its reduction. In big setup position j there are 16 chunks, alternating the same two length-128 bit multipliers from bit plane j of the 256 words. Use only the first two chunks in each of the nine chosen positions. On complete bit grids their eighteen multipliers are independent binary polynomials. The remaining occurrences of those multipliers in these positions use zero increments. Fix all multipliers on pivot positions. Their corrections give precisely fixed linear maps Aᵢ in the preceding estimate. Hence the conditional scalar rank of V is at least 144, except on mass below 4·2⁻¹⁹⁰ including the bit-grid density. This rank concerns the earlier comparison with y independent of the original setup. It does not assume corrections preserving y on the actual later leaf.

For X₂ row 8 use the sixteen low cells of each c=172,…,191. They avoid [416,448), the opening of X₁ row 109. On these offsets every predecessor response uses a slot below 128 or at least 193. From 193 onward the remaining H entries are zero. Thus the predecessor arrays are fixed without y,V or the root quotient. Rows 17 through 22 use only the vanishing F[11:61], so at most 14 predecessors remain.

The same low response decoding gives thirteen bits per y word, the entire 127 nontrivial upper words of V and thirty bits per word of its 128-word reduction. Indeed the first negative bits begin at column 152+3/4 and end at 184+3/4, the V upper part starts at 188+3/4, and the second B-branch bits run from 190+1/8 to 192+1/8. For a fixed candidate, list the unobserved 19 bits per y word and two per V reduction word. They specify y and the full formal V. On each good y its prescribed formal atom costs at most q⁻¹⁴⁴. The uniform y atom is q⁻²⁵⁶. Therefore for each sign at one prospective tuple the bound is

    2^(14·512+19·256+2·128) / q^(256+144) < 2⁻⁵⁰⁰.

This proof also works for any zero-opening case where the full list F[0:61] with t on the first 32 positions permits nine free big positions outside the pivot union, and the predecessor rank on these cells is at most 14. Use all those F readings on the pricing marginal. The latter rank is a diagnostic before the y,V comparison.

## Actual projection

For each indicated high band the native and Z₀ multipliers vanish there. Correct W by opposite changes at matching residues in [640,1408), where both also vanish. These directions preserve every earlier reading. Use the intrinsic increments and then high42.md as in high68.md. The common full B₀ price and all other intrinsic costs, including the union over 4096 prospective tuples and both signs, are below 2⁻¹⁶⁷. Adding high42.md gives the stated bound.
