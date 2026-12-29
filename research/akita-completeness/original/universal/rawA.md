# The actual L1 high quotient at 124 of its 128 positions

Use the arbitrary nonzero repeated native block of aperture2.md, all ordinary queries and any fixed returned root proposal. For each individual k in [224,352) except 318,319,320,321 the five T₁ donors are jointly uniform **on the 128 field words used by this cell** on the good affine leaves described below. Those leaves retain the whole X₁ and all other X₂ inputs at this k including the actual A₁ upper chunk. This is a marginal separately at each k. The proof uses both terms of Stock.aQuotient and the shared cyclic donors. Run rawA.py.

For a prospective L1 tuple fix the ordinary data, point and masks. On the condition that the masks on rows 65 and 109 differ, the common exceptional mass over these k is below 2⁻¹⁰⁷⁰ on the setup. Return to L1 selection at the ordinary domination factor of carry/argument.md applied to the prospective law. The identical-mask case has probability 2⁻¹²⁹ on a prospective proposal by injectivity of the colex rank and signs. It is a separate case not covered at high confidence by the small setup exception. It is not charged 4096 times. There is no interpolation to a joint grid across the k, or claim on the four missing positions. In particular this alone does not supply the cyclic.md comparison.

## Setup and parameters

Use the root observations of aperture2.md, including the **whole** A₀ high product, since A₁ reads all of X₁. There are five tested raw products with indices in [66,108] in an arithmetic progression of step eight. Their common 128-word interval in a product is [x,x+128), x=256 floor(((k−448) mod 128)/16)+128(k mod 2). Retain the 128-word interval of every other touched F product. There are f≤8, or f≤5 if no native slot beyond 1407 is active since then rows 33 through 59 vanish. The A₁ interval is [a,a+128) with a=128((k−224) mod 16), deleting the last identically zero coefficient.

As in aperture2.md choose one free big setup position from [32,128) at each residue mod 11, restoring the root residue sums at positions in [256,1408). Call these eleven arbitrary variations V. Before imposing further restrictions the coefficients involving the eleven raw digit letters d of t are cyclic in these eleven positions, with X₁ row indices b=66 through 109 contributing d_{256b−16768+j mod 11} at position j. The remaining coefficients on those positions come from fixed data, including the first half of row 65. The dependence is over F_q, since reduction of the integer response in Stock.aQuotient is exactly the ring-linear response modulo q. A separate difference test uses opposite increments at the same residues of [195,256). The same hypotheses hold there with b=65 through 108, since row 109 vanishes in this interval. There is no dependence on unseen suffix multipliers on the varied slots.

Let e=1 if there is an active native slot beyond 1407, otherwise e=0. In the former case restore t there. In either test imposing t, the formal root product and the touched F chunks on the variations costs at most

    g=2047+(1−e)2048+128f.

Their direction maps are fixed independently of t. Any obstruction to the prescribed conditional projection gives a nonzero target dual λ on five intervals of length 128 and a possibly zero dual ν on the A₁ interval, annihilating these directions. This follows by extending the target pullback on the quotient by the kernel of the A₁ reading. For ν zero the ordinary aperture2.md method applies, or include ν=0 in the general calculation below.

## One-slot calculation

Use the perfect constant-coefficient pairing on R. Write Λ=∑λᵢX^(−i) for a word dual. Extend ν by zero outside the upper interval, including at D−1. Write Q(m) for the polynomial representing the functional T↦ν·upper(mT). Direct expansion gives

    Q(m)=−∑_{j>0} Xʲ ∑_{h≥j} mₕν_{h−j},
    P(m)=Q(m)+m∑νᵢX^(−i)=∑_{h≤i}mₕνᵢ X^(h−i).

The second identity is in the big ring. The part of a pullback on a setup slot depending on a multiplier s in that slot is

    (Λ+J(m))s − J(ms),

where m is the expanded mask and J can be either Q or P. Indeed the first term of the high quotient uses the reduced T=red(sU) with m. The second term uses red(ms) with U. Replacing Q by P makes no difference. The expression is additive in Λ,m for fixed ν and linear in s.

If a<1024 take J=P and r=1+max supp ν. Otherwise take J=Q and r=D−1−min supp ν. Use r=0 for ν=0. The image of J is precisely the r-coordinate interval corresponding to the first r primal word positions or the last r respectively. This follows from triangularity at the extremal nonzero entry of ν. In particular r≤1024 and every nonzero element of this image is a unit, also after scalar extension to F_{q⁵} since the two big signs stay of degree 1024. Put A=Λ+J(m).

* For A a unit the displayed map on s has rank at least D−r.
* For A nonzero on only one sign the rank is at least 1024. The image of multiplication by A is disjoint from the image of J, so a kernel vector must already be killed by A.
* For A=0 and m a unit the rank is r and the image is the whole stated endpoint interval.

## Deep dual on the quotient

For r≥650 first use the difference test. All tested target products have zero variation. In the A₁ term the varying digit part consists of eleven independent variables as formal letters, one for each residue, each with mask N=m₁₀₉−m₆₅ and Λ=0. Here the phase starts for 65 and 109 agree. Since N is nonzero and short it is a unit. The previous ranks show at least 11r equations on the d letters before earlier restrictions and at least 11r−g after. Only ν is enumerated, with at most q¹²⁸ choices. A fixed inhomogeneous part from the known root response and opening does not change the rank.

## General dual on the first half

For r<650 diagonalize the cycle on V by eleven-frequency Fourier transformation, extending scalars to F_{q⁵}. At each frequency use the one-slot formula with Λ the corresponding combination of the five target duals and m the combination of the 44 masks on rows 66 through 109, with the same phase factors. Reversal or a common phase just reindexes or rescales equations. This follows by expanding the cyclic convolution, using the stated additivity in Λ and m. Ranks over F_q can be calculated after this extension.

At either primitive orbit Λ cannot vanish. Indeed each of its 128 coefficients is a polynomial of degree at most four in the primitive root raised to the nonzero phase step, up to a monomial. The order of q modulo eleven is five, so vanishing would force all five target duals to be zero. Also each combined mask m is either zero or a unit. To verify this, reduction on a sign would force every corresponding pair of coefficients c₁+ιc₂ to vanish with ι²=−1, each coefficient a sum of 44 signed or zero eleventh roots. Lift to the cyclotomic field of 44th roots. Each algebraic integer so formed has norm in absolute value ≤88²⁰<q⁵, while the residue degree at q is five. Hence every vanishing lifted pair is identically zero. Since i is not in the field generated by the eleventh roots alone, both coefficients vanish separately. This proves the unit assertion. At the constant frequency plain shortness also suffices.

If A vanishes on either prescribed big sign at any primitive frequency, the five Λ inputs are determined by ν. Indeed at that sign the supported 128-word interval embeds injectively over F_{q⁵}. Its coefficients uniquely determine all five base-field inputs by the same degree-four argument. At the constant frequency the same event instead eliminates one of the five intervals.

First suppose neither primitive orbit has zero A on both signs. If all eleven A are units, use rank 11(D−r) and count q^(6·128) duals. If only the constant frequency fails to be a unit, use rank 10(D−r) and q^(5·128) choices. If a primitive sign fails, the rank is at least 10·1024 with q¹²⁸ choices per specified frequency and sign.

If one whole primitive orbit has A=0, Λ there is nonzero and the corresponding combined mask is a unit. The five modes have rank r each. The target interval must overlap the endpoint interval, since Λ=−J(m). Thus the union of these contiguous intervals has length at most r+128<1024 and at the other primitive orbit A is either zero or a unit. In the latter case use rank at least 5r+5(D−r)=10·1024 with the same q¹²⁸ count. In all these tests subtract g for the earlier observations.

## Both primitive orbits vanish

Here the ten primitive modes give image exactly the endpoint interval in each mode. Use just the variations with sum zero across the eleven V, dropping the constant frequency. By Fourier inversion the unrestrained image on these variations is the full endpoint dual on ten independent big variables. The direction space with zero sum has a basis over the prime field on slot indices, so also commutes with shifts of polynomial coefficients.

Impose the entire formal product with the root response, after compensating the residue sums. This preserves t automatically if the aggregate root mask is nonzero since it is a unit by shortness, as in rawbits.md. If zero, instead impose only t. With no exterior slot the endpoint projection loses at most 2r dimensions by the nonincreasing shift-increment proof of apertureB.md at width D. For a first-coordinate projection use the reversed truncation, starting with the last coefficient and successively adding earlier ones. The rank bound on the full map is at most 2D. If imposing t alone the rank is at most D.

With an active exterior slot the loss is at most r. When only t is needed restore it there. Otherwise the exterior formal multiplier is nonzero, and a change of the exterior variable can cancel any multiple of it of total degree at most 2D−2. On the ten variables the resulting quotient map has its full rank on one scalar linear combination of the ten input slots over the algebraic closure. To see this homogenize every multiplier to degree D−1. A generic linear combination has with the exterior multiplier exactly the gcd shared by all eleven forms, by avoidance of finitely many cancellations at the roots of the exterior form. The two-form span calculation of universal/upper.md then gives precisely all multiples of this gcd. Hence one combination suffices in the quotient. Imposing zero in the endpoint r positions loses at most r dimensions on that combination. The deficit of the endpoint projection after imposing the map equals the difference of its two ranks, so is at most r over the base field as well.

Finally charge the f touched F chunks. At least (8+e)r−128f equations remain. For fixed r the allowed ν forms after scalar normalization number at most q^(r−r₀), r₀ the smallest positive r for that A₁ interval. The target λ is determined. Overlap of the two windows together with r₀<256 occurs only for k=318,319,320,321, the four omissions in the statement.

## Counting

Each test just given is an affine restriction on the original 11D letters d of the common native t, never an independence claim about those digits. Rank n leaves at most 8^(11D−n) assignments by determining coordinates. Divide by qᴰ>2⁶⁵⁵³⁵, so the exponent available is at least 3n−2049 bits before the dual count. The checked minimum surpluses are 1100 in the difference test, 5337 with all units, 5236 with a constant mode removed, 10370 in the primitive determination cases and 1156 in the last case. There are fewer than 2³⁰ layout, rank, case and frequency choices altogether. All failure tests precede passage and concern t and the fixed earlier data. On their complement affine uniformity gives the asserted law, before any density for the digit replacement.
