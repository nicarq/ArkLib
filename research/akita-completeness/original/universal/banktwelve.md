# Dropping test 2 with the original twelve slots

Use [bankprice](bankprice.md), with **exactly its original local eligibility**, namely the twelve specified top-free slots at some c in the row all have active native packets. No other slot is required active. With no additional input assumption, use the response opening table C in all eligible rows. The joint charge, including both rank and constants, remains below **2⁻¹⁴⁵** across all twelve rows. Test 2 and the stronger 44-slot requirement of [bankconstant](bankconstant.md) are both unnecessary for these rows. On ineligible rows retain the fallback or another proved estimate. The tail of the whole ordinary score remains open.

Use the deterministic finite check in bankconstant from “The finite check for a large compatible set” through the end, with the paired correction below. No top-digit estimate or 44th moment is needed. Run bankconstant.cpp with the documented flags, plus banktwelve.py next to bankprice.py and lanedensity.py with ../l3 on PYTHONPATH, in a fresh process. The following gives a self-contained replacement for the probabilistic part. The tests concern honest acceptance on [StockSource](../StockSource.lean), [StockFold](../StockFold.lean) and [StockSampler](../StockSampler.lean).

## A twenty-two letter comparison

For a fixed eligible row and a bank t<16, retain vertices 0 through 10 in the selected low face. There are two K letters per vertex, N=22 letters or 88 scalar coordinates. Let p be the probability of any event on these letters in the independent uniform law on the cube X=[−8,7]⁴. The mass before the L2 point on the reached good paths is at most

    1.0001 (s p + ε √p),      s≤1.0001,  ε<2⁻²¹.

Use the computed values s,ε in the checker. This applies already to the unnormalized reached mass, before imposing any other tests. The good paths here need only be those reaching X₂. One fixes the returned root proposal and chooses the eligible c before exposing the setup.

Extend the balanced low digits to every prospective L1 response by reduction modulo 16. This agrees on StockSampler.admits at h=1. Pay the proposal factor at most 1.000000002 of carry/argument.md before dropping passage. As in bankprice, for each fixed Fourier character average the independent fresh L1 masks first at fixed setup. Keep only the absolute values of the twelve selected row factors. Their product is bounded by the average of their twelfth powers. Each is real by sign symmetry, so use its own single-slot grid comparison since its twelfth power is nonnegative. Each selected slot consists entirely of lower digits from a single active packet. On that packet's full centered grid these are independent and uniform on [−4,3]. The grid density η²⁰⁴⁸ and the proposal cost together are <1.0001. No joint packet law is used.

On each such grid realize the twelfth power with the same grid acted on by the sum B of twelve independent laterMask draws. The digit characteristic in a stride class is then the product of the single-letter characteristics at the transpose convolution frequencies. The four classes of the bank are independent on that grid conditional on B. The same B acts on every class. The tap positions in each class are floor(t/4)+4i for 0≤i<N, by the two lanes of bankprice.

For a nonzero class of order 2^d divide the test frequencies by 2^(4−d). In the negacyclic ring of bankprice its π=1+R valuation v, with R the ring variable, is in {0,4,…,84}. Indeed the binary polynomial is a monomial times a polynomial of degree at most 21 in R⁴. Divisibility by πᵛ in binary costs v/4 independent constraints. Reversal for the transpose does not change the valuation. The count of classes of order dividing 2^d with those binary constraints is at most 2^(dN−v/4), including the smaller orders. The atom bounds for B from lanedensity.py at moduli 2,4,8 are 2^(a_d−128d) for a=(4,17,119). In particular, after convolution by a test of valuation v, the atom modulo eight is at most 2^(v−265) by the kernel size. These facts use the actual colex denominator and independent signs, with no support filter at h=1.

### Classes of small order

At order at most eight a class factor vanishes unless the transpose frequencies are zero in that modulus, by uniformity of the lower letters. At maximum order 2^d≤8, with v the least valuation among classes of maximum order, the character therefore costs at most 2^(a_d−128d+v), and the number is at most 2^(4dN−v). The checker uses these in absolute sum for d=1,2, including the constant one in s. At d=3 use the squared sum octal.

For maximum order sixteen, if there is any order-eight class select one and let v be its valuation. The bound from this class alone is 2^(v−265), on at most 4·2^(15N−v/4) choices. This yields mixed in the squared sum. If instead some class has order four, that class forces the valuation of B to be at least 256−84>128. The primitive classes (those of order sixteen) then have all output frequencies even. At these frequencies the grid characteristic vanishes except at zero modulo sixteen. In particular the output of one primitive class must vanish modulo eight. Use its least valuation v among primitive classes to give the same bound 2^(v−265). Select the order-four class in four ways. All three other classes have binary valuation ≥v before division, as a smaller order is zero in binary. This gives at most 4·2^(14N−3v/4) choices, bounded by 4·2^(14N−v/4) as in other.

### Primitive classes and the effect of parity

Suppose m classes are primitive and all others have order at most two. At frequency j modulo sixteen write U(j) for the modulus of the characteristic of one uniform [−4,3] letter. Put W(j)=max(U(j),U(j+8)) on the eight residues. Use a=Σ W(j)^m and let b,c be the larger and smaller sums on one parity respectively. The checker majorizes the individual U terms first by the cosine calculation of certificate.py. The sum on even residues is exactly one since U vanishes at nonzero even frequencies.

Consider a single primitive class of valuation v. If the other tests require B to have valuation at least l then the output modulo eight has binary pattern in (πᵘ) with u=min(128,v+l). Put

    L(u) = a^(128−u) b^u                         if u<64,
           (b²+c²)^(128−u) b^(2(u−64))          if 64≤u<128,
           1                                      if u=128.

This bounds the sum of the products of W^m over all possible output vectors modulo eight. For u<64 take an information set of the binary ideal of dimension 128−u. Sum freely there, and use the prescribed parity cost b elsewhere. At u≥64 the parity vector is two identical halves by π⁶⁴=1+R⁶⁴ in binary. Each pair of sites contributes the square of the corresponding parity sum. Use 128−u freely projected pairs and bound all remaining pairs by b². For u=128 every site has even parity and the total sum is one. The higher bits in this calculation are fully relaxed. Thus the expectation of the mth power of a class factor's modulus, restricted to the necessary valuation of B, is at most

    D(v,l) = 2^(v−265) L(min(128,v+l)).

This uses an unconditional atom bound with the parity restriction on the support of the summation. In particular there is no conditioning density loss.

Use Hölder with exponent m over primitive classes on this common restriction, and square the resulting bound. If the number of possibilities per other class is at most 2^(N−j), the squared sum is at most

    binom(4,m) · 2^((4−m)(N−j)) · (Σ_v 2^(4N−v/4) D(v,l)^(2/m))^m.

For m≥2 take l=j=0. For m=1 it matters that the parity-only classes see the **same** B. If all three vanish, take l=0 and j=N. Otherwise let r be the least valuation among their nonzero binary polynomials. They force B to have valuation at least 128−r, and all three satisfy the r/4 binary constraints including any zero class. Use l=128−r and j=r/4 and sum over r. This is the additional saving in primitive(1).

The sum of octal, mixed, other and the four primitive bounds is ≤ε² with ε<2⁻²¹. Apply inversion to the indicator of the event, whose individual normalized coefficients are at most p in modulus and whose squared sum is p. Use the absolute bound for orders through four and Cauchy for higher orders. This proves the claimed comparison.

## Constant factors

Use the bank notation F,G of bankprice. If an irreducible polynomial D divides F−a,G−b, and D has a Boolean zero, the constants themselves are the corresponding short letters. This case meets C by the short-letters bound of critical. Otherwise D is nowhere zero on the Boolean cube. Assuming a nonzero two-row minor, D is multilinear since at least one nonconstant component exists. The two quotients omit every variable used by D by addition of individual degrees, also for an identically zero numerator by taking zero quotient.

If D uses at least two low axes, choose two such axes. In every parallel Boolean square the retained K² pairs lie on a line, since the quotient pair is fixed. With k≥3 vertices, the cost on the independent grid is at most

    binom(k,2) 2^(−16(k−2)) + 2^(−32(k−1)).

Either two distinct pairs determine a line, which costs a whole K letter on each further vertex, or all coincide. Multiply over disjoint squares and sum over axis choices as in two.

If D uses exactly one low axis there are at least three disjoint parallel edges on the retained face. Take three. All three upper pairs are a common scalar times the lower pairs plus a common translation, since the ratio of D values is the same on every edge. For fixed lower endpoints either they all coincide, costing 2⁻⁶⁴ before fixing them, or one first upper pair and one K letter of a second determine the transformation. Thus for each of four axes charge at most 3·2^(48−96)+2⁻⁶⁴.

If D uses only high bits, change some of those bits to change its nonzero value, possible by interpolation. This supplies the same slope λ≠0,1 on both lanes, mapping every retained x to λx+(1−λ)a or λx+(1−λ)b respectively in the short cube. Use the compatible-set lemma of bankconstant. Either one lane has at least 2402 compatible inputs and all bounds C follow deterministically, or each lane has at most 2401 compatible inputs. In the latter case if both lanes are constant on the retained vertices the cost is 2^(−16(N−2)). Otherwise a second input differing from the first in one lane can be selected in N−2 ways. Both first inputs, the selected extra input and the three corresponding outputs determine the slope and translations with at most 2⁹⁶ choices. Each remaining input has at most 2401 choices. This gives the bound grid of the checker without any distributional statement about the partner face.

The deterministic check uses k of bankconstant also at the paired position j=2. There both coordinates use the same row of the multiplication matrix for v=(a,b,c,d). Its row two has norm |a|+|c|+2 max(|b|,|d|), bounded by the norm |a|+2(|b|+|c|+|d|) of row zero, in ℓ¹. Thus twice the row-two cost fits the whole-matrix sum in k.

The grid union p is below 2⁻³⁸. On a prefix satisfying the rank test the mass of a potential violating constant is at most 1.0001(s p + ε√p) on the unnormalized measure. A single fixed nonzero minor of this bank, chosen before the L2 point, is divisible by every such D by the product rule. Its zero set has mass at most 18/q⁴ at the fresh point. This extra charge only concerns points at which a constant factor is actually used in the singular branch of bankprice. The checker multiplies by 192 banks and obtains less than 2⁻¹⁵⁴. All other terms of bankprice are unchanged. Their sum with this extra charge is less than 2⁻¹⁴⁵, with no repetition over determinant orders or conditioning on eventual success.
