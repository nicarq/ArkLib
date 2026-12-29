# Constant factors on a response bank

Use [bankprice](bankprice.md), including its table C, notation and single low face. Strengthen local eligibility for this result by requiring **all 44** slots at the selected c to use nonzero native packets. No relation between packets is required. For each bank the reached mass before the L2 point of any failure of test 2 is **below 2⁻⁴⁸**. Consequently on rows with this eligibility one can use C on the strength of test 1 alone by charging less than 2⁻¹⁶⁴ across all twelve rows in addition to the existing charges. Indeed a bad constant factor for this bank divides any of its nonzero two-row minors by the product rule. At fixed prefix a selected such minor has degree at most 18 and the point is fresh, giving 192·2⁻⁴⁸·18/Q. This extra mass is charged only for actual use of a bad constant factor at a point on it. The probability bound on test 2 alone is a prefix estimate.

Here are written proofs and arithmetic checks. Run `python3 -B bankconstant.py` next to lanedensity.py and `c++ -std=c++20 -O3 -ftrapv bankconstant.cpp -o /tmp/bankconstant && /tmp/bankconstant`. The integer check prints 10096 then 0 1261 0 12929 4337. It requires assertions enabled. The arguments use [StockSource](../StockSource.lean), [StockFold](../StockFold.lean) and the same prospective comparison as bankprice.

## A comparison on 26 letters

Keep just vertices 0 through 12 of the selected face of sixteen. Each contributes two K letters in the cube X=[−8,7]⁴ of the Stock basis. If an event on these 26 letters has probability p for independent uniform X, its reached mass is at most

    1.0001 (s p + 2⁻²⁵ √p),    s = 1 + 26 (2⁻²⁰ + 2⁻³¹).

Use the integer L1 response modulo 16 on all prospective trials and its balanced letters. The first-passage comparison costs 1.000000002. On passage these are the actual low letters. As in [anyproj](anyproj.md), each character of these 104 scalar letters averages first over L1 masks at fixed setup. Keep the absolute values of the chosen J mask factors, and use Hölder on the setup. Each real characteristic to power J is nonnegative for J even, so each moment may use its own active-packet grid at density η²⁰⁴⁸. Together with passage this costs less than 1.0001, charged once. On this grid the moment averages the grid characteristic for a sum B of J independent masks, all acting on the same slot. We bound absolute values after grid integration as needed.

As in bankprice the four stride classes have 26 positions each, at times h+4i for 0≤i<26. They are independent on a single slot grid at fixed B, since every 256-letter chunk preserves stride and the different classes use disjoint underlying words. Use the valuation of π=1+R in the 128-place negacyclic ring, extended also to modulus 16 by the same proof. For a class character of order 2ᵈ divide its frequencies by 2^(4−d). Its valuation v modulo 2ᵈ is one of 0,4,…,100. Indeed modulo two this is a monomial times a polynomial of degree ≤25 in R⁴, with R⁴+1=(R+1)⁴. Valuation at least v imposes v/4 independent binary constraints. Reversal for a transpose preserves the valuation. Thus there are at most 2^(26d−v/4) choices for this class, also counting order dividing 2ᵈ with those constraints.

For maximum order at most eight use J=12 top-free slots. If v is the least valuation among classes of maximum order 2ᵈ, the character vanishes on their grids unless the valuation of B is at least 128d−v. Use bankprice's atom bounds (4,17,119). At each v the count is at most 2^(104d−v) and the character bound is 2^(a_d−128d+v), ignoring the common density. Thus orders one through four contribute at most s in absolute sum, and maximum order eight contributes at most `octal` in squared sum.

For maximum order sixteen use J=44. By the identical cylinder proof of bankprice, now with power 44, the maximum atom of B modulo eight is at most 2⁻³⁶⁰. The Python check calls lanedensity with this exponent in a fresh process. For any class of order sixteen and valuation v, the transpose convolution frequencies modulo eight therefore have atom at most 2^(v−360), by the kernel size. The same holds for a class of order eight after dividing the frequencies by two. We next bound sums of the grid characteristic envelopes over these outputs.

### A single grid word

All ten lower balanced radix-eight digits of a centered grid word are independent on [−4,3]. Its top digit is uniform on one of two intervals of length four differing by one, according to the sign of the lower expansion, ties fixed. The sign is that of the last nonzero digit. A slot has either no top chunk or one top chunk. In one stride class the latter contains 16 top letters, each with at most seven preceding lower letters of that word in this slot. Earlier omitted digits are integrated separately. These facts follow by dividing the centered interval of size 2³² into fibers modulo 8¹⁰. Its lower endpoint is −2·8¹⁰.

For frequency t modulo 16 let U(t) denote the modulus of the uniform lower-letter characteristic. Let S(t) be the same modulus with the summands multiplied by −1,−1,−1,−1,0,1,1,1. Let A(t) be the modulus for four consecutive letters. In a product of lower-letter characteristics the version weighted by the final sign can be bounded recursively. At the last digit use S times the ordinary product on earlier digits plus 1/8 times the preceding sign-weighted bound, splitting off the zero digit. The initial sign expectation has modulus at most one. At a top digit, expanding the two translated alternatives into mean and signed difference gives factors A(t)|cos(πt/16)| and A(t)|sin(πt/16)| multiplying the ordinary and sign-weighted products, respectively.

First suppose all scalar frequencies are even. Summing over all eight even t gives one for U and at most 2.1 for S. Thus after at most seven lower digits the sign-weighted absolute sum is at most 16, and the top-inclusive sum at most 20 by the checker. This upper bound also works for the sum over even residues modulo eight with the larger lift used in each entry. For a slot with no top the corresponding bound is one.

If there is a class of order eight, use this even bound on one such class, dropping all others. If there is no such class but a class of order four, then that class vanishes unless B has valuation at least 256−100>128. Indeed the entire slot is uniform modulo four including the top, by the four-way choice conditional on lower digits. So a class of order sixteen now has only even output frequencies and we can use the same bound on one such class. In either case Hölder over slots gives at most

    2^(v−360) · 20^(16·32/44),

since 32 slots have a top. For `mixed` first designate the order-eight class. For `other` first designate the order-four class, then use the least v among the primitive classes. There are at most four choices in each case. In the latter case all remaining classes have valuation at least v, imposing v/4 binary constraints already on the first remaining class, even if it is imprimitive. Thus the counts at v are bounded by 4·2^(15·26−v/4) and 4·2^(14·26−v/4), respectively.

### The remaining primitive classes

Suppose m classes have order sixteen and every other class has order at most two. Keep the m classes and use Hölder over B with exponent m on each. Here are bounds for the mth power sum of one grid characteristic over outputs modulo eight. We maximize over the two lifts to modulus sixteen throughout.

At valuation v the output parities belong to the binary ideal (πᵛ). On any consecutive interval of v positions they are determined by the other parities, since a polynomial supported there after shifting has degree below v. Choose those v positions outside the top chunk, possible since v≤100. For upper bounds, sum over all residues on the free positions and over four residues at each determined position of the prescribed parity. Allow the parity vector to be chosen to maximize the latter sum after fixing free positions. Taking the mth root gives a norm by successive application of the triangle inequality. It factors on products on disjoint sets of positions, since the maximizing parity choices are unrestricted. Thus the preceding sign recursion applies also to this norm.

Use constants a,b,e,t in `bound(m)`. For one lower letter the mth power sum of U is at most a at a free position and b for either fixed parity. For each type with bound M and number of residues l, the checker verifies

    (‖S‖ₘ + e l^(1/m)/8)ᵐ ≤ M eᵐ.

Here the norms take the maximum lift per residue. Hence the sign-weighted norm is bounded by e times the product of the ordinary upper bounds M^(1/m), starting with e≥1. At a top position the power sum of A times the sum of absolute cosine and e times absolute sine is at most t. Thus, including the atom bound and taking the slot geometric mean, the mth moment is bounded by

    D(v) = 2^(v−360) a^(128−v) b^v (t/a)^(16·32/44).

This gives a product of D(v)^(1/m) over the primitive classes in the character bound. Squaring and summing by their individual valuations gives `bound(m)`. All trigonometric checks use the rational enclosures of [certificate](../l3/certificate.py).

The squared sums for orders above four together are below 2⁻⁵⁰. The normalized Fourier coefficients of the test indicator are bounded by p with squared sum p. Fourier inversion, the absolute sum for small orders and Cauchy–Schwarz on the rest prove the comparison.

## Which grid events to exclude

Suppose D divides F−c and G−e on a bank, has no Boolean zero and is nonconstant. As in [critical](critical.md), the two quotients omit every variable occurring in D. Identically zero components cause no difficulty, using the zero quotient. Cases with a Boolean zero already satisfy the table.

If D uses two or more of the four low bits, choose two of them. On each square parallel to those bits in the selected face, the pairs in K² lie on an affine line, since the quotient pair is fixed. For k≥3 retained points of a square, either all coincide or two different ones determine a line. A new point lies on a prescribed line with probability at most 2⁻¹⁶ since one whole K letter is determined by the other. The checker uses the disjoint squares for each bit pair and sums over six choices.

If exactly one low bit occurs, take five disjoint parallel edges among the retained vertices. The upper endpoint pairs must be a common scalar times the lower ones plus a common translation, even if that scalar is one. At fixed lower endpoints either they all coincide, or two distinct ones determine the scalar from one coordinate of their upper difference. In the second case the first upper pair and one more K letter determine all upper pairs. This gives `single` in the checker, allowing a union over the choice of second edge, then four bits.

Otherwise D uses only high bits. Change some of them to change its nonzero value, possible by interpolation in those bits. The partner face then has letters

    λ F + (1−λ)c,   λ G + (1−λ)e,    λ ≠ 0,1.

For either transformation call x∈X compatible when its output belongs to X. If **either** has at least 2402 compatible inputs, the deterministic check below proves all bank subset bounds. Each transformation has at least one compatible input here. For the other case with both counts ≤2401, if both lanes are constant among the retained vertices charge 2^(−16·24). Otherwise choose a second input differing from the first in a lane, with at most 24 choices of lane and vertex. The first input in each lane, the chosen second input and all three partner outputs have at most 2⁹⁶ possibilities. These determine the common scalar and both translations. Each of the other 23 inputs then has ≤2401 possibilities. This gives `p` in the checker, with no independence assumption on the partner. Applying the comparison to the union gives the claimed 2⁻⁴⁸.

## The finite check for a large compatible set

Let A be the order of bankprice and work in its fraction field. For a lane with at least 2402 compatible x write y for the corresponding outputs. For any two points Δy=λΔx. Fix a nonzero difference and lift λ to the ratio of these differences in the fraction field. All other difference relations hold there too by cross multiplication, since conjugates of a difference have magnitude ≤105, so 2·105²<q and the norm argument of bankprice applies. The inverse slope also has at least 2402 compatible inputs. All computations below are in the lifted field until reducing final constants. In particular λ is still distinct from zero and one.

### Exhausting possible slopes

Partition each integer coordinate of X into seven consecutive intervals of length at most three. Since 7⁴=2401, some nonzero difference h of compatible inputs has coordinates in [−2,2]. Hence λ modulo A occurs in h⁻¹A/A. The function `frac` lists this group by generating it additively from the four basis multiples of the adjugate divided by the norm, with either common sign. In coordinates (a,b,c,d) put

    T = a²+2(c²−b²−d²),   U = 2ac−b²−2bd+d².

Multiplication by (a,−b,c,−d) yields (T,0,U,0), so the signed norm is T²−2U² and the adjugate is (a,−b,c,−d) times (T,0,−U,0). All products are Stock.basis products. The checker deduplicates reduced representatives r/n.

In `parts` group X by r x modulo n. All compatible x have the same residue, so discard representatives with no group large enough. The checker bounds n and the number H of observed residues by 17 on all survivors. H equals the index of L={x∈A: λx∈A}. Indeed when n≤16 every class modulo nA is attained. For n=17 the full image is a vector space over the field of size 17. If it had dimension at least two, two independent basis images would already yield 16² distinct observed values. The image is nonzero since the representative is reduced. In dimension one all four basis images are nonzero, as the basis elements have absolute norms 1,2,4,2 so are invertible modulo 17. Sums of two 16-element subsets fill the field, proving the claim.

Use the embedding sending the three nonconstant basis elements to the positive numbers √(2+√2), √2, √(2−√2). Their approximations 1847759,1414214,765367 in millionths are within one unit in the last place by squaring. For each surviving group, sort the approximate embedding values. The narrowest window on 2402 entries, minus 60 in millionths for rounding, gives a lower bound on the embedding width of any compatible subset of that size. Take the minimum W[H] for each H over all surviving groups. This holds in every embedding, because conjugations are signed permutations of the basis generated by `rot`, preserve the small-difference search and index, and take X to an integral translate of X.

The image width is ≤15(1+1.848+1.415+.766)<76. Therefore for λ=p/n all conjugates of p have magnitude at most 76·10⁶ n/W[H]. This bounds the coordinates too, since the embedding columns are orthogonal of squared lengths 4,8,8,8. The checker uses R=⌊84·10⁶ n/W[H]⌋+1 for the coordinate box and approximate embedding filter. Its slack covers the error ≤3R millionths with R≤80. The nonnegative first coordinate and testing both signs suffice by symmetry of the residue lists. Finally λL is the corresponding lattice for the inverse slope, so its index is H|Norm(λ)|≤17. This gives the signed norm filter on p.

For each remaining p, `fitall` groups by fractional residue again and checks whether 2402 points can have p x inside one axis-parallel box of side 15n. This is necessary by the y differences. In any coordinate of span greater than 15n, branch on whether the minimum of a desired subset exceeds the midpoint threshold t in `fit`. If it does, retain only entries above t. Otherwise retain only entries at most t+15n. Both branches discard at least one entry. Thus no feasible slope is missed.

### Testing the constants together

Write β=(1−λ)⁻¹=v/N via the adjugate. Its denominator is prime to q by the checked ranges. Each of c,e has a lift

    x + β (y−x)

using any one compatible pair in its lane. These lifts reduce to the required constants because λ reduces to the original slope. Their fractional parts belong to the same finite group generated by β times the four basis vectors modulo A. The checker enumerates this group by addition and converts each residue to common denominator equal to the group size, checking divisibility.

Apply Stock.pack to every pair of these fractional parts. The singleton positions are the two coordinate zeros. The other positions take cⱼ+e₄₋ⱼ and e₄₋ⱼ−cⱼ for j=1,2,3. Each physical lift differs from its chosen fractional representative in [0,1) by an integer bounded in magnitude by

    k = 18 + ⌊15 Σᵢⱼ |Mᵢⱼ| / |N|⌋,

where M is multiplication by v. The original coordinates have magnitude at most eight and the differences at most fifteen. Positions 1 and 3 pair distinct rows. Position 2 uses row 2 twice. For v=(a,b,c,d) this row (c,b+d,a,b−d) has absolute row sum |a|+|c|+2 max(|b|,|d|), bounded by the row 0 sum |a|+2(|b|+|c|+|d|). The total sum therefore pays for both copies. This is why one compatible pair in the other lane suffices.

For each physical fraction r/n reduce it modulo q and add every possible correction in [−k,k], allowing wrap to the exact Stock.representative interval. The function `grid` takes the maximum digit square separately per plane, propagating interval endpoints by floor division after adding eight. A full period has maximum 64. For each coupled pair of fractional vectors, sum these bounds over physical positions and sort the eight plane totals. Every prefix sum times 28 is at most the corresponding C. This finishes the check without a point-distribution assumption on the constants.
