# Removing the U₃ and affine restrictions in the all-mask L4 bound

Assume the one-complete-donor comparison of combine.md, last section, with its exceptional cost ε. This comparison is available, for example, under the premises of ../rank/donor.md or ../rank/family.md. Keep the rank, C₃≤0, 1/40 admission and four source-moment premises of prebits4.md (or all4.md). **Drop U₃≤800000 and the affine span test.** The joint probability of reaching X₄ with these remaining tests and E₄≥25033103 is ≤ε+exp(−96). Charge a common earlier exception only once. No iid assumption is imposed on any selected masks. The four earlier-source moment premises and rank and admission tests are still hypotheses.

Run python3 -B finish3.py in this directory beside entropy3.py and tail3.py, using bias.py and law.py. The rational constants supplement prebits4.py or all4.py. All terminology and indexing below use the original ideal coefficient problem. Write p=2³²−99, K the degree-four opening field, Q=p⁴, and U=U₃ the first six opening rows' weighted physical energy after radix-32 decomposition.

## Put the first six openings outside the split

Fix the common stage-3 endpoint ρ∈K⁹ **before** applying the low, raw, rounding Hölder split in all4.md. The first six rows of X₃ consist of Z₂ alone and U is known. Keep exp(sU) outside the split. In particular its tilt is the original s≤89·10⁻⁶ even though the other opening tilt u inside the low integral is 200 or 160 millionths. The endpoint is fresh by original/Challenge.lean: the L2 decisions and Z₂ use no stage-3 point, and the L3 trial uses no point either.

For any table entry, let B denote its probability bound from prebits4.md before introducing the endpoint integration. On the good endpoints of three.md the corresponding bound with U left random is at most
    B exp(s(U−705000)) · exp(1_bad s(344960−115248)).
Here bad is the special row-11 fallback on at most three one-Boolean-axis choices, each of probability 1/Q. To see the claim, apply three.md at fixed point and permute the four complete donor rows as in all4.md. The six auxiliary opening rows cost at most η^(6·128) M(2u)^3 exp(.10). At the fallback replace one M(2u)^(1/2) by exp(344960u) and use M(u)≥exp(115248u). The comparison to η^(12·128) M(u)^12 exp(g(u)) with the nominal 705000 instead of U uses the same estimates as three.md and bias.md before averaging U: at 200 the budget 2.84 pays the 705000 reference, and at 160 the budget 7.89 even pays 740000. Take power a=s/u. The same argument applies to all4.md with its frozen suffix. The excluded endpoint set still costs 2⁻¹⁶² once. The direct exp(−101) price for fewer than two medium rows is separate and is not enlarged by the U calculation.

For U≤1050000 invoke the original bias.md comparison with J₃ from combine.md. The checker verifies
    E_ρ 1{U≤1050000} exp(s(U−705000)) ≤ 1
using the twelfth-degree Hermite bound at s=.000089 and interpolation with 0. In the fallback use the cutoff instead of averaging, at extra relative cost at most
    (3/Q) exp(.000089(1050000−705000+344960−115248)) < .001.
The J₃ failure cost apart from ε is <2⁻⁵³⁰. All bounds for U above this cutoff will use the single earlier donor directly. In particular we do not condition the endpoint law on these tests.

## Earlier donor and the prospective Z₂ law

The required comparison on X₂ permits one whole row of 1024 cells of 128 independent uniform digits on −8,…,7 followed by Stock.pack, conditional on the other X₂ entries and earlier labels, with factor at most two. It preserves the original L2 proposal table as independent coins. For the high-U comparisons drop later tests **after** their bounds are uniform and charge the 4096 presampled L2 proposals by a union or sum of nonnegative terms. This is not conditioning on L2 passage. If needed first cap the entire conditional probability majorant by one before using a marginal comparison with exceptional cost ε, and relax the cap only on the comparison law. This ensures ε is never multiplied by an exponential or retry factor.

For one fixed prospective L2 proposal, form the unwrapped integer response z₂ and its three balanced radix-16 digits. Use the ordinary integer quotient in this extension even when passage would fail. On passage it agrees with Stock.representative and Stock.decompose by the interval [−2184,1911]. Define the extended U on these digits. It has the true value on a selected pass. It is unnecessary for this extension to be the actual output on a failed attempt.

Each column of z₂ is a translation of C P x, where P is Stock.pack, C the donor mask multiplication matrix, and x its 128 independent digits. Modulo 16 the images of CP include every vector with even entries since P has Smith factors 1 and 2 and C is invertible by its odd weight. The input is uniform modulo 16. Thus conditional on any attainable parity vector, the low digit vector has independent entries uniform on the eight balanced choices of the respective parity. The further pack P used for X₃ is invertible over the prime field. In particular any rank-k linear map over the prime field on a packed low vector has maximum atom ≤8⁻ᵏ by choosing k pivots and fixing the rest. The Z₂ layouts and triples are as in combine.md: the position (r,j) is a low digit exactly for j≡r modulo three. A triple entirely inside a row is private to its response column, since no other entry of X₃'s first six rows uses that column.

## One Boolean coordinate

Two or more Boolean axes have mass ≤4 binom(9,2)/Q². For a prescribed Boolean value at one prescribed axis, allow all eight other coordinates to remain unrestricted uniform. The first six rows have a projected affine span test on these 256 active vertices as in J₃. To bound failure on the earlier grid, fix twelve physical coordinates and a row r where a nonzero affine equation has a nonzero coefficient. If k coordinates belong to this row, take j∈[0,510), j≡r mod 3, active at the prescribed Boolean value. There are at least 80. Freeze donor columns other than those of these private triples. The other 12−k coordinates and constant column are fixed in the equations, and the k chosen coordinates are independent across j with the codimension-t price 8⁻ᵗ above. Eliminate those fixed columns by d≤13−k pivot samples as in combine.md. Then 80−d independent translated k-vectors must fail to span, requiring at least 80−d−(k−1)≥68 stalls. Counting stalls at each successive codimension as in combine.md gives
    2·4096·6 binom(768,12) 8⁻⁶⁸ ∏_{t=1}^{12}(1−8⁻ᵗ)⁻¹ < 2⁻¹⁰⁰.
On the resulting test the bias.md proof still applies with eight axes, hence the same bias ≤8/Q, and gives Pr[U>1050000]<2⁻⁵². Therefore the single Boolean high-U mass costs ≤18(2⁻¹⁰⁰+2⁻⁵²)/Q apart from ε. No P₁₁ charge is required on this part.

## A character bound on the regular endpoint grid

For one fixed prospective proposal on the independent earlier donor grid and uniform ρ conditioned on all nine axes non-Boolean, the expectation of every nontrivial additive character of the 768 opening coefficient words **before** their decomposition has modulus at most 2⁻²¹⁰. The expectation here includes the earlier donor. The estimate is uniform in all other fixed translations.

Choose a row r seen by the character. The trace representation and the invertible physical identification in images/partial.md give a nonzero K-linear functional on the 32 logical lanes of that row. Equivalently, as a map into K it has prime-field rank four. The weights of the Boolean vertices multiply this functional in K. In one private triple let X,Y,Z in K be the functional values on the low, middle and high cells before weighting. The low collision probability for two iid copies is ≤8⁻⁴=2⁻¹² by the preceding pivot argument.

Use blocks j=8k,…,8k+7, 0≤k<64, inside that row. Each block contains two complete disjoint aligned triples, starting at offsets i and i+3, with i∈{0,1,2} determined by 8k+i≡r modulo three. Distinct selected triples always depend on different donor cells. Condition on the low three endpoint coordinates with ratios R,S,T, where the ratio of x is x/(1−x). These are independent uniform on K* excluding −1. After removing a common nonzero multiplier the K-valued functional of the first triple at i=0,1,2 is respectively
    X+R Y+S Z,       R X+S Y+RS Z,       S X+RS Y+T Z.
The second triple for i=0 gives RS X+T Y+RT Z. These are precisely the little-endian vertex weights of Stock.eqWeight.

Call a triple poor at the low ratios if its combined K-value has collision probability >2⁻¹¹. With two copies, the part of the collision mass having ΔX≠0 must then exceed 2⁻¹². For fixed differences with ΔX≠0 each first equation is a nonzero polynomial of degree ≤2. The probability that any first triple is poor is therefore ≤64·2·4096/(Q−2) by the polynomial zero bound and Markov. More strongly the probability that some offset-0 and some offset-3 triple are both poor is ≤(22·4096/(Q−2))². Indeed use independent copies of the differences for each test and multiply the two conditional masses. The first equality costs at most 1/(Q−2) in R,S; then the second is affine in T with nonzero constant RS ΔX, costing at most another 1/(Q−2). There are at most 22 blocks of that residue. This argument does not assume independent failures at a shared point.

If no first triple is poor, retain one per block. Otherwise, outside the double-poor event, retain either all offset-0 or all offset-3 triples, choosing the family free of poor triples. In each half of 32 blocks this is one fixed residue modulo three of the block index. The choice depends only on the three low ratios and the distributions, not the donor samples.

Conditionally on the endpoint, independent complete triples contribute independent factors to the character expectation. Freeze every other donor cell. The fact that the character can involve other rows causes no interference, since these triples are private. Take absolute values and split across the top bit by Cauchy over the remaining six endpoint coordinates. In each half this gives the mean of the product of squared absolute characteristic functions fₖ(t) of the retained K-values, evaluated at their high-axis weights. Each fₖ is a characteristic function of a difference, lies in [0,1], and has average over K* at most 2⁻¹¹ by the collision bound. Unavailable blocks have f=1.

In one half, at fixed ratios of axes 3,…,7, the multiplier from axis 8 is ρ₈ or 1−ρ₈, uniform on K* excluding one point. Include all common nonzero multipliers in it, and enlarge that scalar to a uniform t on K*. Enlarge the other five ratios to K* as well. The price is ((Q−1)/(Q−2))⁶. This step is done **after** Cauchy, so the two top weights need not be independent. The remaining arguments of the fₖ have the form t times products of the five high ratios on the indicated block bits.

Apply the multiplicative correlation recurrence of opening.md. The leaves are 2^(−11k) at moment k on an available block and 1 otherwise. At a split with both halves nonempty, use
    M(k)=√(M₀(2k)M₁(2k)) + binom(k,2)·2⁻¹²⁷√(M₀(k−1)M₁(k−1)).
Omit the second term when k=1, and ignore empty halves. The hypotheses used there are precisely nonnegative characteristic functions bounded by one and a uniform dilation in K*. In particular the fₖ can all differ and the two subtrees can share ratios. No factor Q is needed here: t is supplied by axis 8 and we seek one character bound, not a sum over t. The routine entropy3.rec gives bounds M_full and M_one for the full pattern and the worst single residue in 32 blocks. Both halves have the same upper bounds, so the geometric mean is no larger. Summing the comparisons gives
    ((Q−1)/(Q−2))⁶ (M_full + 128·4096 M_one/(Q−2)) + (22·4096/(Q−2))² ≤ 2⁻²¹⁰.
There is no union over characters. The calculation applies termwise in the next Fourier expansion. In particular a poorly mixed set of ratios for one character is never assumed common to the others.

## A periodic envelope with small absolute Fourier sum

A smoothing comparison is needed because the true balanced-digit functions have a much larger absolute Fourier sum. Take the centered integer representative y of a field word. For digit j=0,…,5 write n=32ʲ, kⱼ the nearest integer to p/(32n), and
    aⱼ=16|kⱼ−p/(32n)| + 16(n−1)/(31n).
With ‖·‖ denoting distance to an integer, the absolute value of digit j is bounded by 32‖kⱼ y/p‖+aⱼ. Indeed in y the lower j balanced digits have sum of magnitude at most 16(n−1)/31, and the digit itself is the balanced residue of the quotient. Use the triangle inequality on the circle and |y|≤p/2. In the stock seven-digit radix-32 decomposition the top squared digit is at most four. Therefore the function
    f(y)=Σ_{j=0}^5 (32‖kⱼy/p‖+aⱼ)²
plus four bounds the true sum of digit squares. Let f₀=f−E_uniform f on the prime field. The checker verifies
    1344(4+E_uniform f) ≤ 826000,
    ‖f₀‖_∞ ≤ 1120,   Σ |Fourier(f₀)| ≤ 1500000/1344,   E_uniform f₀² ≤ 46000.

Here are details of those bounds. On the real unit circle the j-th summand before dilation has mean 256/3+16aⱼ+aⱼ². Its coefficient at nonzero integer h by integration is
    [512(−1)^h+32aⱼ((−1)^h−1)]/(π²h²).
All have the sign (−1)^h, so their absolute sum is the value at 1/2 minus the mean, namely 512/3+16aⱼ. The series is absolutely convergent. On the prime grid the coefficients are grouped by hkⱼ modulo p. Discarding the constant and taking absolute values cannot increase this sum. Each magnitude before grouping is bounded by 66/h². The tail beyond |h|=(p−1)/2 has total magnitude at most 4·66/(p−1)<10⁻⁶, so the error in the mean is also <10⁻⁶.

The continuous centered variance of one summand is
    1024²/80 + 4096aⱼ + 4096aⱼ²/12 − (256/3+16aⱼ)².
Its square root is below 100, and the sum of these variances is below 43327. For |h|≤(p−1)/2 the nonzero modes within one summand stay distinct and nonconstant, so their L² norm is bounded by this continuous centered norm. The remaining centered alias terms have norm <10⁻⁶. This increases each variance by less than one. The centered norm is still below 100, for example by the same formula and aⱼ≤2.1. For cross terms, modes through |h|=31 of two different summands are disjoint because consecutive kⱼ ratios exceed 31 and 31(k₀+k₁)<p. Each remaining tail has L² norm at most √(2·66²/(3·31³))+10⁻⁶<.33. Thus each covariance costs at most 2·100·.33 by orthogonality and Cauchy. These estimates prove the claimed bounds with room.

## Averaging the high-U excess

Use the physical weights 192 ones and 576 twos, total 1344. For Z the weighted sum of f₀ over the 768 words, U≤826000+Z. Under independent uniform words the 40th moment of Z is bounded by V from tail3.upmom. For each weight w it uses moments 1,0 and 46000·1120^(k−2) wᵏ for k≥2 and takes the binomial convolution. On the actual regular endpoint and donor law, the nonconstant Fourier terms of Z⁴⁰ add at most 2⁻²¹⁰·1500000⁴⁰ by submultiplicativity of the absolute Fourier sum and the character estimate above. Thus, after dropping passage, for the prospective extended response and x>826000,
    Pr[U≥x] ≤ T(x)=(V+2⁻²¹⁰·1500000⁴⁰)/(x−826000)⁴⁰.

For U≥1790000 charge 2·4096 T(1790000)<exp(−105) directly. For 1050000<U<1790000, all regular endpoints have ordinary opening prices. After the later joint comparison, relax all earlier tests and apply the one-donor comparison and L2 union to the remaining positive excess. At s≤.000089 the extra relative factor is bounded by
    2·4096 Σ_x T(x) exp(.000089(x+10000−705000)) < .001,
where x runs from 1050000 through 1780000 by 10000. This is the reason no standalone tiny probability at the original U cutoff is required.

Finally sum the bounds. The main comparison is enlarged by at most 1.002, including the fallback and this excess. Apply the opening, J₃, Boolean and very high-U exceptions only once. The resulting upper bound apart from ε is at most
    1.002 exp(−96.25)+2⁻¹⁶²+2⁻⁵³⁰+exp(−115)+exp(−150)+exp(−105) < exp(−96).
This also covers the slightly smaller original all4.md base probability. Nothing in the argument prices failure of the remaining earlier-source moment, rank or admission tests.
