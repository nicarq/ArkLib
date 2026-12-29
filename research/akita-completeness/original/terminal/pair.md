# L5 opening with all 4,096 possible first successes

Use opening.md and [terminal.md](terminal.md), including their notation, observation order and all unchanged protocol hypotheses. The following bounds apply separately for each fixed request under the original shared setup and ideal coin law. The new idea is to keep **two** opening rows in each low-digit comparison and just one in each Laplace comparison. This reduces the cost of multiplying the response and opening factors.

* Without any lower bound on L5 admission, the probability of reaching terminal with d₄=0, U+C₅≤1,580,000 and total terminal source energy at least 36,624,205 is less than 2⁻¹³⁸.
* With L5 admission ≥1/40 one may replace the ceiling by 1,624,000.

Equivalently use U alone under the stated ceiling and compare the energy minus C₅ to 36,624,205. The correction may be negative. It is the actual T₅ rank-loss payment in original/images.md. The rank hypothesis d₄=0 concerns T₄ before its exposure. No bound on that deficiency or on the mass outside the U+C₅ test is claimed.

## Separating the two response estimates

Charge U+C₅ by its ceiling, the corrected T₅ images by their conditional comparison, first success by b=4,096 or 40, and T₄ by the same density comparison as in opening.md. Now fix the earlier data, endpoint and one actual successful-pool mask tuple before any response admission test. In the notation of [terminal.md](terminal.md) let g=exp(s(P₄+P₅+P₆)), k=1/40. The carry inequality and Hölder use the product

    (E g exp(tL))^(39/40) · (E g exp(−ℓA))^(1/40)

besides the fixed carry exponent. In the second factor use the same single-row opening comparisons as opening.md. For the first factor take the three unordered pairs of distinct rows from {4,5,6}. By Hölder,

    E g exp(tL) ≤ ∏_{a,b} (E exp(tL+3s(Pₐ+P_b)/2))^(1/3).

Every P occurs twice. In each term we still charge every response column at tilt t. There is no independence assumption on any pair of response or opening factors.

## Order for a pair

Let c be the remaining row. Take a,b among the pair so their digit indices are k−2,k−4 modulo six when row c has digit index k. A digit cell i has digit index (i−560) mod 6. Use the ten complete c groups in the last 64 columns. Their local starts are 66,64,68 respectively for c=4,5,6, each followed by nine more at spacing six. In columns inside these groups put k=0,1,2 late and k=3,4,5 early. All columns outside are early. Within each part use the order 4,…,127,0,…,3.

Choose one low donor per column for the response. In a late column use c. In an early column of a designated group use a, which has digit index 1,2,3 respectively. Outside use the ordinary rule of row 5 except for j≡3 mod 6 where it is row 6. The free entries of the two target rows are as follows.

* In a take columns k=0,2 inside the designated groups except k=2 of the last group. This gives 19 cells, all low digits 4 or 0 of a. Their own high cells occur only in late columns.
* In b take columns k=0,1 in these groups. This gives 20 cells, all low digits 2 or 3 of b. Their own high cells occur in early columns.

All free cells are disjoint from the donors. Each early donor precedes its own high cell except donor 771 in column 3, for which use the original factor D=(1+1/(4·64³))^128. Every late donor belongs to a complete c group in which the upper two low digits, of indices 3 and 4, are nondonors. When both are zero, replace the high law by mass 1/4 on all five possible lifts. Otherwise the sign is already fixed. This dominates the original law at total factor

    D_pair = D (1+1/(4·64²))^(10·128) < exp(.079).

The normalized replacement changes only the nondonor laws and makes the c high digit independent of its late donors. These corrections never involve a free cell. The ordering and addresses are checked for all columns by pair.py. In particular the last exclusion on row a prevents a high address from leaving the protected area.

## Sign disclosure

For each free logical digit in either row reveal its sign class {−32,…,−1}, {0}, or {1,…,31}. Under the full grid these signs are independent. Conditional on them the free values are independent uniform in their respective classes. The sign of a balanced radix sum depends only on signs of the digits. Therefore after also fixing the independent choice of the high lift, all high contributions are determined by signs and the remaining nonfree values. In particular each early response can be formed without revealing any free magnitude. The early donor ordering ensures that any other as yet undetermined low donor influencing an early high cell is revealed in time for that response. The high replacements are disjoint from the free cells and preserve their sign and conditional magnitude laws.

Fix the independent nondonor data other than the free magnitudes and expose all early donors. All early response terms are now fixed. Conditional on the free magnitudes the late donors give the usual response cost per column, uniformly in every other variable. Neither target opening sees a late donor. Integrate the free magnitudes next. Conditional on the signs, both openings are translations of independent sums because they use disjoint free positions. Their prices below depend only on the signs and the endpoint, independently of the translations. Apply the early response estimates in reverse order, uniformly at fixed signs. Finally average the sign prices. This last order is important: signs can affect the early responses through high digits. Integrating an opening estimated only on average over its translations would not justify this argument.

## Sign-dependent lane prices

Use the same K lanes as in opening.md. Conditional on its sign vector, each lane has squared Fourier magnitudes equal to a product over free positions, with all translations removed. Let Dₗ denote its chi-square divergence from uniform K. After averaging over the signs, each single scalar has characteristic square replaced by the convex combination for its three sign classes. This is a nonnegative characteristic function of an auxiliary difference of two samples sharing a sign class. Its zero atom is exactly 3/64. The four independent scalar coordinates therefore give availability exponent 17, since (3/64)^4 < 2^−17. For a fixed endpoint the mean over signs of Dₗ is a deterministic value d depending on the position pattern, identical in every lane for that pattern.

Exclude Boolean endpoints from this improved comparison only. Apply the opening.md moment recurrence to each of the six patterns on the last-64 face in natural order. The conditional integral of d over regular endpoints is less than 2⁻⁷⁹ in all six cases. Use the pair comparison only where every d≤2^−24. The principal endpoints on which the pair method is skipped have mass at most

    13/Q + 6·2²⁴·2⁻⁷⁹ < 2⁻⁵².

The fallback ρ₆=0 has its own price in opening.md. These skipped principal endpoints will still be charged by the single-row comparison, not discarded at this larger mass.

For each logical lane pair the conditional divergence is (1+Dₗ)(1+Dₗ′)−1. Its sign average is (1+d)^2−1≤3d by independence of the two sign arrays. At tilt 3s/2 the ratio of the square-root second grid moment to the first, including density as in opening.md, is below two. Thus Cauchy on the likelihood, followed by Jensen on the square root over signs, gives excess factor at most 1+2√(3d) per pair after averaging. The factors for all pairs of lanes use disjoint signs and can be averaged one at a time after the early response charge. The log excess across both rows is at most 32·2√(3·2^−24)<.03. No comparison depends on whether these columns actually pass a given attempt.

## Aggregate

Use s=.000103 on the principal branch, .000060 on the fallback. The single-row response arithmetic in split.py uses the geometric mean of the three low-factor corrections D, (257/256)^128 and D(257/256)^128. This is greater than exp(.33). The Laplace estimates are unchanged. At principal tilt, relative to the three-row grid reference charge, the pair change costs

    log(M(3s/2)^2 / M(s)^3) < 1.62.

For either choice of b and corresponding ceiling u in the statement, pair.py verifies

    b exp(su) ≤ 40 M(s)^4 exp(5.48)   on the principal branch,
    b exp(su) ≤ 40 M(s)^4 exp(8)      on the fallback.

Retain the endpoint discard 2^−146 from opening.md. The main exponent after all charges is at least

    96 + 21.01/3 − 5.48
    − (39/40)(.079−.33+1.62+.03) − (1/40)(6.50+.19) > 95.992.

On skipped principal endpoints the single-row estimates are uniform pointwise after the original endpoint discard. They give exponent at least 96+7−5.48−6.50−.19=90.83. On the fallback the earlier average 78.176… minus 8+2.17+.19 still exceeds 65. Thus the cost is below

    2^−146 + exp(−95.992) + 2^−52 exp(−90.83) + exp(−65)/Q < 2⁻¹³⁸.

Run python3 -B pair.py beside law.py and use the checks in opening.md for the inherited inputs. The arithmetic uses no search outputs. The additional ordering and moment bounds concern the analysis only.
