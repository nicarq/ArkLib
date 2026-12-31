# What the L2 response tells us about L3

On u1 all passing histories have the same low digits. Of 223 histories,
28 have positive shortfall. On u3 through u7 the full low word already
distinguishes all 256 proposals. Neither extreme gives a useful general
reduction. On u2 through u7 each of the 16 raw sites has dependent low
and middle digits after L2 passage.

Run `python -B f.py` with NumPy. Results follow [setup order](law.py).
Exact rows refer to L2 laws only. Bounds report sums of fresh shortfall
in units of 1/524288. Each pair of setup and L2 draw has weight 1/2048.
The script checks every bound against the corresponding enumerated
admissions. Only f20 uses those admissions as a predictor test.
The benchmark enumerates L3 masks for validation. No candidate
needs individual mask outcomes.

## Recovering the digits

* **f01** groups whole L2 tap columns equal up to sign. A class of k
  identical columns contributes the multiple 2i−k with multiplicity
  binom(k,i). Zero columns only multiply the count. This recovers the
  whole raw law and f12, with no compression on u3 through u7.
* **f02** writes the raw array as −sum(V) + 4 Bx with B = V/2 and x
  the sign bits. The binary rank r of B gives exactly 2ʳ equiprobable
  residues modulo eight before passage. **f03** lifts to modulo 16.
  The second bit of each sum is the parity of the second input bits
  plus all pairwise products of the first bits. This follows from
  binom(k,2) mod 2 for k low ones. All 256 inputs are still used.
* **f04** reconstructs each passing raw integer from low + 16 middle
  modulo 256. All draws are multiples of six and lcm(6,256) = 768
  exceeds the allowed span 276. All 202 nonzero high letters are
  recovered. The stock interval alone gives no such uniqueness.
* **f05** negates the low digit and balances it. A low tie at −8 adds
  one to the negated middle digit before balancing that digit and
  propagating its carry to the high digit. Check passage anew for the
  reverse orientation. **f06** adds or subtracts odd digit pairs before
  balancing them with those same quotient rules. This recovers the
  digits of packed raw integers. The original fold uses the packed
  digits without this normalization. The two arrays differ on 244
  of 256 proposals on u3.
* **f07** conditions on taps used by both odd sites, convolves the
  remaining disjoint integer sums separately and restores unused
  multiplicities. This recovers each pair law before passage, as in
  the [shared sign approach](../six/01.md). It cannot pay for other
  coordinates of the joint stop. On four setups a pair shares all
  eight signs.

The [signed carry abstract](https://arxiv.org/abs/1503.08816) suggested
tracking the carry transition explicitly in f05 and f06. The signs here
couple digits and sites. No result on independent expansions is used.
The local ePrint search supplied no additional premise.

## Pricing each output

For **f12** a site with packed magnitudes a has generating polynomial
∏(1 + z^(2a)). Count terms outside [−15,13] after subtracting ∑a
from the exponent. Sum these counts to C over all 16 sites. A union
bound gives charge at most clamp(40 C − 39·256, 0, 256) in integer
units. L2 failures cost zero. The resulting sum is 313856 against
60952 exactly. All 1226 charged histories saturate at 256. This
explains why preserving more digit information alone cannot tighten
this particular price.

| ID | Test or bound |
| --- | --- |
| f08 | Compare integer joint counts times the passing count with products of marginal counts. |
| f09 | Factoring the odd pair changes E[(b±d)²] by twice the signed covariance. The errors cancel in total energy. |
| f10 | Omitting highs lowers the unclipped C on 54 histories. |
| f11 | Removing the setup offset lowers the clipped f12 charge on 104 histories. Neither comparison claims a violation against true shortfall. |
| f13 | Charge one whenever any high is nonzero. Use only the remaining letters otherwise. |
| f14 | Remove highs and shrink each site interval by the absolute sum of its packed high coefficients on each side. |
| f15 | Replace both odd magnitudes by their largest possible value given the raw absolute digits. An absolute tap sum ≤13 everywhere guarantees admission. |
| f16 | Forget the pairing of offset columns with response columns. Maximize the sum of four prices over bijections, including the actual assignment. |
| f17 | Keep both possible orientations of each odd packed pair. At a site the two taps in one row read the same source. Maximize its count over the eight row orientations before summing. |
| f18 | Count equal packed rows once. Opposite rows together impose [−13,13]. This saves no violations on this sample. |
| f19 | The weights 1,2,1,2 on each raw digit quartet preserve packed energy. Each site's taps are distinct. Eight times column energy below 14² guarantees admission by Cauchy. |
| f20 | Within each setup compare the exact shortfalls at equal low words. The collision on u1 rules out low sufficiency. |
| f21 | Extend the folded price to every raw draw and drop the passage indicator by nonnegativity. This alone costs 57344 extra units on u7. |

f13 and f14 match f12 exactly. Every high carry occurs on an already
saturated output. f18 gives the same count even before clipping.

**f22** needs only the separate column histograms on passing proposals.
Write Cⱼ for a column count and g(x) = clamp(x,0,32).
For any nonnegative integer budgets tⱼ summing to 1248, subadditivity
gives the f12 charge at most 8 ∑g(5 Cⱼ − tⱼ). Minimize its sum over
passing histories by dynamic programming on columns and remaining
budget. Cap the final sum by 256 times the passing count. The optimum
within this family gives 382208. Marginal budgets lose the slack on
other columns of the same draw.

## Next check

Measure paired column histograms on earlier fixed supports, retaining
both columns' common taps and their actual offsets. Compare the pooled
budget with f22 before estimating a full joint law. No such pooling
can beat f12 without improving its site inequality.

The [stock fold](../../StockFold.lean) uses `foldParts` and `next`
with a different packing and 393216 response letters. Transfer requires
the actual [digit and response maps](../../StockSource.lean), all
[sampled ranks and signs](../../StockSampler.lean), and the earlier
measure for every fixed request. [Retained.third_bound](../../RetainedBudget.lean)
assumes fresh `firstThree f r shortfall ≤ 2.5792 / 2^136`. This screen
does not establish that hypothesis or the remaining fields required
by `Retained.challenge_of_estimates` for [Challenge](../../Challenge.lean).
