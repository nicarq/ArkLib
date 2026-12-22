# From conditional mask estimates to the reached charge

The prefix includes all entering S2 cells and the common setup. Retain exactly the reached weights, prospective draw, pooling, allowance, credit and multiplier from `pooledcost/law.md`. The physical assumptions and source directory are given in [the bounds](README.md). Let S = 512·10⁹, g = S − (3/5)·509958579976 and V = ∑ W_j. On enabled passes Y is the lesser of S and the column-price sum, otherwise zero. The proposal is (Y−3V/5)₊ and the required charge is

    D = (200/199)/g · m(x_D) · (E_proposal (Y−3V/5)₊ − 37 V/25000)₊.

The bound uses 0 ≤ m(x_D) ≤ 5. In particular the following computations upper bound a charge that can exceed one. They do not directly upper bound the probability of a large maximum.

## Common events and the tariff

Apply the conditional comparison in `pooledcost/coupled/README.md` and the additive error treatment in `pooledcost/lastrow/price.md`. For any event of the actual mask vector with probability p, an upper hinge estimate E(Z−t)₊ ≤ b bounds the integral of Z on that event by tp+b. For Z ≤ h+X with centered X and second and fourth norm bounds s,k, also use the upper mean h and lines

    (h+a−b)p+b     where 4ab ≥ s²,
    (h+a)p+b       where 256 a³ b ≥ 27 k⁴.

Use positive a,b. These are the `EventPlanes.second` and `fourth` comparisons. A cap adds the cap times p. The existing `curves.centered` and `curves.envelope` implement these lines and their lower envelope, with outward rounding. Slopes are nonnegative and decreasing. Shift the slope breaks up to multiples of 10⁻⁹, extending each higher slope. Put all these slope functions on the same unit interval and add them to obtain J. Taking as event that the actual sum exceeds a threshold, subtracting the threshold times p and enlarging the interval to the positive part gives the hinge bound by J. A convex increasing polygon is a constant plus a nonnegative linear term and a nonnegative sum of hinges. This proves the required price comparison, as in `AlignedEnergy.majorizes` and `price`. No coupling assumption is made about the actual summands.

Use the locked tariff from the original `prices.json`, checked by `pooledcost/coupled/quote.py::tariffs`. The bands of sizes (80,160,32,240) have image multiplicities m_i = (5,4,5,5) and binary caps b_i = (0,224,224,0). For image energy sum s_j let e = ⌊s_j/m_i⌋. Then s_j ≤ m_i(e+1)−1 and W_j ≥ m_i(p_i(e)−1) by the convex minorant check on the image tariff. Use K_i from the section on column prices in `pooledcost/coupled/README.md`. Its underlying convex majorant of the rejection data is evaluated at (energy+49)/50. Below column 240 it includes the four-coordinate majorant on the one actual common opening point from `fourword/residual/README.md` and `pointcost/all_openings.md`. Its four independent digits are auxiliary variables only. For any chosen price slope c, the resulting conditional price less c W_j is at most

    max_{0≤e≤14336} ∫ K_i(J(u)+b_i+m_i(e+1)−1) du − c m_i(p_i(e)−1),

where the subtraction is inside the maximum, plus the additive errors below. The original setup and masks may correlate with all the image bins. [sweep.cpp](sweep.cpp) upper rounds K at multiples of 50 and the integral at image bins divisible by 64. Interpolate the upper endpoints of each chord and subtract the indicated image term at every integer e. Convexity is required only of the unrounded integrand. [audit.py](audit.py) compares 120 price calculations with the old `quote.peak`.

## Conditional energy inputs

* For the middle use the knots of [middle.md](middle.md). The mean-only result would not suffice for this price. The unrestricted calculation uses the uniform knots at every column.
* Let U_H be the energy of the 60 inputs to the high pair of a column and R its spectral quantity from `highcost/high.md`. Since the squares occur on 64 conjugate pairs, R ≤ 8 U_H by concentrating at one pair. The conditional estimates in `pooledcost/coupled/cutoffs.md`, `mixedcost/README.md` and `fourword/residual/envelope.md` apply with h = 296+⌈.001286 U_H⌉, s = ⌈(189/155)√((.00014 R)²+121)⌉ and k = ⌈(189/155)(1.774·.00014 R+11)⌉. They concern the centered weighted squared raw response before the mask pass. Apply the pair cap 28,672. We cover every U_H ≤ 860,160. No spectral or high-digit tail cutoff is needed.
* For a low side B supplied by a T0 low, a T1 digit, an eligible B0 high quotient or an early B1 quotient, use `centered(4820,14336,425)` and the extra

      e_B = (μ−4)₊ + (ν−425²)₊/1700,

  where μ,ν are the first and second raw moments of B−4816. This is exactly `LastWindow.event`. The sum of these errors covers each hinge of the combined energy by `SharedError.hinge`. Before upper roundings the largest guide slope is at most L = 14,246,000 including the opening density and error, as verified in [finish.py](finish.py). Apply `SharedError.price` and `allowance`. A first and second error norm b₁,b₂ for μ and ν−157352 costs at most L(b₁²/16+b₂²/158256400). The raw numbers for 176 T0 and 1024 T1 positions are (.001734790,16.629482) and (.000000193,.011369), respectively, costing at most 4853 total. For 16 early B1 positions use (.000000772,.045476), costing at most one more. Optional B0 positions of width five or more pay their own 16-cell fees from `pooledcost/quotient/direct.md`, recomputed in [slice_check.log](../quotient/slice_check.log).
* One low side per column can always use the F0 conditional comparison when no marked estimate is used there. Let N be the number of odd inputs in the designated packed cell. Combine the scalar bounds in [the parity calculation](../coupled/side/conditional.md) with the [paired low bounds](low.md). Use `opposite.py` to check the hinge values on the same bins of eight consecutive counts, then form the upper integral curve in `sweep.paired_inputs`. For an otherwise untreated opposite side use the full cap 14,336. The following calculation also allows a weaker form of observation there.

## A low comparison with one common error fraction

This step is used on opposite sides of the unrestricted calculation. For each threshold 224j² with 0 ≤ j < 8, expand

    a_j(t) = 224 (d(t)²−j²)₊

on the 16-cycle. Let p_j be its constant plus the absolute value of its parity coefficient. For each scalar output drop all but a chosen L2 block in the modulus of a conditional nontrivial character. The exponential packing bounds of `pooledcost/quotient/middle.md` majorize those moduli pointwise by common nonnegative quantities within each of three classes, frequencies with gcd 1, 2 or 4 with 16. These use the logical g tables and colex losses in that proof, before its further Jensen estimates. Average those quantities over scalar outputs with weights w_i/224 and denote them by Z₁,Z₂,Z₄. Jensen in the actual digit squares and the Fourier triangle inequality give simultaneous bounds

    E_m(B−224j²)₊ ≤ p_j + r (224(64−j²)−p_j)
    r = min(1, .76191 Z₁ + .32433 Z₂ + .14286 Z₄).

Indeed [tensor.py](tensor.py) checks that each coefficient bounds the ratio of its class's absolute Fourier sum to the indicated positive gap at every knot. The cap supplies the case r = 1. The raw integrals of the Z quantities on the needed good event follow by the same Jensen products and offsets argument of `pooledcost/quotient/middle.md`. An active T0 slot in a carried-middle input gives (.199532,.041406,.227627) from [lift.log](../quotient/lift.log). A qualifying B0 carried-middle input uses [b0mid.log](../quotient/b0mid.log) for the number of lower planes n = 3 through 8. These statements use one chosen input before setup, with other correlated offsets retained.

An E1 cell touched by that T0 slot has the six-word comparison of `pooledcost/twosides/setup.md`. For it use separate absolute characteristics for each frequency h ≠ 0,8. Each integrates to at most

    b = ρ⁶/8 + ρ⁵¹² ∑_{j=1}^6 4^(j−16) + 11/(2q),    ρ = 2³²/q.

For each frequency take the largest ratio over knots of its absolute coefficient to the same gap. The sum of these maxima is < 1.682, hence use 1.682 b for the integrated fraction with this choice. Choice among these estimates precedes setup. The resulting raw bounds on E r in millionths are 197,974 for the T0-fed middle, 210,254 for E1, and respectively 990,867, 657,863, 426,125, 292,276, 218,818 and 173,363 for B0. They are written in [mesh.log](mesh.log).

At fixed prefix round r up to t/12 with 1 ≤ t ≤ 12, so t−1 ≤ 12r. [tensor.py](tensor.py) computes a separate set of upper prices with these nine-knot envelopes for the opposite low, with the exact zero at threshold 14,336 included. Any nonnegative slope τ against t−1 therefore costs at most 12τ E r after the price comparison. A different energy interval or image maximum may be used for each t in constructing the upper bound.

## Affine costs before averaging

Let T = (64−N)/64 and use the exact upper moments m_k of T for k ≤ 12 from [the chunk calculation](low.md) in [chunks.py](chunks.py). Class 1 uses all eight active slices. With fewer slices class 2 is the edge ⌊(171j mod 512)/16⌋ = 8 and 0 is the rest. The moment calculation averages the actual full raw extension at each fixed passing L0 choice. Its probability factors include the exceptional cost of the reduced B0 projection. [conditional_check.log](../coupled/side/conditional_check.log) checks the original single-segment counts used for comparison.

Use bins for U_H with respective endpoints h₀,h₁ and price the high pair at h₁. For the extra comparison use t as above. For any nonnegative slopes β,τ subtract βh₀ + τ(t−1) from the conditional upper price and maximize over all bins and t. This produces 129 target numbers f(N) or one constant. The unrestricted calculation uses high bins of width 25,000 through 850,000, then 860,160. The variant with the error fraction uses 50,000. In either case [ratebook.py](ratebook.py) chooses coefficients c_k ≥ 0 for k = 1 through 12, then sets

    c₀ = max_{N=0,…,128} ⌈f(N) − ∑_{k=1}^{12} c_k T^k⌉.

The floating optimizer supplies candidates only. This exact maximum makes P(T) = ∑ c_k T^k a pointwise upper polynomial for f. Therefore βU_H + 12τr + P(T) is a valid price bound before averaging, with any marked error cost kept separately. Integrate using the raw upper on U_H in [physical.md](physical.md), the preceding r bound and c₀+∑_{k≥1} c_k m_k. Choose the least integrated estimate among the available slopes, before seeing setup. A cap-only alternative is included in every case. The construction is in [universal.py](universal.py), [tensor.py](tensor.py) and [mesh.py](mesh.py).

For the sparse cases first split the middle pair into twice one side or twice the other by convexity of the unrounded price with equal weights. Do this inside the mask comparison. Either doubled side has the conditional knots from [bands.json](bands.json) according to its own full input energy U_M. For each doubled side, subtract a second nonnegative slope a times the lower endpoint of its U_M bin before computing f(N). Integrate the additional term a U_M by [physical.md](physical.md). Here the high norm s can use the larger ⌈(189/155)(.00014·8 U_H+11)⌉. The high bins and common high slopes β are listed in [ratebook.py](ratebook.py). The upper budget of U_M for pricing is rounded up to 250, then adjusted by the exact packet difference for A1 at the relevant p. [scan.cpp](scan.cpp) groups the 512 columns by the two possibilities for the next middle group, since subtracting 171 from a residue modulo 512 moves its group by 21 or 22 modulo 32. The doubled price collects 32β times the sum of group means, accounting for 16 channels and two halves of the price calculation. The two terms are averaged after the scan. [audit.py](audit.py) checks representative maximizing placements by expanding all columns individually.

For restriction to any good event, use **nonnegative** pieces. At each N the bin with all lower energy endpoints zero and t = 1 is among the candidates, and it includes image bin zero. Thus P(T) ≥ −c m_i(p_i(0)−1) on all 129 counts. Move these constant floors out before dropping event restrictions on each polynomial. The nonconstant signed powers are averaged on the full extension only. The energy terms, extra fraction and marked errors are individually nonnegative. Each can use just its own setup projection and discard unrelated restrictions. The same argument holds for the two half-prices with their weights.

## Layout choices

Use 64 groups of 16 channels. Let A be the live residues modulo eight through row 108, and d the number of these modulo four. Choose one active root row in an active slice b. All its eleven T0 slots must meet A when they lie before row 109. Mark their low groups, the groups (28+8r+v) mod 64 for r in A and 0 ≤ v < 8, and the applicable B1 group. When d ≤ 2 and one of J₃, J₄ is free use the additional row-109 window, equivalent to adding residue five for the low marks only. If neither is free, the two fixed chosen-column successes in `pooledcost/quotient/direct.md` guarantee residues 3 and 4 and B1 group 22. At d ≥ 3 no additional last-row window is needed for the calculation. The early B1 proof works throughout, using rows below 27 for group 22 or through 54 for group 23. If only rows 55–59 are available then A meets {7,0,1,2,3}. In this case group 24 is allowed if the first active slice is at least three, since all rows 55–81 are fixed before setup. Otherwise allow no extra B1 group.

With fewer than eight slices take the first active b. The F0 groups are 3c mod 64 for 32 consecutive c starting at 152 if b < 2 and 153 otherwise. Each pair of opposite groups has one such side. Use the F0 estimate only when that side lacks a marked estimate. Off the edge the proof may choose the active chunk next to a zero one in the same slot. With all eight active start at 153 and allow every slice's B0 quotients. Maximize over the eligible row and early marks in each slice, then take the smallest of these maxima since each has an active row. Treat B0 low windows of width at least five as optional marks with their fees, taking the least admissible cost at each pair of groups. All these choices and the weaker comparisons on opposite sides use the fixed input and pre-setup L0 data only. [mesh.log](mesh.log) gives the maxima over 497 eligible pairs of activity pattern and slice status at each slope.

In the sparse cases avoid the extra B1 and B0 low windows and the extra fraction. Use the same F0 side, all T0 marks and T1 marks from rows touched by an active T0 slot, plus row 109. Also mark the T1 group of the Z0 slots if they are confined to a single row. Its response is nonzero for every L0 sign choice by the lane argument in [physical.md](physical.md). Only these marks incur the common fee of 4853.

## Selection and charge

For each good prefix we have E_proposal Y ≤ cV + a_* + e with a_* = −62,000,000,000. Take e equal to the price upper sums, including marked error terms, minus a_*. It is nonnegative since the summed image-zero floors at c ≤ 8 are at least −61,812,867,840. On exceptions instead use e = S−a_*. The integrated preselection upper sums before subtracting a_* are

| Scope | c | Preselection price | Upper integral of e after rounding |
|---|---:|---:|---:|
| unrestricted | 5 | 193,704,689,984 | 255,704,690,162 |
| one entry | 4 | 137,427,906,602 | 199,427,906,769 |
| selector | 3 | 134,549,985,452 | 196,549,985,618 |

For the unrestricted calculation the good upper holds uniformly at each passing L0 choice. The density of the first passing value is bounded by the reciprocal of the true coefficient pass probability, which is setup independent. Integrating the raw L0 law restricted to those passes divided by that probability gives mass one. In the one-entry calculations L0 always passes, so the averaged A1 estimate applies there. For L1 the good nonnegative estimate costs at most 5000000001/5000000000 by `pooledcost/guards.md`. There is no selection factor on the prospective raw L2 draw.

Use selected exceptional mass ≤ 220·10⁻¹². This covers the common opening cost 204·10⁻¹², and the following raw costs times 1.000421 from the guard comparison,

    3·2⁻¹²⁸ + 218·2⁻²⁸⁹ + 2⁻²⁴⁴ + 8·2⁻¹⁹⁹ + 3·2⁻⁹⁵.

The terms respectively allow for three fixed occupied columns, T1 through row 108, last-row projection, the eight B0 high projections and the early B1 projections. The smaller B0 reduction cost is already included in the parity bounds. The checker adds 2⁻⁴⁴⁰⁰⁰ for the sparse bit budgets within the same rounding margin. For standalone sparse energy estimates only projection losses are needed, below 10⁻¹² even with the extra 2⁻⁴⁴⁰⁰⁰. Thus [finish.py](finish.py) uses the good factor times the raw price minus a_* in parentheses, plus (S−a_*)·220·10⁻¹². No estimate uses a new mask or an independently resampled setup on the reached law.

With knee k = (S−a_*)/c the conditions 2(3/5)k ≤ S, (3/5+37/25000)k ≤ S and 2(3/5+37/25000) ≤ c hold throughout. [CarryBudget.lean](../pool/modules/CarryBudget.lean) applies the checked `PooledColumns.integrate` with chord factor one half, giving

    E_reached D ≤ (1000/199)/g · (S − (15037/25000) (k − (∫e)/c)).

[OppositePrice.bound, single and selector](../pool/modules/OppositePrice.lean) check the three numbers using the unrounded allowances. [finish.log](finish.log) gives the same integer ceilings using the rounded budgets. This is an affine upper calculation for the original response. The two additional image terms and the joint target remain unresolved.
