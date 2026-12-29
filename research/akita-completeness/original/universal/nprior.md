# A sharper global moment under the weak lift

Use nweighted.md through its analytical comparison, including its actual Stock.foldParts layout, positive comparison before L2 selection, either donor assignment, endpoint schedule and all common exclusions other than the replaceable raw-X₁ spectral screen. The root request, ordinary point and returned proposal are arbitrary subject to the weak lift of suffix.md. Use the actual passing histories and prospective L2 masks. The definitions of Z and the two profiles are unchanged. This replaces the global retained measure and its bins.

Run ncmid.py, nprior.py and ncert.py after the nweighted, nmid, ncurve and nswap checks. The scripts use the same Decimal arithmetic as nweighted. Each listed entry is an upper bound on log₂ E[1_retained 2^(sZ)]. One restriction works simultaneously over all displayed slopes of one profile and assignment, with omitted mass <2⁻¹⁴⁶ charged on bounded events before tilting. Include L2 stopping separately.

    profile 1 (4,1.5,.75)
      s    100  150  200  250  300  325  340  350  360  370  380  390   400   410   420
    bits  1.51 2.24 3.02 3.85 4.76 5.26 5.57 5.78 6.01 6.27 6.87 9.28 13.26 17.48 21.71

    profile 0 (1,1,1)
      s    200  300  400  500  550  575  600  630  650   675   700   725   750
    bits  1.97 2.88 3.89 5.01 5.63 5.97 6.32 7.06 9.87 16.02 22.40 28.78 35.16

## Earlier bins

Keep the common observations of nweighted.md. All new prior tests are evaluated without the L1 point. Marginal bounds drop unrelated good indicators. The large T₁ products outside a mean row retain their separate-marginal estimates fextra. Use p=(i+4) log 2 at even prior index i.

For the high Z₁ result keep wc, the histogram of maximum weights w_c per column among its sixteen high cells. On the raw T₀ part use the lane estimate of rawcaps.md with this dependence count. On each of the 11264 raw slots and each residue modulo sixteen a signed frequency evaluation has squared magnitude ≤106260 and expectation ≤3300. The latter follows by adding the squared mean bound 106260/64 to (√(128·21/4)+8)², using full independent lower letters and at most sixteen distinct bounded top letters. Different lane residues use distinct original words. Slots in one class modulo three use disjoint words because their starts are at least 24 planes apart, each slot uses eight and each word spans eleven. Use Hölder across the classes. At t=10⁻⁶/max w the log moment of the raw weighted squared sum at one frequency is at most

    Σ_c 44·3300/(3·106260) [4(exp(3t w_c·106260)−1)+12(exp(6t w_c·106260)−1)].

Here each lane has its true weight one or two. The cap rawX adds 122 and divides by t. The frequency union costs at most 128 exp(−122). With the 66 other slots per column the squared operator ceiling X follows by the signed transform after enlarging each column weight to w_c and taking the squared Frobenius norm on each frequency block. The same rawX bounds the squared operator on the 43 entirely raw mask rows 66 through 108 by the identical frequency calculation on a subset.

For the raw trace again enlarge to w_c. All grid digit squares have mean at most 5.5 and range at most 16, including the top. Each independent original field word contributes to eleven digits. The bounded-variable inequality with Hölder factor eleven yields an energy bound

    5.5·44·3584 Σ_c w_c + √(122·11·16²·44·16·416 Σ_c w_c² / 2)

at cost exp(−122). Multiply by 128 for rawtrace. For every other slot use the actual output weights on the sixteen high cells since every entry has square ≤16 at every shift. This charges 16·128·224 times the sum of these weights per nonraw slot. Thus T bounds total trace using 66 such charges. For the excess above rawX use native, the same expression with 67 charges, since all rows except the 43 entirely raw ones have that trace bound. This latter split is by entire input masks, giving positive summands on the output side even though partial rows change type with the column.

Use both the full determinant chord of nweighted and the two-segment chord on [0,rawX], [rawX,X] with trace above rawX at most native. In evaluating 1−h rawX/X widen by 10⁻²⁴ in each direction, more than the arithmetic error. The fresh mask failure at y is ≤exp(−p). On true passage apply the same high rounding inequality as nweighted to actual cell weights. The high cells contribute trace at most 224 high and operator cost at most 112 high as before.

## Ordinary plane order

Use the 244 unaffected columns c in cyclic order 141,…,255,0,…,128. Fix the prospective L1 mask table and nonraw data used there as in damping.md. Every column uses its 44 entire raw slots and translations independent of the varying grid. The omitted columns remove all arbitrary A₀ upper dependence. Reveal digit values only when their slot is processed. A word touches at most three consecutive global slots. Its visible slots are processed in increasing slot order, as the cyclic cut at 141 is preceded by twelve omitted columns. If a lower digit becomes visible after an earlier column used that word, no top or higher digit could yet have been exposed. Conditional on the past the hidden lower digits are independent complete uniforms, the last digit still has four lifts according to the lower sign, and different words remain independent. Condition on earlier revealed letters alone. Integrate products starting with the last column.

The characteristic estimates of damping.md on any one cell remain valid conditionally. If the top is used, the probability of having to reveal a prescribed live set in the highest-nonzero calculation is bounded by the same power of 1/8, since all low positions strictly above its least index are still unobserved. Otherwise the lower digits are independent. The mask-only diagonal, overlap and binary estimates are unchanged. Within a column Hölder over its sixteen cells suffices, so the whole-plane moment uses exponent 16 instead of 48. Treat the two planes separately.

The singleton refinement of nmid.py needs a modification. For x=πh/256, h=1,2,3, let γ=cos x cos(2x) cos(4x). In the recurrence of rawlinear.md for the tilted sign ratio r start with the actual prior lower-sign probability a (possibly zero or one). Alongside the recurrence advance a by its untilted version. The error |r−a| stays at most

    e = [tan(4x)/2 + ((1+x)/γ−1)/8] / (1−1/(8γ)).

Indeed the first term of each recurrence differs from 1/2 by at most tan(4x)/2, the inverse normalizer differs from 1/8 by at most ((1+x)/γ−1)/8 and 0≤a≤1. The tilted reciprocal has modulus ≤1/(8γ). Consequently the top contributes at most cos x cos(2x)(1+2e sin x), since |1+(exp(2ix)−1)a|≤1. The further term (1/(8γ))¹⁰ in ncmid.py widens e. This bound dominates the usual lower-letter factor. At frequencies 4 through 14 use damping directly. The top-count tests and centered derivative calculation of nshift.md give the following conditional constants.

    grade    max top taps    singleton u    quadratic denominator v
     45          213            .893              16605
    100          254            .968              26356
    180          298           1.056              48299

The centered cost and ordinary uncentered cost are both valid. The script takes the lesser. The test includes the top-count bounds with the mask grade. Unioning over 512 choices gives ≤2^(10−g) at grade g. Use grades through the first g≥i+13. Failure on the last costs ≤2^(−i−3). For a middle test reached at grade 100 or 180 the mass before integrating its uniform grid bound is ≤2⁻³⁵ or ≤2⁻⁹⁰, respectively, since the preceding grade failed. Hence the three offsets on p are 2,−33,−88 bits, allocating exp(−p)/4 per grade. The first frequency uses μ=57 and one extra bit, the other 63 use μ=17 and seven extra bits. The residual .001 covers the small density costs as in nweighted. Apply the low test without a grade split.

## Affected planes

For the 192 affected low cells use Hölder over individual cells and the marginal replica density of nshift.md. For the 192 middle cells use 48 groups, each with four distinct columns paired at the same cell offset. Partition the twelve affected columns by residue modulo three. At any fixed orientation of sixteen sites per cell the four-column test uses 64 sites. They have distinct digit positions by the residue and column indices. Apply the Cauchy replica of nfixed.md with rows 66 through 108, using all 64 Hölder positions in rawlinear.md. Other masks, including the one whose multiplier reads A₀, are discarded in characteristic magnitude before integrating the grid. The tensorized attenuation and linear cost 1.51 times the absolute slopes hold jointly on each orientation. Hölder over the eight orientations yields the usual middle cost with k=8 and β=1.51 per cell, additively across the four cells, by Gaussian integration. Finally apply ordinary Hölder over the 48 groups. Neither test uses a conditional law given the regular tests. The weighted doubled spectral upper bound, or the deterministic quartet cap if smaller, is mix. These cells are still included in the exceptional trace at full cost.

The prior union fits 2⁻ⁱ. The raw spectra, high response, two ordinary planes and two affected planes each cost at most exp(−p), and the last grade costs at most twice this amount. All other earlier trace and fixed-grid screens of nweighted remain. Replacing the old raw spectral error by 129 exp(−122) in the global exclusions still fits its omitted-mass budget.

## Bin integration

Keep the endpoints of nweighted. On a pair i,j write r=i+j−4. Use the positive spectral splitting of nswap.md with ratio δ from ncurve.md on the two E masks only. Thus o=a+b+ceil(δc), T=t+ceil(δu), V=v+ceil(δu) bound operator, trace and trace excess above a. The determinant uses the two chords as in ntilt.md with prefactor K² once. Denote its upper natural logarithm at tilt y/(.525 o) by C(y), including that prefactor. Use the same fixed y for all slopes on this pair and retain

    y ‖Aξ‖²/(.525 o) ≤ (162−r) log 2 + C(y).

The finite choices of ratio and y in ncert are made on the bounds alone. The cost before multiplying by the pair mass is exp(C(x)) at x≤y or exp(C(y)+(x/y−1)[C(y)+(162−r)log 2]) otherwise. Here x rounds .525 o s·10⁻¹² log 2 upwards. Dropping r≥162 and missing indices has the same earlier budget.

On the unrestricted dominating experiment the prior and endpoint indices are independent after dropping other indicators. Assign any missing index to the final bin for its variable when bounding the retained integral. Replace the conditional costs, setting zero on discarded pairs first, by their two-dimensional running maximum. This increases costs and makes the table increasing in both arguments. Either index is dominated by the law with atom 3·2⁻ⁱ at each even i starting at two and with the last atom enlarged to 4·2⁻ⁱ. This follows from the survival bound at the previous index. Apply the domination twice and include the common 1.10 as in nweighted. No independence after either test is used.
