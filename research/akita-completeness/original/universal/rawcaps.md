# Operator bounds before the L2 masks

Use the weak lift and positive comparison in [rawlinear.md](rawlinear.md) with all earlier exclusions of [allseed.md](allseed.md). Write A_R for the width-128 mask-to-response map of any subset of X₂ rows, with output multiplied by √wᵢ, wᵢ=1 for 4|i and 2 otherwise. E_R is their actual physical energy, so tr(A_R A_Rᵀ)=224 E_R. Split rows 0:12 as Z, rows 12:16 as O and 16:30 as D. The operator and energy caps of [generaltrace.md](generaltrace.md) at D remain in force. In addition this note gives

    ‖A_O‖² ≤ 3170·10⁶,   E_O ≤ 41.8·10⁶,
    ‖A_Z‖² ≤ 112 H_k + S_k,   E_Z ≤ 58·10⁶ + H_k.

Here (H_k,S_k) are bins()[k−1] in rawcaps.py, 1≤k≤110. Use the first successful k. After fixing the first 640 big positions, D₀ and substituted B₀ and working on the T₀ grid with prospective L1 masks, the surviving mass at index k is at most min(1,exp(1.694−k)). No late raw T₁ positions are used by the bins. No conditioning on a successful rank test is used. The estimates hold with the same Y₉,V prefix retained as in tilt9.md. The physical positions of the three Z₂ digits in X₃ are distinct. Nothing here groups different digits into a single X₃ column.

Add at most 2^−142 to the earlier losses. All indicators introduced here are functions of observations preceding the late readings in the signed calculations of allseed.md. The desired operator bounds can therefore be required on the original paths first. The more specific auxiliary restrictions may be imposed on the positive earlier comparison, on the same earlier observations and with the costs stated here. If a given comparison uses the auxiliary T₀ grid, impose these tests on the grid in the positive integral, never by changing the law of a signed Fourier term. In particular the digit and highest-nonzero tests below also make sense on every true centered word.

## O and the opening part of its projection

Use the [prioropen.md](prioropen.md) marginal with the 43 rows 66:109, in place of the 30 rows 66:96. Use one arbitrary class, and do not need to retain its low values. The very same recursion applies for all 43 rows, because it checks every alignment modulo eleven, each choice of Boolean axis, and ensures selected digit groups stay within a single row. The rows added here are entirely raw in X₁. For that marginal it is enough to avoid the stated class's low columns. The sum of divergence budgets increases by 43/30, leaving failure <2^−195. No actual opening is asserted fresh after conditioning on Z₁. Use this marginal just to pay for three indicators on those 43 openings. Write J_t for the projection L of the mean of the 32 cells of opening t.

* Physical energy over the 1376 cells is at most 7.6 million.
* At each odd frequency the sum of squared evaluations of these cells is at most 1376·22500.
* Σ_{66≤t<109} ‖J_t‖²/32 ≤ .25.

On the independent grid apply Chernoff at .0004 on letter energies, then at .0001 on the frequency sum by highraw.md, and at 60 on each squared projection using the n=32 Gaussian bound of maskaverage.md. In late() the three pre-density bounds are each below exp(−110) per test. The comparison and grid density cost below two includes the T₀ grid, stopped dominance and the new 43·512 field words. The opening conditions are discarded after use in any other marginal.

The remaining 67 openings occupy 2144 radix-16 cells. The 576 other cells in O come from the first five early products, charged at 687165 energy apiece and 128·22500 per frequency by their uniform or zero marginals. These are already covered by earlier tests. For the frequency bound use [suffixcap.md](suffixcap.md) on the 2144 cells and twice the maximum frequency sum for the rest. For the energy use 14336 per such cell. This proves the O caps.

## The high Z₁ bin

Proceed on the T₀ grid and use the energy cap 1250·10⁶ on X₁ in earlytrace.md. Write A for the weighted map from the 110 prospective L1 masks into the width-2048 integer response. The stride 16 preserves all weights, so tr(A Aᵀ)≤128·1250·10⁶. We also impose ‖A‖²≤52100·10⁶. To justify this, at each of 64 odd conjugate representatives of the signed transform of size 128 use the sum of squared evaluations over all input slots and 16 residue lanes, with the output weights. This bounds the operator squared by the Frobenius bound on the frequency block. On any lane, a real length-128 vector of magnitude ≤4 has squared evaluation at most (4/sin(π/256))²<106260. Indeed the projection in any direction is bounded by four times the sum of absolute cosines with spacing π/128 modulo π, at most 1/sin(π/256) by summing the 128 consecutive phases in one closed semicircle. Use this bound on all 66·256 non-raw slots, with lane weights summing to 28 per slot.

The remaining 11264 slots contain raw T₀ digits. Each lane has mean letters of magnitude ≤.5. The centered sum of its lower taps has second moment ≤128·21/4 by independence. There are at most 16 top taps, independent of one another at distinct words, each of variance ≤4. They need not be independent of the lower taps. By the triangle inequality and adding the squared mean as above, the total second moment of the evaluation is at most 3300. Different residues of a slot use disjoint words. Number the slots in the strip from zero and split by residue modulo three. Slot i occupies planes 8i through 8i+7. The next slot in its class starts at 8i+24. Two planes of one word differ by at most ten, so all lanes in one class use disjoint words. Two classes would fail this check because planes 23 and 32 share a word. Use Hölder with cost three and count the four weight-one lanes and twelve weight-two lanes separately. At t=10^−6 the log moment for all weighted raw squared evaluations is at most

    (11264/3) (3300/106260) [4(exp(3t·106260)−1)+12(exp(6t·106260)−1)].

This is the chord of the exponential on [0,106260] for each lane weight. It gives tail ≤exp(−220) above 1750·10⁶ per frequency. Combining the two parts gives the cap in operator().

At fixed X₁ satisfying both tests apply the directional mask proxy and the determinant chord to the raw weighted energy at tilt u/(.525·52100·10⁶). Its log cost is at most −1.54 log(1−u). On passage bound b times the high Z₁ energy by the weighted raw energy plus 917504 hconst(b), exactly as in earlytrace.md. The resulting H_k in hbound(k) fails on mass ≤exp(−k), using a deterministic choice of the best b and the same deterministic last cap. On a quartet the sum of squared odd evaluations of these high cells is at most 64 H_k by conjugacy and Parseval, since no quartet contains its conjugates. The operator charge is ≤112 H_k by suffixcap.md.

## The two lower Z₁ planes

Use [center.md](../terminal/center.md) through its highest-nonzero and sign exposure, paying its <2^−154 earlier exception. Condition on that information I including the L1 masks, excluding the actual A₀ quotient. Keep only the 244 columns other than 129 through 140. At every scalar, conditional on I, the centered low and middle digits have sum of their two one-dimensional proxy bounds below 58, by charge(). In particular for any pair of real coefficients (a,b) their centered linear combination has proxy at most 58(a²+b²) by Hölder. The absolute conditional means are ≤.501 and 1.93 respectively. The expected sum of digit squares is ≤50.191. In operator() these last assertions follow by Fourier inversion with the same 820 uniform taps and the bounds in grid() of center.py. The first two use the centered digits whose uniform means vanish.

For the energy, expose both digits of a scalar together as a function of independent letters given I. Each letter participates in at most 31 output sites. The sum of the two digit squares lies in [0,128]. By Hölder over the letters with factor 31 and the bounded-variable exponential inequality, at failure ≤exp(−110) the energy is at most

    3904·224·50.191 + 192·2·14336 + √(110·31·3904·416·128²/2) < 58·10⁶.

The second summand charges omitted cells at their maximum. There are 3904 cells per retained plane, 192 omitted per plane and squared weight sum 416 per cell.

### Spectral contribution of the lower planes

The old spectral calculation applied an eight-part split to a four-vector and scaled the variance by 8². It also divided the log determinant by this 8², which does not follow from Jensen. Discard that argument. The energy bound above does not use it.

Work on the T₀ grid after dropping the earlier stopping and auxiliary indicators for the purpose of charging this exclusion. Keep the root proposal, fixed prefix and substituted B₀ and D₀ readings. Use a fresh L1 proposal and the integer response. The 244 big columns in this calculation miss the affected range [129,141), so no varying A₀ term enters. Here we do **not** condition on the highest nonzero digits.

Use [the damping calculation](../l3/damping.md) for all 512 choices of the pair index j, on this same L1 mask. For the sites in any one cell its characteristic estimates use only the 44 full T₀ slots of its big column. At index k=1,…,110 take the first available grade g with (g−9)·.693>k+1.10. The union over j costs less than exp(−k−1.10). Use middle groups of size r=4 through g=45 and r=2 thereafter. The size-two estimate also holds at g=150,180. The diagonal and off-diagonal inequalities in damping.grade_check are checked at every grade. For r=2 only displacement one is needed. The large-frequency proof already covers these groups. For the remaining frequencies group() here checks

    43ʳ exp(−196 αᵣ/r) + 256ʳ exp(−76) < exp(−25.8).

For each odd frequency n=1,3,…,127 use μ=57 at 1 and 17 otherwise. Take β from group(), using the simultaneous bounds for every support size 1,…,r in [the single-frequency calculation](../terminal/projection.md#the-eight-middle-cells). For a single physical cell let L and M be the squared evaluation norms of its low and middle parts. The upper log prices are

    ln E exp(L/c) ≤ l(c) + 10⁻⁷,
    ln E exp(M/d) ≤ m(d),

where l(c)=ln(c/(c−4760))+μ²/(c−4760) and m(d)=projection.middle(d,1,μ,8/r,β)/8. Here the .002 inside middle() supplies .00025 per cell. It covers the residual 16 exp(−25.8), and it also covers the displayed 10⁻⁷ for L since all trial c≤38000 and d≥25000. This amortization is made after multiplication by c and d. The low density bound follows from the eight-site comparison in each of sixteen residues. No joint low and middle density is assumed.

At fixed masks each field word contributes digits to at most three big columns since eleven planes span at most three eight-plane slots. Each column has sixteen contributing cells on one plane. Thus at most 48 factors read any independent word, counting just one plane. Successive Hölder on the individual independent words with unit fillers gives a product of 48-norms. Apply this to each plane, and ordinary Hölder with weights c/(c+d),d/(c+d) to combine them. For the sum W over all 3904 pairs of squared evaluations of the two planes we get

    Pr[W > 3904(c l(c)+d m(d)) + 48(c+d)p] ≤ exp(−p).

Indeed use the positive tilt 1/(48(c+d)), including the preceding allowance for the small density errors. Choose any pair c,d in the script's finite lists and then minimize the bound on W. Use p=k+1.10 for n=1, p=k+5.25 for the other 63 frequencies. Including the mask failures costs at most exp(−k) since 2 exp(−1.10)+63 exp(−5.25)<1. Finally double the larger ceiling for W and add (7/4)·384·818745 for the omitted cells by [the operator inequality](suffixcap.md). This gives S_k. The resulting test reads only the lower-plane evaluations and can be imposed before the late raw T₁ integrations. The removal estimate is on the positive earlier measure.

## Accounting

The inequality at index k jointly for the high energy and lower spectral cap fails on mass ≤2 exp(−k) intersected with the earlier tests, uniformly at the prefix. Thus k>1 has the stated mass by failure at k−1, with no independence needed. A path missing all 110 tests can be discarded at cost ≤2 exp(−110). Include the prior center screen, the frequency and energy exclusions and the earlier factors. In total the new earlier loss is below 2^−142, since 140 exp(−110)+2^−153+2^−194+128 exp(−220)<2^−142. The generaltrace.md, tilt9.md, clipb.md and allseed.md losses are separate. All exclusions are on original bounded events, charged once before any exponential weight is used.
