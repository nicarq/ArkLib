# The five-row L4 estimate assuming only native surjectivity beyond slot 639

Use the [original ideal process](../Challenge.lean) at a fixed request and returned root proposal. Suppose the native image T is onto on big slots [640,2560). For the [five-row design](imagehash.md) impose p₃≥1/40 and the two matrix tests of [pairedshape](../terminal/pairedshape.md), with the same measurability requirements. The joint mass of p₄<1/40 then has the [allseed](allseed.md) estimate **below 2⁻¹³⁰** with its specified prior exclusions. This removes the entire additional prefix lift through the root opening and upper products. No T₃ image comparison test is imposed. The result does not price the matrix tests, the earlier admission condition or inputs failing the native hypothesis. It does not imply uniformity of the complete 45 products through the suffix, which can fail by [lowcarry](lowcarry.md).

Use [pin4](pin4.md), [trimseed](trimseed.md), [tracecut](tracecut.md) and their checks. Run [sumseed.py](sumseed.py) and [freepair.py](freepair.py) with the earlier checks of [allseed](allseed.md), [noM](../terminal/noM.md), [cut12](cut12.md), [fixedpair](fixedpair.md) and [affinepair](affinepair.md). Use universal, terminal and l3 on the Python path in that order. This is a written proof with arithmetic checks.

## Order and exclusions

Use the two comparisons of fixedpair. The first corrects the second B₂ before the 62 high products and preserves all 4096 setup cells of T₃. Use [imagehash](imagehash.md) at the same first B₂ key marginal, with donor rows 6,7,8,10,11. The 40 products and that first B₂ are thereby priced together. The change to the high corrections in fixedpair does not affect the simultaneous Fourier bound, which uses the unrestricted key marginal after dropping the unneeded indicators. The twelve-opening step preceding these comparisons uses cut12. Use the quantitative comparison on M=[208,224) of fixedpair, which retains the first 256 big slots in the row-18 case. In that case Z below is known through the M integration. Otherwise the M branch uses no tilt. As in noM, keep all indicators until their consequences have been used in each factor. In particular use neither L2 endpoint data nor any T₂ observations other than Y₉ in the response integral. The system of prior restrictions in pin4 uses just the earlier data, including Y₉ and V.

Write Z for the total physical energy of the 48 T₃ products on Z₂ and V for the eight T₃ products on row 9, with x their total energy. Use the two response branches of noM. In the positive integral apply the prospective L1 and L2 dominations and the same integer extension as [seedprice](seedprice.md#removing-the-l2-range-indicator). Keep the true upper and late values. Use the Z comparison below at every positive tilt of Z. On the untilted branch only the constant estimate is needed. The extension of the high response digit in Z is unbounded, whereas in the physical response energy it is reduced modulo 16 and balanced. These agree with the actual digits on passage. Drop the L2 passing indicator before any signed expansion. The high and phase comparisons use the caps as in tracecut. In the signed comparison keep only the prior indicators of pin4, including the original required C-bin tests, and remove the restrictions involving Y values. The mask and point weights have the same status as in allseed.

At Z tilt r≤.000201 and x tilt v≤.000224, center each product energy by 115248 and center the physical L2 response energy by 1024·9632. Its rate σ is at most .096·54.25·10⁻⁶/.88. Thus the factor excluding the Z exponential has absolute value at most

    exp(σ·1024(224·192−9632)+.000224·8(224·1540−115248)) < 2⁸⁸⁷.

For a fixed nonzero additive character of the 48 outputs the absolute integral before this deterministic weight is bounded by 2⁻²¹⁰⁰. More precisely, with the weight present bound the integral by 2⁻²¹⁰⁰·2⁸⁸⁷, using the periodic calculation of fixedseed in the low rank case, which already allows the indicated σ. This is [pin4](pin4.md) for d≤65000 and [trimseed](trimseed.md) otherwise. Both estimates use the **same prior indicators** before Y and no restriction on the actual rank of the late readings. They also work with σ=v=0. They do not assert an estimate for arbitrary weights bounded by 2⁸⁸⁷.

## A single polynomial on the sum

Put B=48·115248, W=48·224·16206, M=550000 and n=118. By the single-word Fourier bound of seedprice, Z−B has Wiener norm at most W. On independent uniform extended grids the absolute moment of (Z−B)/M of order n is below 2⁻¹⁹⁰. Indeed with h=.000405 use

    |y/M|ⁿ ≤ (n/(ehM))ⁿ (exp(hy)+exp(−hy))

and the two centered grid moments at h and −h given by upperword in tilt9.py. The total is 1536 singleton and 4608 double-weight words. The integer upper bound in sumseed also checks the moment times exp(.000201 M) is below 2⁻³².

First charge the event Z>B+M on the reached measure, separately from any response interpolation. On the common good prior use the nonnegative power ((Z−B)/M)ⁿ. Its constant character costs the uniform-grid moment at density η^(48·128), η=2³²/q. Its Wiener norm is below 2⁹⁸¹, so the nonconstant terms cost below 2^(981−2100) by the unweighted comparison. This totals below 2⁻¹⁸⁰ before the harmless prospective factors. On actual paths Z is known before L3 selection. This is an absolute exclusion on those paths. When keeping the cutoff for the weighted comparison, it is constant through the donor and binary integrations on the response branches carrying Z. It can be dropped from the other factors, including the M branch when it does not retain Z. No conditioning on this cutoff occurs in a signed calculation.

For y=Z−B≤M, majorize exp(ry) by

    G(y)=Σ_{j<n} (ry)ʲ/j! + exp(rM)(y/M)ⁿ.

Taylor's remainder gives the bound including y<0 since M>0 and n is even. G is nonnegative everywhere, also above M. After applying this inequality discard the cutoff on the positive integral. The polynomial has Wiener norm at most

    Σ_{j<n}(rW)ʲ/j! + exp(rM)(W/M)ⁿ < 2¹¹⁴¹.

Expand now on the actual field product outputs. The full nonconstant cost is at most 2^(1141+887−2100)<2⁻⁵⁰. The constant character is at most the independent centered exponential moment plus 2⁻³², at the same density as above. Indeed the truncated part is everywhere below the exponential, by the sign of the remainder. Use nonnegativity of the whole polynomial for the grid extension. The centered independent exponential moment is at least one by Jensen. This argument needs no independence or simultaneous projection of the 48 readings.

## Finishing the price

Use tracecut on the constant term. The additional relative factor from the V integral is at most 1+2⁻³⁹ times the centered independent grid price of tilt9. The uncentered prices are restored in noM. Each centered comparison factor is at least one, including the upper bounds for the centered response integrals before outer powers. Hence the additive errors above, the aggregate-cap and late-reduction errors, and the relative errors fit the extra 10⁻⁷ per response integral and the external allowance of 10⁻⁶ nats in noM. No exponent multiplies a prospective test failure charged on the original paths.

Use the noM allocation without changing any weights, including the credit for the ten structurally zero products when all nine F rows 20,…,28 vanish. In its calculation replace 8.48 by 8.70. The new negative log is above 90.15. The absolute charges of pin4 and the energy cutoff fit in the additional 2⁻¹⁴⁰ there, alongside the unchanged donor Fourier and prefix charges. The earlier generaltrace, image, mask and other exclusions follow the same accounting as in allseed. The later tests on the two matrices are still required.
