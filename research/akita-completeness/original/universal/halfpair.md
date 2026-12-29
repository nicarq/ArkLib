# Two regions for the paired trace

Work in the original fp32 direct experiment with [pairedtrace.md](pairedtrace.md), its 62 products replaced by packed means and the same constants, branches and indicators. All statements below concern honest reach and use exactly the same proposals. No independence of a witness at fixed setup is asserted. Use [generaltrace.md](generaltrace.md) and run [halfpair.py](halfpair.py) with the same supporting checks. For the paired average of upper logs the following ceilings hold.

| Native loss | N=7 | N=13 | N=17 | N=23 | N=13 with four omitted products |
|---|---:|---:|---:|---:|---:|
| δ≤2  | 11.26 | 11.73 | 12.20 | 13.26 | 13.24 |
| δ≤5  | 11.29 | 11.76 | 12.23 | 13.29 | 13.27 |
| δ≤15 | 11.38 | 11.86 | 12.34 | 13.41 | 13.37 |

Here δ is the larger native rank loss from 1024 on the two big signs. The premise in each line is a marginal uniform field comparison on Y[65:109], where Y is T₁, before L1 selection. It suffices separately on each sign to have the following rank test. Define d₂₅₆ as the larger rank loss of T=T₀ relative to its **actual** rank on restricting setup to slots [256,2560). Thus d₂₅₆ is no larger than the corresponding d for [640,2560). The tests

    δ≤2 and d₂₅₆≤95,    or    δ≤5 and d₂₅₆≤63

suffice without any further native hypotheses. For the final line δ≤15 the Y premise also follows from the 45-product comparison in [damaged.md](damaged.md), with its own exclusions. In particular that line applies with N=7 over all its permitted exceptional sets, including when all fifteen damaged native products are zero.

As in pairedtrace.md, N counts marginal lists of T₂ at density 1.001. The column with four omitted products requires only N=13 such lists on the **other** 234 products. It applies on [widephase.md](widephase.md) via [mergephase.md](mergephase.md) without any use of residue29.md or any assumption on the remaining four images. Simply delete the 62 products of the replacement set from the lists. This is a trace estimate and supplies no outer integration, eigenvalue constraint, admission or subsequent range estimate. The earlier joint price <2⁻¹³⁹ in generaltrace.md applies in addition to the image and other stated exclusions.

## Marginal proof

At fixed T the projection of setup directions to the first 256 big slots is a module of codimension at most d₂₅₆ on each sign. Indeed its defining equations are the T effects modulo the attainable image outside the prefix. Add rows 65 through 108 in order on this kernel. Row 65 contains at least eleven whole native products, each other row at least 22 by generaltrace.py. At a step with j prior rows, condition for the purpose of pricing failure on all T readings outside the present whole products. This fixes all earlier row multipliers including any shared partial products. The possible projected new rows causing failure lie in a fixed span of dimension ≤d₂₅₆+j per sign. At most this many determining positions, with ≤8²⁰⁴⁸ choices per position, specify the entire short row by the sign injectivity in [marginal.md](marginal.md). Such a row determines its k whole products, whose conditional atom is bounded by q^(−2048(k−δ)), using linear rank on both signs. The check gives

    2·32767(k−δ) ≥ 6144(d₂₅₆+j)+512.

Thus the first two rank tests need only 88·2⁻⁵¹² charge by union, fitting the earlier budget. On all surviving leaves at fixed T, the 44 Y readings are jointly free by projection of the uniform setup fiber. No other setup or subsequent readings are retained.

## Two regions in the W argument

Use [schurtrace.md](schurtrace.md), conditioning on the C masks exactly there. Use two consecutive regions of columns with fixed chosen D masks **throughout each region**. On columns [0,576) retain only rows 24 through 28, and on [576,1024) retain rows 23 through 28. Indeed the T₁ index at row b, column j is floor((1024b+j−15808)/128), lying in [65,109) on the named cells. Although row 29 at the first 64 columns also uses these products, we discard its whole characteristic on the first region. A common mask across columns would prevent discarding the other entries of this row alone.

Use Hölder with weights 9/16 and 7/16, both before the mask argument and again over its nonnegative Fourier majorants on the prior. No independence across regions is needed. As in [cohort.md](cohort.md), for a Fourier tuple take absolute characteristics at the fixed X₂ history, and drop all unselected rows. On the joint grid the retained physical cells use disjoint independent groups of balanced digits. This holds even within a partial Y product by the digit layout after extension. Thus each selected mask row contributes ≤√a where a is its second moment on this region, and the five or six factors multiply. The grid factor and 1.01 selection allowance together cost less than exp(.013). Use [sharpfull.md](sharpfull.md) for both estimates with p=1/8.

Explicitly write J(d,n,t) for revised(t,d,n,1/8)/1000. At weight w let t=1024s/(576w), s=.096·54.25/10⁶. The log price is at most

    .013 + (9/32)(J(2,576,Rt)+J(3,576,t/R))
          + (7/16)J(3,448,1024s/(448w)),

where R=.83 at w=.58 and .79 at w=.62. This is the same power-series Cauchy inequality as in cohort.md. The two weights for the center branch are (w,h)=(.62,.38) through bin 20 and (.58,.42) thereafter. Their sums are one, so the outer image Hölder step is absent. For the second branch take (.58,.28) then (.58,.38), using the image comparison at double slope as in pairedtrace.md. At δ≤15 every interior row still has a whole active product, so the same 1252 million and 80.3 million bounds apply. All other energy bins and Schur integrations are unchanged.

## Deterministic images

By Stock.representative the minimum possible value of the integer representative at radix 16, eight planes, is 1+7∑₀⁷16ʲ−q. This exceeds −8∑₀⁷16ʲ by 99. Thus the all −8 digit word is impossible, and the maximum sum of eight squared digits of one word is at most 497. The packing weights are the same across all eight cells, for a cost ≤224·497 per product. If four of the 238 unknown products are missing from the marginal comparisons, retain their mean charge in the center branch. In the second branch charge twice their excess over the same mean. Thus the paired average increases by at most

    4s (224·497 − 8·4816).

Use the same N-list price for the remaining image deviations since expanding 234 to 238 in the independent centered grid upper bound only increases it.
