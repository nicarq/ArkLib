# Two or four repeating packets

In [fmissing.md](fmissing.md) allow a repeated list of P=1,2,4 arbitrary packets instead of one repeated packet. All 1024 native blocks are still equal. Use the same arbitrary query. Replace the packet conditions by the following six linear tests at the returned root proposal **before sampling setup**, keeping the measured test in [fcharge.md](fcharge.md). Its joint L3 exhaustion bound still holds. These are sufficient conditions with an unpriced complement.

Write F for the first fifteen T₁ equations, fixed by the input and root proposal. On each set J below require that the F equations and the indicated sums by residues modulo eleven be jointly onto, over each large sign. In the first three cases use total sums (26 rows together). In the last three use separate sums over positions below and above or equal to 128 (37 rows together). All coordinates outside J are zero. Let v=j mod 64.

1. [32,120).
2. [0,128) restricted to v mod 8≥4, excluding v in [14,22).
3. [128,256) with the same restriction.
4. [4,256) excluding [40,88), [128,195) and [216,224), with j mod 4 in {2,3}.
5. [32,256) excluding [80,88) and [216,224), excluding v in [36,44).
6. [32,256) excluding v in [22,26), [27,43) and [47,53).

For P=1 all six tests follow from the first Fourier test of fgrid.md, by the connected graphs in [fperiod.py](fperiod.py). In general the first sixty X₁ rows are fifteen shifts repeated four times. The root response has period 5P, so the digit stream has period 30P dividing 120. Every exterior correction at +660 preserves both periods 5P and eleven. Always use this distance, including in the changes of upper.md and outer.md. Those changes cancel separately at distance 120 on the fixed rows, so their upper- and opening-defect prices and the omission argument are unchanged. The first test permits arbitrary F changes preserving the split sums on both halves, before restoring Q and D₁, just as in fmissing.md.

The second and third tests supply the inactive-band corrections in fimages.md, now restoring F and the eleven sums directly. Both boundaries are still imposed separately. The fourth through sixth tests supply the three correction graphs in flate.md, restoring F and split sums before paying for the possible suffix constraint. Its high-band assertion uses [sixlate.md](sixlate.md). The first test allows arbitrary V changes at fixed F via changes on [32,120) with compensations at +660, and imposing F[60] then leaves at least ten directions. In the notation of sixlate.md the coefficientwise root restrictions hold because the changes compensate at identical response slots. To obtain unrestricted V⁰,V¹ through F, first vary each half directly and restore F by the first test. No rank assertion on the five T₁ values at rows 60 through 64 is needed.

## Last pair of formal products

The two B₁ rank tests through the early group outputs need changes from [fprior.md](fprior.md). For the last pair use slots

    J=[88,96) ∪ [104,120)

with opposite increments at +120. Balance the increments on J by residues modulo eleven, leaving thirteen free positions. All T₁ and Q are preserved because of the fixed-row period and the separate periodic cancellations on each half. The opposite positions start at 208, beyond the suffix. The last two B₁ slices on J have distinct phase-and-offset identifiers, and when the opposite positions are read they use other identifiers. Indeed those in [208,216) use phases corresponding to rows 81 and 108, and positions at or above 224 are not read. On the full Y grid fix all but the identifiers on J. The resulting 104-chunk rank calculation of fprior.md applies with exactly the same D₁ and group restrictions and price.

## First pair of formal products

Use the 80 positions [40,120) as in fgrid.md. Instead of the graph, impose at most 26 large equations consisting of F and the eleven residue sums. This preserves T₁ including both boundaries. Impose also the full formal product with Z₁ to preserve Q, the full formal D₁, both last B₁ slices, and the at most ten early low group products. Their additional scalar cost is d≤2047+511+1022+1280=4860 since the reduction of the first product is already fixed. All maps are fixed over the F comparison. The F grid still enters as fifteen copies of eight big slots, so the two coefficient indices at j are j and j−24.

For a dual of joint rank r<256, the Laurent-pencil argument of fprior.md still gives the exact kernel of independent divisibility by the degree-r common form on every length-256 chunk. That argument uses only a strictly subfull joint rank. If 64≤r<256, the one-large-slot remainder map has rank 8r. Apply the two-sign information-set argument of suffix.md to the big equations, then the scalar restrictions. The resulting rank is at least 54·8r−4860≥350r. At r=256 use the triangular lower bound 80·8·128 before restrictions and subtract 26·2048+4860. Both estimates more than suffice for the same price.

For 1≤r<64 further impose every rotation by a power of X¹²⁸ in each big slot. This preserves the big equations and costs at most 16d additional scalar ranks, giving an invariant kernel of dimension at least 54·2048−16d. A length-256 chunk projection and its single-step rotated counterpart together detect all length-128 remainders. Indeed divisibility of every adjacent pair implies at finite factors uᵢ+X¹²⁸uᵢ₊₁=0 modulo the factor at all sixteen adjacent positions, with the negacyclic boundary sign. Alternation gives (1+X²⁰⁴⁸)uᵢ=0, forcing divisibility of every short chunk. At infinity the leading zeros follow immediately. By the same shortening proof, now on sixteen short chunks per big slot, the joint rank is at least r/128 times the dimension. The two ranks are equal by invariance, so the original rank is at least 128r. The price in fprior.md follows. These arguments also give the required four B₁ products when the early group restrictions are dropped. Pay their common loss once at the larger bound in fprior.md.
