# Exterior trace with arbitrary native rank losses

Use StockFold.lean, StockSource.lean and StockSampler.lean in the unmodified fp32 direct experiment with any fixed ordinary query and coefficient table. Let T be the 1024 native readings and put δ=max(1024−r₊,1024−r₋), using the two ranks of T over the degree-1024 CRT fields on the whole setup. No location of a dependent row, rank on a tail or restriction of the root proposal is imposed in the first three lines below.

Use the exterior of schurtrace.md replacing the 64 split donors by packed logical means. The bound is on the original reached submeasure. As in that proof its use in a split requires the separate projection and binary comparisons. Assume for the T₂ contribution only that the 236 remaining products admit N separate group comparisons with the independent digit grid, each at density ≤1.001 including any selection cost, or the corresponding centered image moment of extprice.md with N in place of 23. Structural zeros can be padded. The T₂ exceptions are external. Then outside **additional** joint mass below 2⁻¹³⁹,

    log E 1_good exp(96·10⁻⁹(54.25 E_X−1090000000)) ≤ L.

    hypothesis                       N=7    N=16   N=23   N=37
    δ=0                              12.53  12.91  13.21  13.85
    δ≤5                              12.56  12.94  13.24  13.88
    δ≤14                             12.90  13.28  13.59  14.24
    δ≤42, six products per cohort    11.77  12.16  12.48  13.18

For the last line only, require the six-product test below. Each smaller N fits by adding empty lists. This also applies whenever the named local hypotheses in the proof hold at lower actual rank. In particular this gives a bound with N=7 using together.md, nearjoint.md or a proved defective-rank version thereof where applicable. **Only** the image comparison is external in this trace estimate. The spectral shape, admission, opening and remaining comparisons of the subsequent terminal proof are not conclusions here. Run generaltrace.py (also using genc.py) after the earlier checkers with ../l3 on PYTHONPATH. All constants are verified by rational inequalities. Floating point selects trial integers only.

In bin 100 use the deterministic 230080000 cap even when the computed e₁₀₀ is smaller.

## Early energy with deleted native products

Follow earlytrace.md with its same high-plane, opening and final raw costs. In initial() the 245000 cap holds for each active native product by its own uniform marginal, and for every inactive one by zero. Charge 1024·2⁻¹⁶⁰ in total. We now replace the low and middle price in that proof.

Take independent pivot sets for T on the two signs and retain their intersection. At most 2δ native products have been deleted. On the original uniform setup, retained native products are independent uniform big products. All deleted readings may be arbitrary functions of these products and the rest of the setup.

At each c there are 44 X₁ slots in the native stream, from b=66,…,109 when c<128 and b=65,…,108 otherwise. The stream index is 256b+c−16768. Divide by eleven for the native index and take the residue for the digit slot. These 44 native indices are distinct. Partition the 44 slots into four lists of eleven, then omit the deleted products. If m is the size of each such shortened list, then

    Σ_{c,list}(11−m) ≤ 22δ,

since one native product supplies exactly eleven slots throughout the stream. The only property needed of each list is that its slots are distinct digit slots from a set of at most eleven independent uniform big products. Within a single product the slots must have distinct residues. The lists can be supplied directly instead of deletion. For example if the native products repeat in any period dividing 256 with independent generators, split into four lists each containing every residue once, giving the first-line early energy estimate with no loss even at low rank.

For S the two-plane energy use Hölder over 256·128 blocks at slope x=32768s as in earlytrace.md. Expand one exponential block on (ℤ/256)¹⁶ and average the fresh L1 masks first. At fixed setup take absolute values and discard **all** characteristics except those of the retained slots. This is why the omitted readings need no independence. Write φᵢ for the real single-row characteristics. For each Fourier monomial the remaining absolute expectation is bounded by

    ∏_{lists} (E ∏_{i in list} φᵢ⁴)^(1/4).

Each factor is nonnegative, so extend its native products to the full grids at density η^(2048·11), η=2³²/q. The fourth power uses four independent masks acting on each slot, with no restriction on the original mask repetitions across positions. The full characteristic can be bounded by integrating the digits first conditional on these four-mask sums. Apply Hölder once more to the sum over frequencies with their absolute coefficients as weights. Equivalently one can apply the following scalar majorants inside each fourth-power factor, sum with the absolute Fourier weights and take the geometric mean of the four results. The L1 first-passing charge 1.000000002 is applied once.

## Scalar decay by a colex Laplace estimate

On the grid, each summed mask has 128 taps. For a particular output block, at least 80 taps per slot meet one of the eight lowest digits, since the eight chunks have consecutive planes modulo eleven and each chunk has 16 taps. The taps use distinct digit letters, even if several slots correspond to the same product. All sixteen outputs use disjoint words by the stride. For one underlying word use the scalar estimate of earlytrace.md. In that proof one exposes digits 8,9 and the top and pays modulus one if digits 8,9 both vanish. Otherwise the lowest eight digits are independent uniform. Thus for frequency h the resulting bound across all words is a product, over eligible taps of all slots, of

    exp(−.00149 min(120,dist(hb,256ℤ)²)),

where b is the signed sum of the four masks at that tap. Averaging the product of the sixteen output bounds with the **same** masks costs at most the product of their individual L¹⁶ norms. For each slot drop all but 80 eligible taps. The norm for one slot at frequency of absolute residue h is at most exp(−v_h), where

    h       0     1     2     3     4     5     6    ≥7
    v_h     0   .105  .340  .600  .810  1.20  1.70  2.10.

Indeed let f(n) be the mean of the sixteenth power of the tap bound over a sum of n independent signs. At fixed supports the corresponding sign averages factor. For h≤4 choose ρ≥max_{1≤n≤4} f(n)^(1/n) rounded up in units of .0001. For each mask the number of retained hits is 31 minus the number of hits on a set of 48 positions. Expand the generating function of the latter count at ρ⁻¹ by the inclusion bound .246 of l3/shape.md. Thus the sixteenth moment is at most

    [ρ³¹(1+.246(1/ρ−1))⁴⁸]⁴.

For h≥5 extend the four colex masks to arbitrary supports with fugacity z=1/5. Summing positive weights gives instead the upper bound

    (Σ_n binom(4,n) (2z)ⁿ f(n))⁸⁰ (1+2z)¹⁹² / (2¹²⁹ z³¹)⁴.

These estimates and the underlying digit inequalities are checked in genc.verify. No exceptional mask event is used.

For m retained slots multiply each scalar harmonic by exp(−m v_h). With the coefficients of exp(xF) bounded as in earlytrace.py this gives a factor cell(x,m) per singleton and cell(2x,m) per other output. Thus cost(i,m) in genc.py is an upper log bound for a list of length m at s=i·10⁻⁸, including .0006 for the grid and L1 factors. Combine by averaging logs over the lists, columns and blocks. Starting at m=11, the maximum of (cost(i,11−j)−cost(i,11))/j over j=1,…,11 times 22δ/1024 pays for all lost slots. Alternatively use the deterministic ceiling of 117440512·s. Add the opening as usual. The remaining bins of earlytrace.md are unchanged.

## Two independent lists on separate marginals

Let Y_t be T₁[t]. In each cohort a modulo eight use two disjoint lists of indices t≡a with 5≤t≤108. Require each list to have its own joint independent uniform marginal comparison. They need **not** admit a joint comparison with one another or retain the other entries of X₂. In particular neither the other T₁ products nor the L1 response need be retained. As in schurtrace.md the restriction t≥5 places the selected grids wholly within the D mask block. For the first two lines take exactly t=65,…,108, divided into lists of at most three per cohort, putting 65 first in its list. For δ≤14 omit 65. For the last line take six per cohort using the following sufficient test or any proved substitute with its own external charge.

For a list let J be the set of native readings touched by its nonfixed X₁ rows. On each sign let d be their rank. For each selected fixed X₁ row, require these fixed multipliers to be independent of one another modulo the span of the native rows J on both signs. Their rank is tested with zero padding on the whole tape. Add the other rows in order. For a new row i let h_i be the sum over the two signs of the rank increments of its **whole** native products over all native products touched by earlier rows of this list. Require for each sign and each such step, with j the number of preceding selected rows, that

    32767 h_i ≥ 6144 (d+j)+512.

Indeed consider the rank of the selected multipliers on the setup kernel of T_J at the actual native readings. For a failure on this sign the projected new row lies in the span of the J equations and the preceding selected rows. When pricing this event, condition on the earlier touched products only. That span is then fixed, even though the actual values of the other native readings are not. At most d+j determining positions, with at most 8²⁰⁴⁸ choices per position by the short sign injection of marginal.md, specify the whole new short row. It determines all its whole native products, whose largest atom given those earlier observations is q^(−1024 h_i). This proves the rank test, paying at most 2⁻⁵¹² per step and sign. On good leaves at fixed T_J, the uniformity assertion now follows by affine projection. All these costs concern the prior law including the returned root proposal fixed independently of setup.

The automatic tests follow since the native windows on a single list are disjoint. Row 65 supplies eleven whole products and touches twelve. Each other selected late row supplies at least 22 whole products and touches at most 25. A window of k whole products has conditional rank increment at least k−δ per sign even with all other products held. Thus for row 65 use 2(11−5) with d≤62 and j=0. For the remaining rows use 2(22−14) and d+j≤77. The six-product version is also available under a purely local check, for example any three eligible early fixed rows independent on both signs in one list and any three late rows passing their own test in the other.

In the cohort argument for W, take absolute conditional characteristics at a fixed Fourier tuple as before. Cauchy between the two lists squares each characteristic on its respective marginal. The discarded masks contribute modulus at most one. If their combined length is n, this supplies precisely the bound a^(n/2) of cohort.md where a is the second moment of the characteristic of a single grid. The grid density including L2 selection is covered by 1.011, as no list needs more than six readings. The Cauchy interpolation for odd n applies without change. Therefore use sharpfull.revised with d=n/2 for even n or the two neighboring integers for odd n. The split wrap keeps its two assignments separately at 64 cells. In the first two lines there are three full parts of length six, four of length five and both half parts of length six. In the third line move one full part from six to five. In the last all lengths are six.

## Finishing the trace

In schurtrace.md replace the D energy cap by 80300000 by [suffixcap.md](suffixcap.md), since D omits the first four complete products and has 264 nonbinary and 384 binary suffix cells. For the squared D operator norm use

    2·128(109·22500+e·40000) + 572669118.

Here e≤8 is the number needing the partial marginal in highraw.md, and the additional charge uses the quartet bound in suffixcap.md. We charged T₁[109] completely deterministically. When δ≤14 every row 66 through 108 has a whole active native product, so only row 65 may need the partial marginal. Use 1252 million for the first three lines and 1324 million for the last. These estimates and the energy bins cost <2⁻¹⁴⁰+2⁻¹⁴⁴+1024·2⁻¹⁶⁰. Adding the list failures gives the stated joint price. The subsequent Schur proof of schurtrace.md now applies verbatim with weights (.62,.28) through bin 20 and (.58,.38) thereafter. The indicator restrictions remain on the original submeasure until their respective comparisons are used. Neither the earlier mask argument nor a marginal T₂ comparison can be used after arbitrary conditioning on other observations.
