# Seven output rows from a 44th moment

Keep the experiment of rows.md, including the shared setup and fixed admitted root and ordinary query. This argument chooses seven of the ten outputs of one response block under a rank condition, before setup or masks. The condition is local to the T0 observations in that window except for the B0 replacements specified below.

Write δ=2048−r₊−r₋ for the global root row deficiency. Combining the result with repair.md gives the following additional comparisons beyond the unconditional 22.

| Root condition | Further images | Bound on Pr[H3] |
|---|---:|---|
| δ=0 | 35 | ≤ .003869313 + L20 + Δ47 + ∫D |
| δ=1 | 33 | ≤ .003869528 + L20 + Δ49 + ∫D |
| δ=2 | 31 | ≤ .003869724 + L20 + Δ51 + ∫D |
| δ=0 and every entry of M is a constant polynomial | 36 | ≤ .003869215 + L20 + Δ46 + ∫D |

No workload distribution is imposed. None of these new comparisons alone bounds the remaining image or response charges.

## The setup atom for a fixed mask tuple

Consider the 44 S1 rows made of local T0 pieces. Use all complete positions, of total length N=43008 for blocks of residue 0 or 2 modulo three and N=40960 for residue 1. Only for this proof, freeze **all** L1 masks before applying any rejection or stopping rule. For each row r write x_r for the short logical S1 vector on these positions. Write C_r for the linear map multiplying every big slot by its mask in X^16. Each map is invertible by the short unit property. Let Y be the sum of C_r x_r over these 44 rows. Other contributions to the integer response are handled below.

Write e for the number of scalar words in the full native groups observed locally in rows.md minus their joint F-rank, counting zeros in the word total. The setup law on these words is bounded by q^e times independent uniform centered field words. The latter law is bounded by twice the independent full centered 32-bit word law, since at most 190464 words occur. These two comparisons will be used on indicators of Y in fixed lists. Input independence is used only after these changes of measure.

On the full grid the 44 vectors x_r use disjoint words. For each r let φ_r(u) be its ordinary additive characteristic function on F^N. By finite Fourier inversion, the triangle inequality, Hölder with all exponents 44, and the bijections C_rᵀ,

    Pr[Y=y] ≤ E_u ∏_r |φ_r(C_rᵀ u)|
            ≤ ∏_r ( E_u |φ_r(u)|^44 )^(1/44),

where u is uniform on the full dual group. The second step is PooledCost.RowMoment.holder. In particular the maps need not commute with the digit layout or preserve any individual plane.

The moment for one row is the collision probability for a sum of 22 independent x_r and another such sum. This follows by expanding the 22 phases and 22 conjugates and averaging over u. Compare the two sums for each retained digit in order of increasing layer within each word. Always expose any omitted lower digits before testing the next layer, without requiring their sums to match. Conditional on all preceding digits, the 44 copies have independent current digits. The ten lower layers of a word are uniform on eight consecutive integers. In the last layer each still has four consecutive choices, possibly with a shift determined by the earlier digits, since 2^32 = 4·8^10.

There is no field wrap of these short sums. A difference of two sums of 22 uniforms on consecutive integers has maximum atom

    p_s = [X^(22(s−1))](1+X+…+X^(s−1))^44 / s^44

for s equal to 4 or 8, since reflection changes only the translation. The peak is checked by direct integer convolution and separately by inclusion-exclusion. The conditional bound holds for every previous realization. It therefore multiplies across retained digit coordinates, even when not all digits of a word were used. With t_r the number of top-layer entries in row r, the moment is at most p_4^t_r p_8^(N−t_r).

The layout gives Σ t_r = 4N in both cases. The code checks p_4^500 < 2^(−2111) and p_8^10000 < 2^(−52567). Hence the grid atom of Y is at most 2^(−B_N), where

| N | B_N |
|---:|---:|
| 43008 | 222034 |
| 40960 | 211461 |

Neither the finite convolution nor the Hölder estimate relies on independence of the actual shared-tape T2 outputs.

## One character and its list of logical digits

Fix a nonzero character of the target T2 row. For each block requiring B0 first use the conditional replacement of repair.md. Its failure probability costs at most 2^(−150) on the capped nonnegative price, not on each frequency. Use exactly its block 8 replacement also for block 9, since preserving the first 32 setup entries, D0, all T0 and the target setup row suffices to fix both chains once B0 is supplied. Condition on the independent replacement values in this comparison.

Start with the local group measurements L and shift S of rows.md, with dim(L+SL)≤195072. Use their projection off the initial four big setup entries only in block 9. Let p_a be the dimension supported within the retained part of target row a. The p_a sum to at most 195072. In block 9 allow row zero an additional 8192 scalar dimensions to restore the **four digit planes** at the omitted addresses. This count precedes recomposition and charges all four. Choose the seven smallest adjusted p_a. Their maximum is at most floor((195072+u)/4), with u=8192 in block 9 and zero elsewhere.

In addition to the indicated measurements take the d scalar observations in the table below, contributing at most 2d to the shifted span. Their multipliers are either fixed in advance or determined by the same offset guesses that we count. For a fixed guess, a hit on a nonzero packed source with local passage requires the character pullback to lie in this observation span. Indeed after observation all sources are fixed, and the setup solution space is affine with its uniform law. A nonconstant phase on that fiber averages to zero. We count hits marginally before fixing the actual values. No guess is charged if it was already counted as part of the list below.

Set w=floor((195072+u)/4)+2d. As in rows.md, after inverse multiplication and unpacking, a two-component character allows a linear space of dimension at most w on digits in [−8,7]. There are at most 16^w possible patterns by pivot coordinates. For a one-component character the projected space has dimension at most w/2 with alphabet size 256. Shortness recovers each logical pair from its projection, giving the same 16^w count. This calculation needs no union over characters. Recompose the complete positions for each pattern. On local passage this recovers the integer response on those positions. Subtract the fixed offset from the other S1 rows for the current guess. Thus the possible Y lie in a list of at most 16^w values for that guess.

| Block | Observations after local measurements | d | w | Offset bits G |
|---|---|---:|---:|---:|
| 0–5,10,11 | None | 0 | 48768 | 0 |
| 6 with constant-polynomial M | None after B0 | 0 | 48768 | 0 |
| 7 | High part of ordinary D0 | 255 | 49278 | 8160 |
| 8 | Reduced D0, ordinary width-128 B0 chain product, high part of width-128 D0 chain product | 638 | 50044 | 20160 |
| 9 | Reduced D0 and ordinary width-128 B0 chain product, keeping U[0,4) | 511 | 51838 | 8384 |

The constant-polynomial hypothesis in block 6 makes the entire ordinary relation A0 zero, as in fifteen/argument.md. To see this directly, each M entry is a scalar, so the mask and setup sums in the two ordinary products are the same after exchanging the indices. There is no wrap from either multiplication by M. Block 7 uses only the 255 potentially nonzero high coefficients of D0, no D0 bits. The 255 field values cost at most 8160 bits.

For block 8 the D0 bits are determined by 256 reduced D0 coefficients. These same values fix the linear map of the D0 branch at width 128. Its high part needs only 127 scalar observations. The B0 branch at width 128 uses 255 ordinary coefficients with multipliers known from the independent replacement. Its high part has 127 potentially nonzero coefficients. Only 3840 of its next reduced bit string occur before position 192. Thus the total guesses needed for both the space and the offset cost at most 256·32 + 2·127·32 + 3840 = 20160 bits. The second chain step is outside this block. These counts use moving/history.hpp lines 9–27 and 74–91, with the corrected assembly of reference/profiles.cpp.

For block 9 the linear observations have no multiplier depending on U, given the B0 replacement. The first four setup entries permit computing the D0 branch and both final width-64 products. The offset list need include only the last 256 bits of the first branch, all 4096 bits of the second and at most 63 high coefficients in each final quotient. This totals 8384 bits. In contrast with suffix.md there is an independent B0 comparison before counting these hits. No Cauchy loss on an adaptive phase is needed.

## Applying the rank condition

Taking the union of these lists and using the digit comparison at the start gives the following bound on hit probability and hence on absolute bias after replacement.

    2^(1+32e+4w+G−B_N).

The table gives the exponent saving B_N−1−4w−G before paying for e. For any e through the last column the bias is at most 2^(−98).

| Block | Saving in bits | Maximum local defect e |
|---|---:|---:|
| 0,2,3,5,11 | 26961 | 839 |
| 1,4,10 | 16388 | 509 |
| 6 with constant-polynomial M | 26961 | 839 |
| 7 | 6188 | 190 |
| 8 | 1697 | 49 |
| 9 | 6297 | 193 |

For the eight ordinary windows the local condition alone suffices. For blocks 6–9 require the corresponding B0 replacement of repair.md as well. The nearest global rank cases can be counted without computing e individually. For δ≤2 select the common row indices of the two big field bases. At most δ T0 products are missing. Each touches at most two of the twelve blocks. Hence at least 11−2δ of the eleven blocks other than 6 have no missing product and have e=0. In the eight ordinary windows choose one more residual image beyond the 22 as needed, since the seven qualifying outputs always contain one outside the six previous designations. In blocks 7–9 use seven rows instead of the six from repair.md whenever the local condition holds. Block 6 still has six by repair.md, or seven with the additional constant hypothesis and zero deficiency.

Use the full Fourier and pricing transfer of repair.md for each added position. All query, band, weight, local passage and first-success rules are unchanged. Each new positive excess vanishes inside its original reference. For the cubic savings in seven.py minimize over every permitted band at each slot, then every subset of the required size, then the least favorable set of 11−2δ blocks. The corresponding bounds are those at the start. Run the script with python3 -B and compare seven.log.
