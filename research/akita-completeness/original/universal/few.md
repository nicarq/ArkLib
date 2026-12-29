# Seventeen interior T₁ readings through the L3 reductions

Use the original observation order, [fourcolo.md](fourcolo.md) and [beyond.md](beyond.md). This option has **no native row rank or root lift assumption**. It instead has direct affine rank tests before the seventeen specified readings. No price for failing the tests is asserted. Use ordinary 128-word cells unless otherwise stated. Keep the earlier data, selected L1 proposal and point before observing T₁. On a prospective affine leaf the accepted mask is known from X₁ and the proposal table. Observe T₁ outside

    Y = {66,70,71,72,74,75,76,77,80,81,88,89,96,97,104,105,108}.

Also observe the actual A₁ quotient, full formal D₁, the first two formal B₁ products and the first 512 setup cells. This temporary prefix observation is only for the earlier grid estimate. The quotient is linear in the setup, including the T₁ term with the known mask. The first two B₁ multipliers use only the observed T₁. All first 23 X₂ rows are now known. Use these tests.

1. On that affine kernel, with all actual earlier root readings held, require rank 17·2048 on Y.
2. Let A contain **all** noncompression root maps T₀, upper product with Z₀, formal D₀ and all formal B₀, followed by all reduced T₁, the upper product with Z₁, formal D₁ and the first two formal B₁. With all T₁ in the list this is equivalent to using the actual quotient. Let P be the 92 low-band products of the first 23 X₂ rows, as in [fourrank.md](fourrank.md). Require for every W in Hs of [few.py](few.py) that

       rank(A,P) on W ∪ [10240,40960) = rank A on the whole tape + rank P on [0,4096).

   Here the full tape has 2560 big slots. Equivalently first quotient the A outputs by their attainable image outside the ten T₂ bands. No compression readings or temporary prefix freeze enter this equality. The smallest W has 2263 cells.
3. Require the four-coloop test of fourcolo.md. Use the same four indices or the alternatives passing the new checker. Require C₀ to have its whole image on [272,512). For V₃ apply [the four binary reductions](fourbinary.md) without any test on H₀,H₁. These maps have known multipliers at the stated time.
4. Through the noncompression root maps, require the following loss to be at most 30000 scalar dimensions. Vary [4240,4800) freely, correcting only in [10240,40960). The loss is the codimension of allowable variations at the first interval. Equivalently take the rank increment on adjoining it to the correction interval.

Then the conclusions of fourcolo.md hold with the same joint price below **2⁻¹⁵⁵**, through T₂ and T₃ and the two levels of B,D,V readings. No assertions about the other 28 late T₁ values or the independent rank of the other nineteen early X₂ rows are needed. On a history with the tests met, no later tests are required apart from the projected rank successes proved by the probability estimates. Density costs of all auxiliary grids are bounded by the larger sizes of beyond.md.

## The seventeen readings and late B₁

The first test gives a uniform independent Y at the temporary observation. The second test supplies all the previously used exterior sections directly. Corrections beyond the ten T₂ bands affect no subsequent product. With [0,512) fixed they preserve both earlier compression layers at each early level once the noncompression readings are preserved. When returning that prefix use the actual C and H restrictions.

In particular the eighty paired Late positions in Q can be prescribed through A,P with other reserved positions zero as in beyond.md. Both formal B₁ slices there have fresh multipliers because the two T₁ indices at a paired position j are 55+floor(j/128) and 82+floor(j/128), both in Y. The tested letters are absent from the correction positions. The late B₁ proof of beyond.md therefore applies directly on the conditional Y comparison, with the same 192r surplus before constants. The Hs rank tests do not depend on the values of Y. Integrate the two late B₁ readings first on the actual fibers, then drop that success indicator. The entire X₂ suffix outside the raw T₁ digits can thus be held fixed on this comparison. The actual A₁ quotient, D₁, first two B₁ and first 512 cells needed for the earlier binary layers were already held. This replaces the use of complete.md. The temporary freeze is not imposed when lifting the actual subsequent setup directions.

Proceed with the Bits test and the remaining 27 additions. The new checker uses only cells whose T₁ index belongs to Y. All position copies, disjointness rules, paired-address costs and prices are as in beyond.md. This gives the same intrinsic T₂ image and prefix plus reserve projections by direct correction through A,P. In particular a change in a high T₂ band can be corrected through A on Q and the far exterior, preserving all other imposed low products. This step uses the joint projection with the late additions, not a presumption of independence between the root observations.

## Level-2 outer and compression readings

In [extension.md](extension.md) use the image test on C₀ instead of its binary-grid price. Its image need not have full scalar dimension. Continue to price C₁ using the two fresh late B₁ reductions. The last three arguments for C₁ dimensions, for H₀,H₁ and for V₂ are unchanged. The five X₂ rows 24 through 28 each have independent logical digits throughout [448,576), from the middle donor 72+8(r−24). For the D₂ opening calculation choose [448,512) or [512,576) on each single-Boolean stratum to survive a high Boolean bit. These blocks have complementary high nibbles. For a low Boolean bit restrict a block to its surviving half. This gives exactly the six- and five-dimensional faces in [early.md](../terminal/early.md), without needing its special exclusion of response columns. No fallback of smaller dimension is needed. All other input cells are translations on this grid. Use the same endpoint and Cauchy prices. This also covers the later D₂ corrections on the two prefix windows.

For the first B₂ use the free J2 projection from the reserve before imposing T₃. J2 contains six addresses with T₂ indices ≥230 and none of their multipliers enters another position in the same map. Price by the four contractions and two final pivots of beyond.md for a single output. This preliminary B₂ comparison thus precedes all T₃ projections. Later use the J2 test with F2 held fixed as in fourcolo.md to recover the projection while preserving exterior T₃. For the second B₂ use [4240,4800), corresponding to raw T₂ entries 230 through 299. Preserve the 30 T₂ products of band 4 and correct through the noncompression root maps by test 4. No other earlier or T₃ map sees these increments. A dual has at least

    560·64−30000−30·128 = 2000

scalar pivots on the fresh grid, giving 3904 bits after the dual. This applies both to the preliminary test and the later correction, with the same direction space chosen before T₂. Neither B₂ proof uses outerbands.md or any requirement on the first 23 X₂ rows beyond the specified hypotheses.

## Level 3

For each exterior response triple use only a row 24 through 28 whose input cell is supplied by Y. The checker chooses these donors when selecting the 42 offsets and excludes their paired B₁ addresses and all relevant T₂ copies. The test still uses the same independent aligned 320-bit atoms of beyond.md. For the interior response tests on [272,510), exclude [432,472) in its entirety to avoid all five affected second D₂ openings. Use aligned columns c having a fresh cell in some row 24 through 28. The checker verifies the surplus

    320·number of columns − 11(255+128+5·128) − 4096 ≥ 220

for each row. At different columns the chosen raw cells are disjoint, even when donors differ. These arguments use the same prospective-mask union on the previous Y grid. The remaining additions use only the four coloop rows and T₂ rows 23 through 29 on their actual joint projection, exactly as in fourcolo.md. In particular row 10 of X₃ retains its independent faces from [32,512), and the six lower digit cells of T₃ product 80 suffice for B₃.

All changes preserve the numerical budgets of beyond.md. The preliminary B₂ test adds only one six-cell contraction test, within its allowance for the number of individual tests. The removed root and early-comparison probabilities have no replacements other than the already counted late B₁ price. The new affine assumptions depend on realized early data. They are not claimed merely from the input having any particular native rank.
