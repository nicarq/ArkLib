# Four whole X₂ rows through the T₂ images of each of eight column groups

Use [Challenge.lean](../Challenge.lean) under the [weak lift](suffix.md) at the returned root proposal. No additional condition on the ordinary query, the 65 fixed multipliers F, or the L1 point is used. This is a written probability argument with an [integer check](tilejoint.py).

For each line of GROUPS take the 64 columns j with floor(j/8) on that line. These eight groups partition the 512 columns. For one group keep every T₂ image Y(r,b) contributing there, i.e. all 0≤r<30, 0≤b<10 with (10r+b+30) mod 64 on the line. Let E be those products with b<4. Among X₂ rows 24 through 28 delete from the donor list each r occurring in E. At least four complete rows remain.

Before L2 selection those donors admit comparison to independent uniform T₁ field words keeping **the rest of X₂**, the prescribed images and the earlier data below. A big setup slot holds 16 cells of 128 words. Each donor consists of 64 complete groups of 256 words expanded into eight radix-16 planes per group. Extend to independent letters before [Stock.pack](../StockSource.lean) at density ≤(2³²/q)^(45·2048)<1.01. The four rows are thus available to all columns of a prospective L2 response, even against a test of the images in this group.

The low-product comparisons together cost below 2⁻¹⁶² on the reached subprobability measure, with actual retained marginals. With [outerbands.md](outerbands.md) used first, all 180 high products may also be retained at additional cost below 2⁻¹⁷³. These are **eight separate comparisons**. A nonnegative integral on a common retained submeasure may use each after a Hölder split. This gives neither a simultaneous release through all products nor freshness after L2 selection. It does not price a matrix test.

## Candidates for the actual readings

Observe the first 16 big setup slots, slots [256,640) for now, D₀, T₀, the upper product with Z₀, B₀ and the first Y compression of the root as in [keep9.md](../terminal/keep9.md). Use [response.md](response.md) for the exterior correction. These determine X₁ and the actual L1 proposal, response and opening with the earlier coins. Also observe F, both endpoints T₁[65],T₁[109], formal D₁ and the two early formal B₁ readings. Call this data Ω. The preliminary scalar cost besides the big equations on [16,256) is 4·511+255.

Let Y=T₁[66:109], A the actual L1 aQuotient (2047 coordinates) and B the two late formal B₁ readings (1022 coordinates). At fixed candidates y,a,b compute the multipliers in E from Ω and these candidates, including row 29 with both compression layers. Take E on the original setup at these fixed multipliers. E need not be onto. Test the following at the actual candidates.

1. Y and A jointly have full rank on the directions preserving Ω and the linear readings E.
2. B has full rank on those directions further preserving Y and A.

At fixed candidates the joint equalities on Y and A are affine, including the mask term in A. The multipliers of B use the candidate raw products. On good leaves the probability of the three equalities conditional on Ω and the candidate version of E is q to the negative total number of coordinates. The tests only use Ω and the candidates. Sum over candidates against a nonnegative function and drop the indicators after using the equalities. The comparison draws Ω with its reached marginal, draws independent y,a,b and evaluates E on the original conditional setup at the candidate multipliers. This extends [keep.md](keep.md) to E depending on all three candidates.

The donors never enter the multipliers. The raw segment starts at cell 15808, divisible by 16. Cells [24·1024,29·1024) are inside the 43 interior products and do not enter the suffix once A,B are given. The first 16 setup slots suffice for all L1 compressions. Thus the comparison factors in the donor coordinates. It has the original reached mass. Projection back to the actual retained marginal costs at most the same discarded mass again. Pull back the separate thinnings and take their pointwise minimum for a common submeasure.

For the high products **first** use outerbands.md before replacing any donor coordinates. Its rank test uses no L2 selection. Hold the other 174 products and [0,256) there. The 126 high products supplied by that lemma are now independent. The other 54 are determined by setup [256,640), F and opening rows 12,13. Keep them through the low comparisons. Remove unused high setup information in the final marginal. We do not retain [256,640) through the 126 replacements.

## First rank test

For **pricing the tests only**, [complete.md](complete.md) supplies independent values for all 45 late products, A and B while keeping all earlier data needed for the tests. These include no E values or actual high setup coordinates. Although the true comparisons retain those slots, the test maps on [16,256) do not use their values. Remove earlier success indicators and apply the exterior B₀ substitution. The prefix, D₀, F, early formal B₁ and root compression bits may now be taken independently of T₀. The actual root quotient and D₁ may depend on T₀. Use the prospective L1 mask domination of keep9.md, dropping passage with the ordinary digit extension off passage. The common density for the T₀ grid and this domination is below three.

For interior row i vary the complete T₀ word groups touching raw_window(E,i). Start from the [suffix.md](suffix.md) window enlarged by [16,32).

* A response row r<12 uses Z₁ columns floor((64r+j)/3) for 0≤j<64. Delete every tested slot sharing even one eleven-plane word with those columns. This includes changes to top digits from changing a lower letter. Also delete setup addresses 64b+j where that column is in [129,141) to remove possible root quotient effects.
* For openings in rows 14,15 delete addresses using opening i or 109. The D₁ maps already exclude the corresponding slots. Other openings in E are fixed.
* Raw entries of E are fixed by the candidate fields and F. In row 29 the consistency piece, D₁ quotient and both H compressions can vary. Delete addresses touching local intervals [192,224), [416,432), [688,752), [760,768), [800,832), [836,840). The A,B pieces and Y compressions are fixed by the candidates and earlier readings.

These deletions fix the nuisance multipliers on the window without conditioning on any varying D₁ value. The actual observation has no deletions.

Use p equal to the smallest window size minus 109 and p* the largest minus 109. Write d=4·511+255+128|E|, h=64|E|. Allow m arbitrary additional scalar tests fixed on the windows, zero for now. For one-slot Hankel rank x the number of pivots is bounded below by

    R(p,x) = px − m − loss(x)
    loss(x) = floor(dx/128)                         if x<64,
              floor((d−h)x/128)+h                   if 64≤x<128,
              d                                     if x≥128.

Use the shortening, split-sign and direct bounds of [pin45.md](pin45.md). In the middle line omit the small sign meeting the homogeneous divisor when necessary and restore its equations before dividing by the number of rotations. At most 22x top candidate columns give at least max(2R,floor((8R−44x)/3)) bits per dual. Pay 4q^(2x−1) projective choices. First test raw readings alone by testing each possible nonzero row of a relation last. For one sign use 2(p·1024−d−m) bits against 32·1024, and double the slot and entropy terms for two signs.

For the joint test choose an anchor attaining p*. Use the [common upper dual](rawpin.md) argument. For a fixed Hankel sequence of rank x at the anchor a mismatch elsewhere differs by a reduced ring dual. At x<1024 this costs at least 2(p(1024−x)−d−m) bits on one sign against 32(1024+2x−1) bits. Two signs improve the margin. If all sequences match, the other 42 reduced duals are fixed, so use p*+42 in the anchor calculation. Take the better of the direct bound and this two-case test.

At x=1 in the matched case use [tilt9.md](tilt9.md). Outside a prospective support exception of mass at most binom(8,2)binom(38,31)2⁻⁹⁸, there is a pivotal column of ordinal at most eight in every slot, costing 33/256 per pivot. On the exception use the ordinary bound times its probability. The anchor depends only on the tile group. There are at least 70 pivots here, and this term summed over the groups costs below 2⁻¹⁶⁶ before common density. At x≥2 the margins exceed 235 bits before common counts.

## Late test

Take a pair of late duals with larger individual Hankel rank l. Use that slice s=2 or 3. W starts in [80,216) or [16,216) respectively. Its big slot w uses exactly one 256-word group of raw letters at big address 988+8·floor(110s/4)+w of X₂. Write this address as 64r+j. If a low reading hits r, changing this group alters its multiplier only at slot 64b+j. Omit w from W, or delete all such addresses 64b+j from the **direction** window. The latter set D is disjoint from W. This gives |W|≥86. The two raw slices are disjoint. Use the full earlier 45-product comparison, including endpoint 65.

Restrict the directions to [16,256) outside D. Let H test each 256-word chunk of W by the rank-l matrix. On the preliminary kernel before the 43 interior products and A, restrict further to W alone. Its 67 big equations are F and the two endpoints. By the two-rotation calculation of pin45.md the rank of H is at least R(8(|W|−67),l) with m=0. Cap this bound at 2047+32l+64 and call the result m. We need 32l+64 dimensions to survive the interior products and A.

For each one-chunk row space use a fixed basis. There are at most q^(l+1) choices by the homogeneous recurrence description in [rank/tile.md](../rank/tile.md), including full rank. Take m random linear combinations of the coordinates of H with independent uniform coefficients. These are auxiliary tests. On any actual preliminary kernel where H has rank at least m, the probability that the m equations have rank m is at least 1−1/(q−1), by summing successive failure probabilities. Thus to bound a bad history bound the joint price with sketch rank m and multiply by two. This avoids choosing a sketch adaptively from the varied letters.

At a fixed sketch redo the first rank calculation on the windows with D removed, deducting m after shortening. Use the smallest window size even at the anchor. Require full interior rank and exclude pairs of upper and reduced duals with anchor rank at least

    t = 1+floor((m−32l−64)/2).

At m=2047+32l+64 simply require full interior rank. Otherwise the vanished upper duals have dimension at most 2(t−1). They inject into the rank <t sequences since the interior rank is full and the mask absorption is injective. The count 1+Σ_{1≤x<t}2q^(2x) is below q^(2(t−1)+1). Thus the m tests remain independent through the interior products and imposing A then loses at most 2(t−1) dimensions by the difference of its ranks with and without these tests. In the capped case charge all 2047. The margins exceed 580 bits after counting the row spaces, before the remaining union factors. The conclusion concerns H on the full restricted kernel, without retaining any sketch.

At fixed other letters the actual direction kernel in the late test is unchanged by the raw variations on W. Keeping A at fixed T₁ is equivalent on directions to keeping the upper product with Z₁. The candidate version of E is unchanged on those directions by the choice of D. The late dual therefore imposes at least 32l+64 equations on the varying radix-16 letters. Charge four bits each on the independent grid and count ≤16q^(4l) pairs. This leaves 256 bits before the factor 16. No rank indicator depending on a raw letter is used to claim that letter is uniform.

The checker sums the costs with common density, projection back to the retained marginal, the earlier comparison charge, both slices, the rank and row choices and all eight groups.
