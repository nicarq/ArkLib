# Single-output comparisons across the nonlinear response windows

The measurement argument from suffix.md gives six rows of block 9 at full-row deficiency at most 24. Here we control blocks 6–8 by retaining one target output row's tape at a time. This works with the original fixed query and setup reuse. No additional measurement is performed in the prover. The method gives the following **conditional** improvements over cubic.md.

| Condition on the root digits M | Further comparisons | Result for Pr[H3] |
|---|---:|---|
| 2048−r₊−r₋ ≤ 2 | 24 | ≤ .003870351 + L20 + Δ58 + ∫D |
| M has ones at (i,i) for i less than 640 or less than 1024 and is zero elsewhere | 72 | ≤ .003865442 + L20 + Δ10 + ∫D |

The first line includes 6,6,6,6 additional unsplit images in blocks 6,7,8,9. Blocks 7 and 8 alone allow deficiency through 10. The second line covers all remaining response images in 0–11. Its ten unpaid interior excesses are those of block 14. These examples are admissible by taking the raw constant 128^(i mod 5) at the corresponding input position of row i as in maskrank/README.md. The estimates are separate upper bounds for each fixed query, with no average over the choice of root.

## Which observations suffice

Fix the setup-independent data including a passing L0 proposal as in rows.md. By moving/history.hpp lines 74–175 and reference/profiles.cpp lines 57–83 the local response source is determined by local T0 groups, masks and the relevant parts of the suffix. The intersections computed in repair.py give the following sufficient lists beyond the fixed consistency and local data.

| Block | Observations used |
|---:|---|
| 6 | A0 high part and all ordinary B0 products |
| 7 | All ordinary B0 products and ordinary D0 |
| 8 | All ordinary B0 products, ordinary D0 and U[0,32) |
| 9 | The separate method of suffix.md |

Here A0, B0 and D0 are those of fifteen/argument.md. In particular A0 is the difference between the sum of ordinary products of L0 masks with T0 and the sum of ordinary products of fixed L0 responses with U. Its reduction is zero so its high 2047 coefficients suffice. Its map on U is linear **without fixing T0 values**. D0 is linear with 511 coefficients because the opening is fixed at the chosen points. For block 8 both levels of the two binary chains are determined by the listed observations, since all read at most the initial 32 big setup entries.

## Replacing B0 in a single marginal

Use either all m=1024 root rows or only the initial m=640 for the truncated diagonal. The omitted complete bands in the latter case are identically zero. Write δ=2m−r₊−r₋ for the sum of the two row deficiencies of this matrix, on the big CRT fields of degree 1024. In each field select a row basis of M. There are at most δ indices missing from one or both bases. The whole T0 products for the common indices have the independent uniform law on the big ring, by surjectivity of the corresponding linear maps on each field.

Fix **one** output row a. Vary setup only on the B0 addresses [0,1408), omitting

* the 64 big addresses of this target row,
* for block 8 the initial 32 big addresses,
* all eleven addresses 11s through 11s+10 whenever some index 128b+s in the m rows is missing from the common indices.

At most δ residues s are removed by the last rule. On the remaining columns take the kernel K of the T0 map. Then restrict to K′ preserving A0 in block 6 or D0 in blocks 7 and 8. This costs at most d=2047 or d=511 scalar equations, respectively. All these spaces are fixed before T0.

Given T0, the target row's setup, any required initial 32 entries and the required A0 or D0 observations, the remaining setup is uniform on a linear fiber translated by one solution. Its variations include K′. B0 on this fiber is affine with known digit multipliers from T0. If its linear part on K′ surjects onto all ordinary products of the m/128 retained bands, its conditional law is independent uniform there.

Consequently, for any nonnegative test capped by one using just these data, independent masks and the B0 outputs, an upper bound is the same test with those B0 outputs replaced by independent uniform 511-coefficient vectors, plus the probability of failed surjectivity. To see this, use conditional uniformity on the success event, which is determined by T0 and the fixed maps. Then drop that event on the nonnegative test in the comparison law. In particular we can return to an **unconditioned** U with that independent B0 vector. We use a separate comparison for each output. No joint law of the ten T2 rows is asserted.

## Probability of failure of this comparison

In the placement of moving/history.hpp lines 117–130 the multiplier on address 11s+u of B0 band b is slot u of the eleven slots encoding T0[128b+s]. It supplies eight consecutive width-256 chunks. On all retained addresses every digit comes from common-basis T0 words. Their joint distribution is bounded by two times the full centered 32-bit comparison grid for those words, since 2·1024·2048·99 < q. The grid argument in suffix.md therefore bounds the probability of c independent scalar equations in their digits by 2·4^(−c), for a fixed system. In particular this argument permits all eleven layers including the dependent top digit.

A failure gives a nonzero output dual λ of m/128 sequences of length 511. It annihilates K′ after pullback. Let H_b be its Hankel matrix in band b with entry λ_b[i+j] at (i,j), 0≤i,j<256. Write r for the maximum matrix rank and choose one band b attaining it. Then r≥1.

View the pullback first as a linear map of formal scalar digit variables over F. In the chosen band, on each allowed address, the eight chunks give eight separate copies of H_b acting on 256 digit variables each. All these variables are distinct over the chunks and addresses because the digit layout is injective. The dual coefficients thus span eight copies of im H_b at each such address. Passing to dual coordinates for the two big CRT projections X^1024=±i amounts to invertible scalar combinations of the first four and last four chunks in pairs. Hence in these coordinates the image contains four independent copies of im H_b on **each** sign, freely set at each address.

The variations K split into the two field kernels. Let s₊,s₋ be the numbers of free big coordinates in their respective reduced systems. With u=32 in block 8 and zero otherwise,

    s₊ + s₋ ≥ 2(11(128−δ)−64−u) − (2m−δ) = F₀.

For each sign choose free coordinate indices on which projection of its kernel is onto. On dual coordinates supported there restriction to K is injective. The indices may differ across signs. The preceding four copies on each sign give rank at least 4r F₀ in the restriction to K, and at least 4r F₀−d in restriction to K′. This proof uses scalar rank in the digit variables. It makes no independence claim about the two signs of a digit chunk.

For fixed λ the probability is now at most 2·4^(−(4r F₀−d)). For r≥2 use the count q^(48r) of freeimage/products.md. For r=1 each band's Hankel sequence of rank at most one has at most q² possibilities including zero. If its first entry is nonzero then every row is a multiple of the first and the entries form a geometric sequence. There are at most (q−1)q choices. If its first entry is zero and the first nonzero term were at an index t in 1 through 509, an adjacent two-by-two minor with entries at indices t−1,t,t,t+1 would be invertible. Hence only the last entry can be nonzero, giving q choices. Counting at most eight bands gives q^16.

Thus the total failure is at most

    2 q^16 4^(d−4F₀) + 2 q^96 4^(d−8F₀) / (1 − q^48 4^(−4F₀)) < 2^(−150).

The rational computations in repair.py include every deficiency in the indicated ranges. At m=1024 the worst F₀ for blocks 6,7,8 respectively is 598,430,366. The least remaining rank for r=1 is respectively 345,1209,953. At m=640 and δ=0 the bounds increase.

## Returning to the local T0 groups

In the comparison law fix the new B0 values. Use the local group span L as in rows.md. Block 8 ends at suffix offset 131072. The last symbols read are bits from the width-128 product on the B0 branch. No width-64 quotient is read. Consequently the initial 32 setup entries used in the replacement argument need not remain exposed. Keep only U[0,4) to fix the width-128 D0 branch given D0. For the width-128 B0 branch observe all 255 ordinary coefficients. This is a linear map of U with multipliers fixed by the independent B0 comparison values. All positions in the window are now determined by these observations, the local groups and the masks.

Project L+SL off the initial four setup entries for block 8 only. Let p_a be its dimension supported on the remaining target row a. As before Σp_a≤195072. Adjoining the required A0 or D0 observations and their shifts permits the normalized width

    w_a = p_a + 2d + 1_{block 8}(2·255 + 2048·1_{a=0}).

This uses the same one-sign shift proof after projecting whole big slots. The p_a and the row choices use the root alone, even though the additional observations depend on fixed earlier coins and L0 masks. At least six rows in blocks 6 and 7 meet p_a≤39014. In block 8 the initial four lost planes of row 0 comprise the high plane of position 170 and the whole triplet at 171. Hence only one recomposed complete position needs to be added freely at cost 2048/k. At least six rows meet w_a ≤ floor((195072+2048)/5) + 2(511+255) = 40956.

For a fixed nonconstant character, a hit requires local passage, nonzero source and pullback in the observation span. Recompose the complete triplets with the same k and π as in suffix.md. Freeze all but one S1 mask, choosing a row with independent uniform T0 products covering every complete position. This is possible because 44 disjoint candidate rows supply them and at most δ rows touch a product outside the common indices. In the truncated diagonal at least 27 such rows remain. The complete positions have N scalar slots with N=21·2048 in blocks 6 and 8, and N=20·2048 in block 7.

For two different masks giving hits, their difference projects into a fixed space of dimension at most w_a/k. After recomposition all offsets cancel, including the contribution of the independently fixed B0. Hence the same invertible mask difference and digit pivot argument as in suffix.md gives probability at most 2·2^(−(N−w_a)) for this fixed pair. We have dropped all other observations before charging this probability. If N−w_a≥300, counting ordered pairs and dividing by 2^129 costs less than 2^(−128). A hit with no distinct companion adds at most 2^(−129). This suffices for blocks 7 and 8.

## The last low plane of block 6

Here N=43008 but w_a may reach 43108. Choose the varying S1 row among the four whose final position 149 is the first slot of a fresh product, disjoint from the products supplying positions 128–148. At least one of the four avoids all missing indices for δ≤2. Keep the projected low plane at this final position alongside the recomposed full positions. The combined space has dimension at most w_a/k. Let t be k times the dimension of its projection onto the complete positions. If t≤N−300 use the preceding pair count on that projection.

Otherwise its kernel on the complete positions has normalized dimension at most w_a−t < 400. For fixed masks of **different supports**, fix just the chosen S1 row's products supplying the complete positions. They determine the complete part of the difference. Thus the low-plane difference lies in a translate of this kernel. There are at most 31^400 possible logical low-plane differences. Indeed coefficients lie in [−15,15], and for k=2 one projected pair has at most 31² values, injective since 2·30² < q. Use a pivot projection on the translated kernel.

Each such low-plane difference determines the fresh S1 slot x. Modulo 16 it equals the convolution of x by the difference of the two masks, since the unknown offsets cancel. On each stride of 16 coefficients use the ramification argument in foldlaw/argument.md. In the integer ring modulo Y^128+1 the prime 1+Y has 128th power associated to 2. Different supports make the mask difference nonzero modulo 2. Any two possible x must then differ by a multiple of 8, hence coincide on [−4,3]. The fresh product remains uniform given the chosen complete products, so a prescribed first slot costs at most 2·4^(−2048) by the digit pivot bound. Counting all ordered pairs divided by 2^129 gives at most 2^129·31^400·2·4^(−2048) < 2^(−128). Hits with no companion of another support cost at most 2^(−98). This gives a bias below 2^(−97) on both character cases.

## The diagonal examples and prices

For either diagonal, each local observation maps to just one big tape index. Bound p_a directly by summing the local group widths with the shift allowances over indices in that output row. For block 8 row 0 use the same one-position allowance. Even there N−w_a≥26052. Blocks 0–5,10,11 require no replacement or extra A0 or D0 observations. The same complete-position argument applies to every row there. For block 9 use suffix.md with the twenty independent rows and explicit per-row widths. The minimum margins are checked in repair.log. Thus in these examples all ten rows in each of blocks 0–11 have the required separate comparison.

For each extra image the original price is capped at one. Pay 2^(−150) before first-success selection when B0 is replaced. Then apply pricing.md on the nonnegative comparison, with bias 2^(−97) on **all** nonconstant characters, using the full Fourier mass only. Include structural zeros as there. The first-success factor 1.000421 fits this fee and the Fourier fee within the old reference for every allowed band and weight. Hence the corresponding positive excess is zero. Use the revised cubic comparison with the same fees to obtain the numerical bounds above. For each extra position the saving is minimized over allowed bands and summed over the least favorable subset of that size, so it is valid together with the earlier 22 selections. Although these tests give stronger bounds under their rank hypotheses, they leave the original multiplier and response charge unestimated at the diagnostic scale.
