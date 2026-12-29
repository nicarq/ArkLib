# Terminal energy with no last compression rank or admission floor

**Which hypothesis does this remove?** In the [terminal estimate](finish5.md) the final binary rank V₃ and the lower bound on L4 admission are both unnecessary. This applies to the whole energy range. The L5 floor was already optional there. In the [unrestricted theorem](../unrestricted.md) the remaining conditions for this particular terminal argument are F₃, B₃, d₄=0 and C₅≤0. This does not establish their probabilities or remove V₃ from a different application such as the fifth-stage estimate.

For every fixed input and query in [Stock.Challenge](../Challenge.lean), in the original shared-setup experiment,

    Pr[reach X₆, F₃, B₃, d₄=0, C₅≤0, E₆≥36,624,205]
        < 2 · 40.96 exp(−96) < 5 · 2⁻¹³⁴.

Here E₆ is physical terminal source energy. F₃ and B₃ refer to the 96 T₃ images and the four reduced B₃,D₃ polynomials in [earlier](earlier.md). The loss d₄ refers to T₄ before its exposure, and C₅ is [the actual omitted energy correction](../images.md) from T₅. The [terminal admission estimate](../uniform/range5.md) therefore supplies [TierEstimates.terminal and CommonEstimates.terminal](../TierBudget.lean) on a retained event implying those four conditions whenever reached. This is a written proof with exact arithmetic checks. The algebraic estimate invokes a classical Weil bound. No Lean verification of this probability estimate is claimed.

## Retaining the later comparisons

Use the pointwise costs and notation of finish5.md on the original observation tree. For U=U₅≤1,780,000, [masklist](masklist.md) gives the same .155 exp(−96) price times 4096/100 with just F₃,B₃ at the earlier stage. Use the full 4096 selection multiplier for L5 throughout. For larger U=x use

    40.96 min(1/40.96, exp(−r(x)))

for the principal estimate. Here r is the same maximum of the nine lines and zero in finish5.md. On the face ρ₆=0 use the same expression with max(0,64−.000060(x−1624000)). Taking the minimum with one is on the original conditional probability. The common later endpoint exclusion 2⁻¹⁴⁶ is already in the small-U cost. The two estimates can be added using the whole point for the principal estimate, since the upper bounds are nonnegative.

After these steps the new positive integrals concern only the four response-fed rows, the selected L4 response and the common L5 point. Use the actual selected subprobability on F₃,B₃. Throughout, the last 8192 binary entries of X₄ may be any function of its history and setup before the L4 proposals. In particular there is no assertion that holding the compression output fixed preserves uniform T₃. The [character estimate](projective.md) and [word comparisons](listgrid.md) bound the principal tail with the set E of low axes removed. The remaining positive terms are given here. The procedure does not resample the setup, add any attempt or alter a message.

## Projections on the removed axes

Use the clean rows 0,1,3 as in projective.md, and the single remaining row 2. At j<52 the clean rows avoid the last bits. For j≥52 row 2 avoids them. For each comparison involving only these indicated entries, no list is needed. Use the T₃ grid on F₃,B₃ and the independent donor comparison of finish5.md checked by kernel5.density5. It makes a chosen low cell in each response column independent after fixing the other cells. Its multiplier, including all 4096 possible L4 selections, is below 6900. The mask used in the estimates below can be any accepted mask. In particular the 6900 includes no change to independent unfiltered masks. At u₀ the affine rank failure of a fixed n-dimensional projection on M samples costs at most 2·32^(−4(M−n)) before this multiplier.

The set E has at most e=44 binom(24,11) members. Test at u₀ each of the three whole clean rows on its 52 samples and each of eight disjoint blocks of two pairs in row 2 on its 12 samples. In row 2 group the four weight-one pairs two at a time and likewise the twelve weight-two pairs. The dimensions are respectively 32 and 4. Any failure costs its price times e/Q for this term. Off failure the minors may lose rank at at most 3·32+8·4 values. Put those values and u=1 in a set of at most 129 values.

At all other removed axes use the following upper tail. Let Tₙ(x) denote the even moment bound of rare5.tailfn(n) for a block average to exceed x/896. Use homogeneous weights except for n=128, when there are 32 single and 96 double weights. For deviations at or below the base 1711.5 take one. Indeed each nontrivial character on such a block has mean of modulus ≤8/Q by the derivative estimate, since the span at the selected axis is full. The true low energy has the Fourier sum bound 38000, and its independent even moments are bounded by ηⁿ times full-grid moments as in finish5.md. Apply Jensen to the even power of the positive part of the average deviation, with weights proportional to total block weights. The block need not be independent of any other block. Writing Δ=x−896·1711.5, the bound per removed value is

    T₁₂₈(896(1711.5+3Δ/(5·672))) + T₁₆(896(1711.5+2Δ/(5·224))).

This divides the necessary excess between the three clean rows and row 2. Multiply by e/Q.

## At most 129 remaining values

For u=1 use T₄(x)/Q as in the high-only partition of finish5.md and mat5.py. Constant coordinates have energy at most the base on passage. At finite ratio R=u/(1−u) use individual lane pairs. For a clean pair require affine rank two at u₀ on its first 14 samples. The probability bound for failing is multiplied by 129/Q and summed over 48 pairs. On success there are at most two candidate roots where rank can drop, determined before the other 38 samples. At a prescribed finite ratio any affine hyperplane costs at most a=3·63/32² per remaining sample, by the isolated offset proof in finish5.md. This uses only the chosen independent donor. Starting with at least one sample, failure to reach rank two permits at most one increase, so its joint price per root is a³⁸+38a³⁷ before the donor multiplier. Pay these possible losses at 1/Q per root. This argument bounds the number of bad roots even if the choice of E itself depends on the remaining samples.

For row 2 use the first four of its twelve samples at u₀. Charge initial failure on any pair at 129/Q times its probability. Off such failure, for each pair the expected number of finite values where that pair is deficient is at most

    6900 · 2 (a⁸+8a⁷).

Average this count with the physical weights of those pairs divided by 224. Thus the expected number of values on which the deficient weight exceeds 224/3 is at most three times the display. This estimate uses no independence of the failures.

At any other finite value charge the deficient weight at 5124 per word (five low squares plus four). Apply the same Jensen argument to the remaining full pairs with n=8. The threshold for their average is at least

    (x−(224/3)·5124)/(896−224/3).

Multiply the tail by 129/Q. On the values with more deficient weight permit the entire row 2 at its worst, giving the clean average threshold (x−224·5124)/672. Use the eight-word bound times the expected number of such values divided by Q. All decisions to use these bounds are fixed before integrating the six remaining axes.

## The last face and the total

When ρ₆=0, all j<32 are clean on rows 0,1,3. In each of these rows group the four weight-one pairs and make three groups of four weight-two pairs. At u₀ test each such block for affine rank eight on the 32 samples. Charge the twelve failures times 1/Q. Full rank at u₀ suffices for a nonconstant interpolation over the six remaining axes, which include u. No further exceptional low values are needed. Charge row 2 as before at 224·5124, and use the 32-word homogeneous bound on the clean blocks.

In [listprice.py](listprice.py) the integration starts at x=1780000 and uses the positive increment of the price at x+2000 over its last value, starting from zero. Multiply by the upper bound for the tail at x and sum up to the point where the upper price reaches one. This is the same telescoping proof as in finish5.md. The total price is checked by rational inequalities. Run the earlier calculations of pair.md, finish5.md and [masklist.md](masklist.md) and the new checks with the original directory as working directory and a fresh output path.

    python3 -I -B replay.py /tmp/akita-last --section mask_list --section last_bits --section fifth --section terminal
