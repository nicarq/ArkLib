# Resolving the common peer by linear recomposition and digit differences

Use [carry18.md](carry18.md) after reaching a surviving pair consisting of row 18 and peer u. Write Z and W for the raw words of these rows before digit expansion. The fixed opening rows 12,13 are still held. Add previously removed high rows only after treating the pair. All results below give the full conditional projection through the entire complement, with the same final charge below 2⁻¹⁷⁴ as carry18.md assuming the weak or damaged lift.

At P≥105 the common-peer exception of carry18.md is resolved if **one active interior pair** F[t], F[t+8(u−18)] for t=21,…,27 is related by a prime-field scalar on the whole ring, unless all nine pairs are exactly identical. This needs just one scalar ratio on one interior strip. If all nine pairs are identical, the two X₂ rows and corresponding products agree, so this particular conditional projection is impossible. A second sufficient test uses two unequal ratios on each of two disjoint pairs of independent big sign readings and does not require prime-field ratios.

## Recomposition

Work on one high band and one ordinary sign K, with only pure-sign setup changes in that band. As in carry18.md failure implies

    pack(f(Z)) + β pack(f(W)) ∈ O + λ⁻¹D,

where all arrays are projected to K, f gives the eight digits, β is arbitrary in K, O is the K-span of the two fixed opening rows, λ≠0 in K, and D is the fixed scalar pullback from formal D₀ of dimension at most 447. The combined scalar dimension for fixed λ is at most 575. Work on the original uniform prefix before any selections, fixing just the root proposal and L1 point.

Apply weights 16ⁱ to the eight aligned digit planes and add. This recomposes the field words because the 256-word groups are whole ordinary cells and packing and projection are linear. The resulting map on raw words is A, applying Stock.pack followed by sign projection every 128 words. Its rank is 64 on each cell. A sufficient test on F at each sign K, with no rank P requirement, is

    rank over the prime field of A(Z)+β A(W) ≥ 712 for every β in K.

Here Z,W denote linear maps of the entire setup prefix. The failure price is at most q^(64+64+575−712)=q⁻⁹ for the given band and sign. Individual β may instead be handled separately as below.

For the unequal-ratios test use the surviving pair relation, writing W_t=M_t Z_t on each big sign separately at active interior strips. On each sign choose a linearly independent subset of the seven interior target rows. Find two disjoint pairs of sign and strip incidences in these subsets. Within each pair require the same big sign and two different ratios. The two pairs can be on different signs. For β≠0 each pair supplies at least 512 rank. Indeed the two maps on a pure-sign input polynomial x differ by β A((M_t−M_s)x), of rank 512 by the free first half on that sign. The sum of their ranks is at least this large and the inputs can vary independently. Contributions from opposite big signs on the same full strip are independent since its two coefficient halves are multiplied by distinct fixed ratios on the two signs, and A is identical on both halves. For β=0 each incidence gives 512 rank directly. This verifies the test.

## A single ordinary scalar ratio

Assume now P≥105. Suppose W_t=c Z_t on one nonzero interior strip with c in the prime field, c≠0. Both are full products of nonzero short F rows. If 1+βc≠0 this strip alone supplies 1024 rank in the recomposed test. Otherwise write c=a/b with nonzero integers of absolute values at most 4. Indeed a single nonzero coefficient in the corresponding X₁ rows and its scalar multiple give such representatives by Stock.decompose at radix eight. Multiply the original relation by −a and undo packing on the sign as in [mixedphase.md](mixedphase.md). It reduces to an array of signed digit residuals

    g=b f(W)−a f(Z)

projected in pairs as x±ιy, with ι²=−1. For fixed λ these projections lie in a scalar subspace of dimension at most 575. The values x,y have absolute value at most 64, so projection is injective on the pair by 2·128²<q.

If any aligned pair of rows fails the ratio c, the corresponding raw difference bW−aZ has a uniform half of 1024 field words. Indeed a nonzero big sign on this strip suffices even for the two endpoints. The projected array determines this half by injectivity and recomposition. At most 575 determining scalar coordinates, each with at most 129² choices, suffice. Counting λ too gives at most

    q⁶⁴ (129²)⁵⁷⁵ q⁻¹⁰²⁴.

This applies also at c=1, leaving only exact identity there.

## A common multiplier different from one

Assume W=cZ throughout, c≠1. The seven interior Z products have joint scalar rank at least 7·1024. In fact the seven chosen interior two-row dependencies and two endpoint dependencies of carry18.md together with any extra dependencies among the seven interior target rows are independent. For the seven interior rows the total rank loss across both signs is therefore at most 112−P≤7 out of 14.

Fix λ and freeze the Z words touching the at most 575 determining projected coordinates of g. This fixes at most 1150 words since packing has already been undone. Thus the entire array required by the relation is determined, or there is no solution. Even with all these words frozen at least 7168−1150 independent uniform interior words remain on each affine leaf. Injectivity specifies the complete digit residual at each.

For a uniform field word z, every atom of b f(cz)−a f(z) costs at most 15⁸/q. Reduce a,b to coprime representatives first. If max(|a|,|b|)≥2, fixing the residual in one digit allows at most eight digit pairs because one coordinate of the solution line moves by steps of at least two in an interval of sixteen integers. Eight digits determine z. Otherwise c=−1, so consider f(−z)+f(z). Its weighted sum is 0 or −q as each digit is between −16 and 14. For sum zero the residual digit always lies in {0,−16,1,−15} by carrying, giving at most fifteen digit pairs each. For sum −q, congruent to 99 modulo 256, the low digit is 3 or −13 and the second is 6,−10,7 or −9. These give at most twelve and nine pairs, respectively. Even allowing sixteen for every subsequent digit gives fewer than 15⁸ possibilities.

Thus the remaining price is bounded by q⁶⁴ (15⁸/q)⁶⁰¹⁸. Together these estimates over both signs and all six high bands cost below 2⁻²⁸⁰. See [scalar18.py](scalar18.py). This proof uses no independence between high readings and earlier observations after the projection has been made.
