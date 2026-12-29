# Two pre-image tests for the remaining T₃ expense

Use the five-row version of imagehash.md and the first (no B₃ or V₃) row of the paired estimate, with its mask/shape calculation adapted for the fifth donor. Assume the weak or damaged lift. There is no intrinsic X₂ row rank assumption in this note. The two scalar image inclusions below are **sufficient conditions**, not yet priced. Both use the actual map coefficients after the L2 proposal and point, before observing T₂. On their intersection the remaining correction C₃ assumption is unnecessary. The new exclusion is <2⁻¹⁴⁹ in addition to the cited earlier exclusions. Use smallgamma.py.

## Directions

Use ordinary 128-word setup cells. Restrict changes to [64,4096), with exterior root corrections as in universal/response.md and universal/damaged.md. On these cells form a map H for the following increments at their realized multipliers.

* D₀, all T₁ products, the upper product with Z₁, D₁ and all four B₁ formal products, and the first Y compression formal products at levels 0 and 1.
* All 120 T₂ products on bands 0 through 3, and both D₂ reductions.

Keeping H fixed suffices for the current argument. The root correction preserves T₀, the root upper product and B₀ outside the ten T₂ bands. Both first H-branch compressions and all second compressions through level one use the held 64 cells once their inputs are given. The high T₂ bands are unchanged. After the independent B₂ substitutions of imagehash.md all remaining binary cells of X₃ are fixed by D₂ and the same 64 prefix cells. No B₂ constraint belongs in H. In particular this is a projection for the positive integral after the hash comparison. It does not assert T₃ is conditionally uniform on the original affine leaf holding B₂.

Write H(I) for the scalar image on cells in I and C(J) for the eight copies of offsets J at stride 512. Put Z for the 48 T₃ maps using rows 0…5, with coefficients determined by the selected L2 response.

## Test 1

Use J=[64,109). For each j in J and each of the two indices r in [0,6) congruent to j modulo three, put c=(512r+j)/3 in K. The 90 entries are distinct. Put y=1024·24+c−15808, d=y−128·(55 if y<82·128 else 82) at each such c. Make Q from [64,4096) by deleting

* C([64,111)),
* c+1024b for c in K and b=0,…,3,
* all d and their other halves d xor 1,
* [192,200) and [432,440).

Require H(C(J)) ⊆ H(Q). There are 3207 cells in Q. This is weaker than requiring Q to retain the whole earlier image.

Use the right inverse on Q to vary freely the eight cells at each j, taking all other positions outside Q zero. Select the section from the two restricted maps only. On failure define a default, for example any fixed rule on a complement to the image. Test surjectivity of Z by these directions. For the incidence estimate use the 45-product comparison of universal/complete.md, allowing its damaged extension. Fix a prospective L2 proposal and use the fresh T₁ letter of X₂ row 24 at each of the 90 columns c. The letters are distinct independent cells on the radix-16 extension. Neither restricted direction map sees any of them. Indeed they affect T₂ at just the four deleted c positions, the late B₁ at just the deleted pairs, and D₂ only through the opening of row 24. Earlier Y compression maps use reductions held on the comparison. These three deleted sets are disjoint from C(J). On passage each fresh cell affects the response triple beginning at j in its own row and no other positions. Its balanced low plane has maximum atom at most 2⁻³²⁰, by the 80 packing pivots and odd mask of rank/forward.md. Use the balanced low residue even off passage. The two subsequent digits can be extended by the full quotient there. Corrections on Q never use the triple. Test j in increasing order so the later two digits do not enter the present or earlier tests.

Here are the precise dimension counts from rank/halving.md and universal/beyond.md. Classify a dual by its active pairs {r,r+3}, r=0,1,2. For a fixed nonempty choice of h pairs the initial dimension is 2048h. At one step let K' be the survivors before testing the pair. Holding the other fresh letter fixed, the subspace surviving at a given letter value has projection on that row of dimension at most the dimension lost at this step, except at at most one value. Indeed the intersection for two values is the common survivor space with zero row projection, since transpose multiplication by the difference is invertible on both signs by shortness. The sum of dimensions for those two survivor spaces minus the common dimension is at most dim K'. Apply to each of the two rows, at combined atom cost 2·2⁻³²⁰. After a three-step cycle, each final pair projection has dimension at most twice the corresponding step loss. Summing gives at most two thirds of the initial dimension. Twelve cycles leave ≤16h dimensions. For each exact-support candidate among these, three more cycles give three tests per active pair, each with a nonzero row fixing at most one letter given the other. Later tests may depend on earlier letters. This gives the 2⁻²⁹⁵ bound of the checker with density two and 4096 proposals. All rank incidences here and below are assessed on the original subprobability before imposing the image substitutions, with their earlier failure prices separate.

## Test 2

Choose the greatest structurally active row r among X₂ rows 16 through 22 by the test in universal/grouped.md. If none is active then row 9 vanishes in X₃ and all eight outputs cost zero. Otherwise set

    W = ⋃_{i=16}^{22} [8(10i+4−162),8(10i+4−162)+8),
    P = the indicated interval for i=r,
    R = [64,4096) minus C(W).

Require (H,Z)(C(P) ∩ [64,4096)) ⊆ (H,Z)(R). There are 3592 cells in R. The source restriction covers all eight bands for r>16 and the last seven bands for r=16.

At these eight offsets repeat the same scalar halving, now using a section on R for (H,Z). Use the eight fresh digit cells of the one field product Y(r,4) of T₂. In pricing this rank failure keep X₂ and the first 256 big slots, and hold the other high setup bands. The remaining high products on band 4 need not stay fixed. Their only occurrences in the row-9 map are at W, which the correction avoids. The chosen directions themselves see just Y(r,4). For its marginal uniformity use the exterior directions of universal/lastpair.md, varying band 4 with at most 511 equations for D₀. For a fixed nonzero functional the pullback determines the entire short row by the sign pairing and short injectivity of grouped.md. The count allowing every choice of this functional and the D₀ dual gives q^(128+511−1024) on the prefix marginal, by the uniform nonzero segment of a fixed F product. This covers rank failure. The high projection is needed for this incidence estimate alone. The actual test for T₃ preserves all high T₂ products.

Starting at dimension ≤1024, seven successful halvings leave ≤8 dimensions. Each atom costs 2⁻⁵¹² on the extended digit grid, hence the last test suffices at total cost <2⁻²⁵⁴. In the seven-band case the remaining product in band zero uses only the first 64 setup cells and the held T₂ products, so the other directions automatically preserve it.

## The single interior product in the sparse case

If only r=16 is active, row 9 uses just Y(16,2)…Y(16,9) and zeros. On its original marginal keep the first 256 big slots. Each of the six high products is then independent uniform since the short row is a unit in some cell. An accidental zero costs ≤q⁻¹⁰²⁴ by grouped.md. This marginal ignores all prior stopping and other readings, since the seven structural statuses and the multiplier of this row need only the original fixed root data and its prefix.

Extend the six products to the full radix-16 grid at density η^(6·128)<2. At the interior product these give 48 independent packed short cells, with the two lower images contributing a translation determined by the prefix. Two distinct inputs collide under a uniform prefix with probability exactly q⁻¹²⁸ by shortness of one nonzero difference. The translation cancels. By expanding the collision probability of two independent inputs, then Cauchy and Jensen as in universal/frozen64.md, the mean total variation from uniform is ≤½√(q¹²⁸·2^(−48·512)). This unconditional prefix average remains an upper bound after restriction to nonzero multipliers by nonnegativity. The independent-field tail above 175000 has cost <2⁻¹⁵⁰ via tilt .004 and the extend-to-grid price in smallgamma.py. There are four possible top digits at fixed lower digits, with absolute values 0,1,1,2. The checker uses the six low-digit factors and weights 1 and 2. For the combined exception the actual extension density is <1.001 and the checker has over one bit extra at this threshold. Charge this event before any exponential steps.

Relative to the normal grid price the loss at the retained ceiling is at most s(175000−115248), by Jensen. In this case 58 unintegrated T₂ products are structurally zero, those from rows 17…21 and the first eight of row 22. The donor set does not meet them. In pairedtrace.md and halfpair.md retain the original center a₀ and deduct twice their mean credit 58·8·4816 from the energy term in a₁. The centered T₂ upper moment remains valid by extending the centered zero-sum lists with independent dummy grid entries of exponential mean at least one. At raw tilt t in units per million this saves at least (t/10⁶)·54.25·58·38528 after the paired average. Since t/10⁶≥s/1024, this suffices including in the smaller opening region. Equivalently add the missing product's excess to the a₁ branch at twice its required cost before splitting. This argument partitions by the fixed returned root proposal and never sums a full price independently on two cases.

## Where to use the tests

Retain the rank implications and sparse ceiling on the actual paths. Test 1 and its Z conclusion require no T₂ readings. Test 2 uses only earlier variables and its rank implication uses exactly the row-9 readings beyond those, none belonging to the chosen donors. None of these indicators uses measured B₂. Charge the sparse ceiling first, integrate open12 on the original paths, remove the second B₂ and apply imagehash with the five donors. Drop its setup and high-projection indicators. On the resulting earlier marginal with external independent B₂ fields use the two projections here to integrate the remaining T₃ images before applying the M split. Restrictions using other measured data must have been applied and dropped, or remain unchanged on these directions. In particular the two matrix tests of pairedshape are fixed at the indicated exterior and the M rank test uses pre-T₂ maps. The projected fields and any zero padding cost at most the old independent-grid T₃ price. This proof has no claim for later B₃,V₃ or for probability of failure of either image inclusion.
