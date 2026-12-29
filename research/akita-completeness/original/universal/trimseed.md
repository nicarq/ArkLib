# A single high-rank character without full upper or late readings

Use [pin4](pin4.md), with d the rank of Π on [4,256) holding F. For each fixed λ with d≥65000 the absolute incidence cost for annihilating the actual setup directions, on that common prior, is below 2⁻²¹⁰⁰. This is before any Fourier allowance or deterministic weight. It replaces the high-rank step of [allseed](allseed.md) for [freepair](freepair.md). Use [trimseed.py](trimseed.py) with the checks of [seedlarge](seedlarge.md), [widepin](widepin.md) and pin4.

## Orthogonality and candidate prices

On the actual affine leaves keep the readings of pin4, all Y, A₁ and both formal late slices L₂,L₃ of B₁, and both L1 compressions. The latter are determined at the first four slots after imposing the first formal Y compression J of L1 at the true reductions. The entire X₂ is fixed. The response character integrates to zero unless its linear functional on setup vanishes on the remaining directions. Use the sufficient directions in pin4 on [4,256) before imposing L₃, with the indicated exterior correction. In this argument it is enough to work in low coordinates and impose the sufficient equations there. Write K for this space with F, all 45 raw products, the upper product with Z₁, the a₄ scalar equations including J and the 511 equations for L₂. The latter 511 and J use the true multipliers at the leaf. The last condition on K is L₃=0 for the increments.

After this integration take absolute values. Drop the high-deficiency cases of pin4, for a prior loss below twice 2⁻²²⁸⁰. To count the remaining incidence take provisional values of both late formal products, constructing J at those values before Y. In each candidate experiment J has its actual marginal given the earlier observations. Then Y has its full uniform field marginal, since [16,256) suffices even holding J. At any fixed Y the affine conditional prices relative to the uniform field grids for A₁, L₂ and L₃ in order are bounded by

    q^k_A,   q^k₂,   q^k₃,

where k_A≤40, k₂≤28 and k₂+k₃≤68. Indeed price the equality to a given pair by first reading J at that candidate and then using the uniform fibers for the successive readings. The exponents use the **actual** conditional ranks through J as a linear observation, with all four initial slots held. The bounds follow from the sufficient [16,256) tests. These likelihood bounds include all uniform normalizations, so summing over candidate values uses their uniform average, without any union price. The same holds for the provisional upper. The independent digit extension of Y in the following incidences costs below two. Only Y is extended.

In the middle range we save the entire q^k₃ price. Write f for the response functional at the fixed readings. If the actual orthogonality requirement holds, the equation

    f = μL₃ on K

has at least q^k₃ solutions in duals μ of the last 511 outputs. Indeed f vanishes on the kernel there and the L₃ image on K is contained in its image on the full direction kernel before observing L₃, at the candidate J. The latter has codimension k₃. Thus the weighted indicator with factor q^k₃ is dominated by the **number** of solutions. The proof below sums the corresponding incidence over μ, with no second charge for that deficiency. This compensation matters at the smallest d.

## Rank through the raw products

Apply widepin on [4,256) before any scalar readings. If 32 whole slots are deleted, write d′ for the resulting seed rank after F alone, at least d−65536. Otherwise d′=d. On [4,254) minus the deletion the interior groups are internal and at least 143 big positions of surplus remain before the deletion cost. As in widepin keep a fixed independent part of the seed of size min(d′,M), with M=92000 under deletion and M=129000 without it. Test the 43 interiors before the endpoints. On a single big sign the ordinal-pair count at 2.955 bits per pivot still has over 4000 bits net after q¹⁰²⁴ choices. Both signs have the same margin at two bits per pivot. Charge the two endpoints directly. Thus the rank D after all Y is at least min(d′,M)−4096 off mass below 2⁻³⁹⁰⁰. This is tested on the prior before any candidate prices. The raw interiors do not use the two changing root suffix readings.

Use the [low-entry argument of seedlarge](seedlarge.md#all-columns-including-crossings) without changing the order of the 3072 logical positions or treating any cross-row triple as independent across its entries. Let H be the sum of the two sign ranks of the 6 by 8 multiplier matrix λ. Before any deletion the unrestricted seed has rank 32768H, so

    H ≤ min(12,floor((d+69·2048)/32768)).

The rank lost by the fixed four slots and F suffices for this bound even when a later direction test uses a deletion. The suffix increments after the raw products are nondecreasing in each 16-address block by simultaneous rotation. The same g sum at most 33 per row therefore yields the saving

    D−2112H−3t bits

for a prescribed functional, with t additional arbitrary scalar restrictions. This uses an independent fresh raw donor cell in each column. The direction maps on which the values are prescribed must be fixed through the variation of those cells. Only the logical low input in each triple is priced, by its independent eight choices per coordinate conditional on parity. The later entries of that triple follow from the same donor before the next low is considered.

## For d≥129000

Delete the 32 big slots in [128,192) whose residue modulo 16 is below eight. In each such slot j take the sixteen raw cells at X₂ offsets

    15808+128b+16j+i,    b=55,82,  0≤i<16.

Together these cover every column k in [0,1024) exactly once. The cells are among Y[66:109] in T₁ indexing. Their only occurrences in late direction multipliers fall in deleted slots. Hence the last slice too can be held directly. With t=a₄+1022+2047 the low saving is ≥6406 bits before the price q^(40+68). This leaves over 2800 bits. The bound uses fixed X₂ translations outside these chosen cells on the candidate comparison, including the true compression rules at the candidate values.

## For 65000≤d≤129000

Use X₂ row 25 at k in [704,768), and row 26 elsewhere. These fresh letters occur only in L₃, among the two late slices. In [4,256) they touch 60 big slots, 480 degree-256 chunks. The space K and its projection under Π are fixed when varying the chosen letters. With

    t=a₄+511+2047=11511,
    B=d−4096−2112H−3t,

the zero μ case saves B≥13699 bits. For a prescribed nonzero μ of Hankel rank r we give two tests. In the first, impose on K that the Hankel action on every touched chunk vanishes. This costs at most 480r additional scalar constraints and fixes μL₃ there. The low saving is ≥B−1440r. In the second, a necessary condition is that μL₃ vanish on K intersected with ker Π. Restrict to [4,224). All 220 big positions in this slice have fresh multipliers, from products 82 through 109. The other late slice has no occurrences of these products. The provisional values and J are fixed in the digit count.

For z=min(r,128) put

    b=a₄−2558+511+4095,
    R(d,z)=880z−floor((d+2b)z/256)−2558.

Unless 64≤r<128 and the divisor contains a small sign, the second test saves at least 4R(d,z) bits. Indeed apply the two-rotation shortening calculation of seedlarge first to the complete constraints including Π and the full formal response product. There are at least (220−110)·2048−d−2b dimensions after intersecting with the one-step rotation. Charge all 2558 arbitrary scalar restrictions after that estimate. For r≥128 the full detection argument needs no shortening. Since the transposed equations use disjoint fresh digit letters, each scalar pivot costs four bits. For r<64 the larger of the two tests saves ≥4320 bits after subtracting 64r for the dual count. The second test alone saves ≥6200 after that count at all larger nonexceptional ranks.

For an exceptional divisor one can use R(d,r−64) by removing the single small factor, since the tested kernel for the full divisor is contained in the smaller divisibility kernel. Also use the exceptional-sign sketch in seedlarge. Its details here are as follows. Let W read all degree-256 chunks in [4,224) modulo this small factor. Split Π into big signs as in seedlarge. After F and the two endpoints on that interval the two-sign count gives at least 153·1024 dimensions in the joint sign projection of every degree-128 chunk. If the larger seed rank on either big sign exceeds 82000, use only the cheaper big sign, with at least 153·512 such dimensions and seed cost ≤47000. Otherwise charge d≤129000 in the two-sign count. In both cases the rank for W on that kernel after Π is ≥13836 by the consecutive-pair argument of seedlarge. Indeed the degree-256 tests and the one-chunk-rotated tests together detect every small sign projection. This also gives the rank on [4,256) before the interior equations.

Take a fixed independent random linear sketch into 13836 scalars as in seedlarge. Preserve its rank through the 43 interiors. In testing each last use the 222 or more positions of pin4, avoiding both changing root suffixes. The earlier multipliers, Π and fixed sketch are independent of the varied digits there. The single-sign test on a used sign now has ≥113·1024−82000−13836 pivots. Both signs together have ≥113·2048−129000−13836. At two bits per pivot the surplus over the dual count exceeds 6000. Averaging over the auxiliary sketch costs at most 1/(1−1/(q−1)) by the same surjectivity argument. Thus except for prior mass below 2⁻⁵⁹⁰⁰ the available W rank is still ≥13836. After the scalar restrictions on K this leaves 2325 pivots in the second test.

The exceptional dual count at rank r is at most 8q^(2r−64) by specifying the small factor. The larger of 4·2325 and 4R(129000,r−64) saves ≥6200 bits after the exponent of this count. Consequently all middle tests save at least 4320 bits before q^(40+28). The remaining 2144 bits cover 256 rank choices, constants in the counts, the grid and proposal factors and both ranges of d. Including the separately bounded prior tests gives the claimed 2⁻²¹⁰⁰. There is no joint rank assertion across the frequency list.
