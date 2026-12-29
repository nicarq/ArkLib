# Sparse repeated rows with arbitrary entries and unrestricted ordinary opening

Work in the honest ideal law of historymass/README.md in research/akita-completeness at 6e9f3ab2d. The fixed full-field input and ordinary query precede all setup and proposal draws. Keep every reused setup address, every selection, the actual colex proposals, and the 73,231-byte plan with six radix-eight root response slots. Write H₃ for reaching L3 and exhausting all 4,096 attempts there. All paths below are relative to that research directory. This is a written proof conditional on the indicated existing written comparisons, with new exact finite arithmetic. No Lean claim is made for it.

**Result.** Let every nonzero native row be the same arbitrary nonzero row V, with zero rows elsewhere. If its active set S passes the four deterministic support checks below then

    Pr[H₃] ≤ .002353463.

The derivation below first gives .002378358. The final [weight calculation](audit.md) tightens that estimate by evaluating the earlier groups directly.

No column condition on V is needed. In particular V can have arbitrary entries in [0,640) and zero elsewhere, so both native ranks can fall from one to zero on deleting these columns. The 314-label set

    i mod 4 = 0   or   (13 i² + 517 i + 1) mod 1031 < 64

passes. The program fixed.py also verifies a family with 543 freely assignable label bits. The earlier bound in pooledcost/fewrows/README.md required at least 1,001 active labels. The present result concerns a family of supports with a different row hypothesis. It leaves arbitrary roots, later-stage exhaustion and concrete seeded execution open.

## Static checks

Use F of order q = 2³²−99 and R = F[X]/(X²⁰⁴⁸+1). Let K be the degree-four opening field in moving/points.hpp, with its fixed coordinate basis. Write σ for either square root of −1 in F. The polynomials X^128−σ and X^64−σ are irreducible by the same factorization as in retained/argument.md. For each i its eleven slots start at p(i)=16768+11i. Write 256r+c=p(i)+u for 0≤u≤10.

1. Use the h=8 placement tests of pooledcost/activity/README.md. Each r=65,…,109 has an entire active label, each c has at least eight active slots and for each b=0,…,11 some active slot has 1024b≤48c≤1024(b+1)−16 and (8u mod 11)≤2.
2. For each b=0,…,11 require one active label with at least eight slots in the same r<109 and with 0≤3c−64b≤62. Require 32≤3c−64b for b=6,…,9 instead of the lower endpoint zero.
3. Put s_i=1 for i in S, zero otherwise. For each a=0,…,7 require the vectors

       v(k,a) = (s_{128b+k} for b=0,…,7; s_{8k+a})

   for 59≤k<128 to span the vectors with 0≤k<59 over F. Full rank nine suffices.
4. For slots h=0,…,255 take multilinear weights w_h of eight bits at a chosen specialization. The common weight factor can be dropped when nonzero. On 66≤r≤108 define

       Ω_{ru} = sum of w_h s_i over h with 256r+h=16768+11i+u.

   Require some F specialization with rank 11 on rows 66–95 and on 96–108. Next for each target a=0,…,9 delete rows meeting the protected addresses, meaning {2r,2r+1} intersects J=64a+{12,13,26,43,…,52}. For each σ require a K specialization with rank 44 over F of

       K^11 → (F²)^{remaining rows},    v ↦ πσ(Ωv),
       πσ(z) = (z₀+σz₁, z₂+σz₃).

   The test can use different specializations for the different assertions. These are polynomial witnesses, with no change to the physical query or point law. The code uses ratios θ_i in K, weight proportional to the product of θ_i over set bits of h, hence actual point coordinates θ_i/(1+θ_i). A common scaling is absorbed into the input. The program checks all distinct deletion sets. Its subcube freezes all locations used at the sparse specializations along with a basis for each test in 3 and one witness in 2. The mandatory residue supplies 1.

## A fixed observation space

On a raw L0 proposal let C be the sum of the active masks. It vanishes with probability at most 2^-128 by fixing all but one, since the raw 128-bit rule is injective (maskrank/fixed.md). Otherwise it is a unit in R. Indeed its coefficients have absolute value at most 2048, so any nonzero pair at distance 1024 is nonzero on each factor by the sum of squares test. Write P_j=[C V_j] for the representative in degrees below 2048, with V the common 2560-column digit row.

We describe variations on the shared setup U keeping the observations of pooledcost/freeprefix/prefix.md. A width-256 chunk has index t=88k+d, 0≤d<88. In the eight ordinary B₀ products its multipliers are s_{128b+k} times one common digit chunk indexed by d. In D₀ the multiplier is s_{8k+floor(d/11)} times one common digit chunk indexed by d mod 11. This follows from moving/history.hpp, moving/points.hpp and law/prefix.hpp. It uses equality of the partial evaluations of equal labels at the fixed query. The B₀ statement holds on fixing T₀=MU. Chunks in the first 640 setup entries have k≤58, and all chunks with 59≤k<128 lie in entries [640,1408). Fix a linear lift of each first-640 chunk to copies in this latter interval using opposite coefficients in test 3 at the same d. Every such change cancels B₀,D₀ at fixed T₀. These lifts use S alone.

On these lifted changes impose just the ordinary polynomial equality

    ∑ P_j ΔU_j = ∑ D_t Δu_t = 0,                         (1)

where u_t is the original width-256 variable in the first 640 entries. Each D_t is the sum of the shifted P_j from the chunk and its copies, with their chosen scalar multipliers. The output has dimension at most 4095. Reduction and cancellation of C show that VΔU=0, so T₀ is indeed preserved. The ordinary A₀ is preserved since both terms in its defining difference are unchanged (pooledcost/strips/repair.md). These variations preserve the indicated ordinary data regardless of T₀. Upon holding the first 32 entries they preserve the binary chains too, hence all of S₁. All laws on observation fibers used below follow from translation of the original uniform setup on affine fibers. The observations fixed after T₀ are affine there, including nonlinear data determined by previously fixed values. No independence between the repeated rows is used.

Restrict (1) to any strip of whole setup entries. Its dual dimension is at most 4095. In the subspace of paired coordinates with one fixed small sign it is at most 2047. Indeed write every 128-cell as a low and a high 64-vector. The map is L(u)+X^64 L(v) on the two collections. Its image dimension d is at most twice rank L. On the kernel of projection to the chosen sign it has rank exactly rank L, by injectivity of multiplication by a nonzero polynomial 1±σX^64 in the ordinary polynomial ring. Thus the paired intersection has dimension at most floor(d/2). This argument also applies when corresponding 128-cells in a group of chunks are recombined in the dual with scalar weights, as the primal then uses the weighted sum of their D_t.

## Through block 28

Use the same separate observation orders and nonnegative tests as in pooledcost/oneequation/products.md. On each indicated strip vary one target and keep every other target fixed, repairing outside the first 640 as above. No other target sees those changes. With a further d scalar constraints the list of logical source patterns permitting loss of output rank has size at most

    L(d)=q^128 16^(4095+d) + 2 q^64 256^(2047+d).

Indeed fix an active output functional at the target, undo multiplication on the active components and the packing as in frequency/argument.md. On one sign a projected logical pair has at most 256 values and determines both original digits by shortness. The two dimensions above each increase by at most d. A failed joint rank has a nonzero functional on at least one target. The test uses a fixed list before the observations counted as d are read.

* Blocks 0–11 use full strips except offsets 32–63 in blocks 6–9. Observe T₀, the ordinary data and the first 32 entries when needed for the suffix. The other blocks use T₀ and the coins only. In every case (1) supplies the changes on that strip. On local response passage a list hit for each of two distinct choices of the mask at r determines the eight slots from check 2 by the two-mask divisibility argument of response/response.md. The list here uses only the earlier coins and fixed input. The common active T₀ row is marginally uniform by a nonzero short entry of V. For fixed mask pair and other coins, counting completions of its digits bounds the two-hit mass by L(0)² 8^(256(88−64)) q^-2048 < 2^-6000. This argument does not require injectivity of any other row. Conditional squaring and the 2^-129 diagonal give the single-hit bound 2^-128. Charge 120 tests.
* Blocks 12,13,16–22 use the unconditional whole-block comparisons of exterior/argument.md as in pooledcost/oneequation/products.md.
* For blocks 23–28 and the first-four-and-a-half T₁ products in block 15, first observe **only** T₀ and the fixed coins. The linear readout on this fiber has rank d either zero or ≥1024, by the R-module argument of pooledcost/oneequation/products.md. This uses the full kernel of V, before (1). Whole or half endpoint reads detect a varying factor ideal. In 23–28 take one complete active label in a row 66–108 of the strip. For the two corresponding setup entries with coefficients V_j,V_k the variations (V_k v,−V_j v) preserve T₀, or use (v,0) if both vanish. At least one fixed coefficient is a unit. Zero readout rank forces 2048 independent equations on distinct positions in the two native digit slots. The grid pivot bound of pooledcost/strips/repair.md costs at most 2·4^-2048. Such a label exists by check 1 and the ranges in pooledcost/oneequation/single_count.py.
* At d positive, a target strip contains the whole encoding of this readout. For 15 use only targets 1–9 at offsets 28–63 and omit image 150 throughout. Charge the list before observing the readout, whose linear part is fixed by T₀. Its mass is ≤L(d)q^-d<2^-6000 since the ratio decreases with d. Once the readout is fixed, changes satisfying (1) and its d restrictions still preserve the ordinary observations. For 15 additionally hold the first 32 and the point to fix the remaining source. There is no charge for those entries on the selected strips. The zero-rank branch of 15 and block 14 use the opening argument next.

## Opening strips 14 and 15

Use rows r=66–95 for 14 and 96–108 for 15. Their two big entries each lie inside the target band by the layout of pooledcost/oneequation/opening.md. Omit target zero of 15. The first 32 entries are unnecessary in 14, and are disjoint from the tested bands in 15. The multipliers here come purely from the native slots of S₁. The point has twelve independent coordinates in K. Recompose across the eight radix-sixteen planes of each 256-chunk. For a fixed output functional λ the pullback on the recomposed strip uses multiplication by the packed E₁ words themselves, since packing and the pullback are linear. The recomposed dual subspace of (1) is fixed before T₀, of dimension ≤4095 and with either single-sign intersection ≤2047. For a nonzero λ, membership is necessary for rank failure.

Specialize the eight slot bits by 4 and the four lane bits to use just lanes 0–3 with weights forming an F-basis of K. For example use ratios the first and second nonconstant basis vectors on the low two bits and zero elsewhere, as verified in fixed.py. Thus the r outputs as functions of the eleven repeated native slots carry all 11·4·128=5632 formal scalar coordinates, by the rank 11 assumption. For one sign the projected coordinates at distance 64 give 2816 formal pairs. Their identification after undoing packing is exactly the projected identity in frequency/argument.md. Multiplication by λ is invertible on every active component.

For the actual T₀ on the independent centered 32-bit grid, the 5632 digit variables have point masses bounded by 2^512 8^-5632. Indeed they come from 512 words, eleven digits each. The 4 lanes select those same words in every width-256 layer. The grid density from q is <2. For two active signs pivot on ≥5632−4095 digit variables. For a single sign pivot on ≥2816−2047 projected variables, each determining two digits by shortness. Union over projective λ, at most 2 q^127 or 4 q^63 respectively. The resulting exception per target is at most

    4 q^127 2^(512−3·1537) + 8 q^63 2^(512−6·769).

Off this exception, the linear map in λ to recomposed pullbacks modulo that fixed subspace is injective at the displayed specialization. A minor of order 128 in the actual point coordinates over F is nonzero, of degree ≤128·12. Charge 1536/q per target, for at most 19. The test is determined by T₀, the earlier coins and the point. The required uniform comparisons then follow by translation. No rank agreement of the ordinary lift with the particular observed value is assumed.

## Block 29 by two half comparisons

Use pooledcost/freeprefix/opening.md on each of the two consecutive 64-word halves of each target, with its own choice of observations. Every nonzero functional on a half uses both small signs. Fix a target a. Let J be as in check 4 and W=64a+[43,47). Hold the first 32 setup entries, T₀ and the ordinary data, thus S₁. Separate the three low lane bits y in K³ and the other nine point coordinates ρ. We give common good events depending only on the earlier information and ρ, before y and the paired independent copy z. Write Hσ=F[X]/(X^128−σ).

On all first-640 entries outside J and the first 32, let s be the rank in (1). These entries are called outside in the remainder of this proof. If s>0, then s≥256 by polynomial multiplication on any one nonzero chunk. For either sign consider the projected digits of D₁(y) on outside chunks in Hσ. In particular each retained native row in check 4 uses sixteen chunks, eight per big entry. Recombining these with powers of sixteen yields πσ of the four field-coordinate arrays of E₁, now regarded as 128-coefficient elements of Hσ. This follows from moving/points.hpp lines 87–100, moving/history.hpp lines 173–181 and the digit order in law/prefix.hpp. This projection uses distance **128**, unlike the small output projection in block 14.

### Short polynomial relations for s positive

Let m be the number of outside chunks. A polynomial relation among the D_t in (1) of degree at most e means a vector g of polynomials of degrees ≤e with ∑D_t g_t=0. Put e=floor((s−256)/21)≤182. On either sign their evaluations span a subspace over Hσ of codimension ≤21 in Hσ^m.

Here is a proof independent of the D_t values. Choose relations in order of least possible degree whose leading coefficient vectors are independent of those already chosen. They generate all relations by subtracting leading terms, using the greedy degree order. Their independence also gives the degree of a combination as the maximum of the summand degrees, so there are m−1 generators, by extending to the rational function field. They extend to a polynomial basis of the entire module by adjoining any vector mapped to the gcd of the D_t, using Bézout. Thus their evaluations are still independent. For degrees d_i of these generators the kernel in m chunks of length 256 has dimension ∑ max(256−d_i,0), so

    s = 256 + ∑ min(256,d_i).

At most 20 degrees exceed e. The span of the other relations therefore has the claimed codimension. Its annihilator Bσ in the space of projected D₁ multipliers has dimension ≤21. Its recomposition to the retained pairs of E₁ rows has dimension ≤21 as well.

### Separating the low lane weights

At fixed ρ, E₁ on these rows is linear in the eight K weights of y considered as independent variables, with 32 scalar coordinates. We need the map to the projected, recomposed entries modulo the recomposed Bσ to be injective over F for s>0. For s=0 take Bσ zero and require rank 32 even after extending scalars to Hσ.

For the witness specialization take the slot values of check 4, and write Ω' for πσΩ, an injective matrix on 44 coordinates even after extension to Hσ. With high lane coordinate x, the effect of scalar input weights z_l in K (l=0,…,7) before Ω' is, for each slot u,

    ∑_l ( (1−x)z_l v_{u,l} + x z_l v_{u,l+8} ).

Here v_{u,l} in Hσ is the 128-term polynomial of lane l from native slot u of the common T₀ row. Multiplication in K acts on its four F coordinates, extended linearly to Hσ. The v are formal scalar variables over Hσ. For actual values the eleven slots of each fixed lane together come from 128 distinct words. The centered full grid has density <2 for the entire native image and, on each lane, comparison to independent 3-bit digits costs at most 2^128 because each of those 128 words uses 11 digits. Different lanes use disjoint words. Hence an affine equation system of rank k on the v costs at most 2·2^(-256k). Indeed select k pivots over Hσ, hold the nonpivot lanes, and charge a density factor of 2^128 for each lane containing a pivot against 8^128 possibilities per pivot. Every digit vector of length 128 identifies a distinct element of Hσ.

For s=0 take x=0. On exposing the eight columns of (v_{u,l}) with l<8 in order, failure of rank eight costs at most 16·2^-256, by the same single-lane argument. After Ω' this gives rank 32 over Hσ.

For s>0 take x of degree four over F. For nonzero z let d be the dimension of the F-span Z of its entries. Before quotienting, the image dimension over Hσ as the v vary is 11 dim_F(Z+xZ). For d<4 the latter inner dimension is at least d+1, since x has no proper nonzero invariant F-subspace. The loss in passing to the quotient is ≤21. Thus at d≥2 the remaining rank is at least 12. When d=1 it is at least one, and at most one projective F-line for Z can allow rank one. Indeed the entire 21-space would have to lie in the image of eleven copies of Z+xZ. Two different two-planes give intersection dimension at most 11 by injectivity of Ω'. Moreover such a plane determines Z as its intersection with its inverse x-translate, by absence of invariant two-planes.

There are ≤2 q^7 projective z with that exceptional Z, and ≤2 q^10 projective z in all with d=1 by counting a line in F^4 and a line in F^8. The union bound for rank failure over F at the specialization is at most

    4 q^7 2^-256 + 4 q^10 2^-512 + 2 q^32 2^(-256·12).

For both cases take a minor of size 32 at the good specialization, over Hσ in the first case and using F coordinates in the second. On returning to ρ charge 288/q by degree 32·9. All exclusions precede y and z. Apply the calculation at both signs for every target, using its own fixed exterior spaces. In particular this proof uses the marginal of the common T₀ at fixed L0 coins. It does not condition the grid on later rank or passage.

### The paired cancellation

In the square of the character average the factor independent of y cancels as in pooledcost/freeprefix/opening.md. The diagonal costs q^-12. On distinct draws y,z the two weight vectors differ and cannot be proportional even over Hσ, since their coordinates sum to the same K unit. Before observing either D₁ product the following statements hold.

* If s=0, the two projected digit multipliers on the outside are independent on both signs, by the stronger rank 32 and recomposition. All outside chunks are free under (1). Thus the two reduced products are jointly uniform in the two width-256 rings by the Chinese remainder theorem.
* If s>0, the difference of the multipliers does not annihilate all the short relations on either sign. Choose one F-linear combination of relations g working on both signs. Two proper subspaces cannot cover a vector space. The variations g_t h for arbitrary polynomial h of degree <256−e preserve (1) and fit the chunks. The reduced difference varies by a unit times h. Thus the largest atom of the reduced difference is at most q^(-(256−e)).

Now permit arbitrary W changes with outside compensation and impose (1), then both full ordinary D₁ products. On W the codimension is at most 4095−s+1022=5117−s. These spaces are fixed before the products are observed. The resulting variations keep all other addresses of J fixed. The remaining paired phase vanishes in expectation on a product fiber unless the logical bit difference on W belongs to a space of dimension ≤5117−s, since both signs are active and packing and the multiplier pullbacks are invertible. The bit differences are ternary and recover the reduced difference (law/prefix.hpp negative). If s>0 the bound on this event is

    3^(5117−s) q^(-(256−e)) < 2^-341.

If s=0, a pattern with k nonzero entries arises from at most 2^(8192−k) pairs of canonical 8192-bit encodings, since every nonzero difference fixes both bits. Sum 2^-k over patterns by projecting to ≤5117 determining coordinates and dropping the weights on all other coordinates. Each pivot contributes at most 1+1/2+1/2=2. Joint uniformity gives

    2^(8192+5117) q^-512 < 2^-341.

Consequently the squared bias is bounded by 2^-340. The same admissible event works for all characters of each half. This calculation uses only the two point copies in Cauchy–Schwarz, with identical physical tape and masks.

## Prices and check files

Use pooledcost/freeprefix/fees.md with the omission at 150, joint grouping through block 28, α=.900 and ℓ=.445. Keep every earlier charge except for replacing the old projection and opening exclusions by the ones proved above. The union bound in fixed.py allows 19 opening-strip tests and 20 target-sign tests on the last block. All other new exclusions including C=0 and the mask pairs total less than 2^-60. With transport 1.000421 the extra cost is below 8300 billionths. The separate response bound from pooledcost/activity/scaled.md is 1+ceil(.445·3789565)=1686358 billionths.

The last block needs half prices. Here is a way to change the weights without importing the large regenerated tables. Refer to pooledcost/freeprefix/prefix_cost.py, column_law.py and prefix_cost.log, and the HALF comparison in pooledcost/bridge/{groups.py,comparison.md}. Use the old polynomial

    P(x)=(580796111909 +327846576866 x +53922644222 x² +1360907618 x⁶)/10^15.

Let w be the common old weight of each of the ten last images. From their total 95671 billionths, their nonnegative correction, and the old quadratic grid law, .0059≤w≤.016. Indeed the old mean w E P(20v/w) is convex and exceeds 95671/10^10 at both endpoints, with outward-pointing slopes. The script half.py computes moments directly by binomial convolution. Replace w by w'=max(.012,w) and shrink all earlier weights by the same factor λ≥.88/.941. For earlier weights the linear term is unchanged. The constant declines, and the quadratic and sixth terms increase by at most λ^-5. The earlier total was ≤518884 billionths including transport and reference density. The scaled constant was at least .84 P(0). The absolute linear contribution is at most

    1.000421 ρ₁₂₈₀ ·20 P'(0) ·2456/(2048·10^6),

by the upward rounding of each plane reference, at most 2456 weighted plane occurrences and normalization at least 2048. Here ρ_n=q/(q−99n). This bounds the increase by λ^-5−1 times the old ceiling less the lower constant plus the linear allowance. It also works on taking the maximum with the structural-zero test. The new earlier total is ≤531234 billionths.

For each of the last ten positions take the class-zero HALF quartic on twice each half energy and average, with weight w'/2 on each. This dominates the actual centered score by convexity and the checked tariff comparison. The two grid means together use the eight-plane law with 16 unit and 48 double digits per plane and total image weight w'. For the Fourier bound use the centered digit norms of frequencies/README.md as in pooledcost/centered/tariffs.py. The total doubled coefficient weight on a half is 224, so the old per-plane norm bounds apply unchanged to x=(2E_half−4816)/400. Compose absolute coefficients, add planes, divide by 2560, and compose with w' P(20x/w'). This is <2^111. Both this bound and the mean are convex in w', so test the endpoints .012 and .016. Including the 2^-170 bias, density and transport gives ≤123018 billionths in all. No independence between halves is used.

The final Y charge is ≤662553 billionths by half.py. Thus the retained-history calculation in pooledcost/population/prices.md gives

    Pr[H₃] ≤ 2307/10^9 + (200/199)(1/65536 + (1686358+662553)/10^9)
           ≤ .002378358.

Run python3 -B fixed.py and python3 -B half.py. The row with floor 12 is used. All prices and probability decisions are exact rational comparisons. The only finite inputs from earlier calculations are identified above.
