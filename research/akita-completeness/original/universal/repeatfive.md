# Fifty simultaneous T₂ outputs at native rank one

Fix any nonzero native block repeated identically at all 1024 indices, any ordinary query and a returned root mask. Use the original stock ideal law. Run repeatfive.py and repeated.py. The following comparisons are on good affine leaves, before imposing L2 selection. The exceptional mass is joint and **below 2⁻³⁰⁶⁶**. On these leaves the fifty T₂ products of X₂ rows 24,…,28 on bands 0,…,9 are jointly onto, hence jointly uniform after the indicated observations. No projection to the other 250 images is asserted.

1. **All repeated blocks.** Retain X₁, all T₁ products from 66 through 108, the L1 masks, response, opening, consistency and the actual A₁ and D₁ readings, including D₁ compression. In addition retain any prescribed products among 0,…,65 and 109 whose ring equations have rank ≤21 on each big sign. The rank allowance rises to 37 under the matching-slot hypothesis of repeated.md. Thus for identical packets and arbitrary ordinary query **all T₁** can be retained under this higher allowance. These claims leave B₁ and its compression outside the retained data.
2. **Identical nonzero packets and zero root opening.** If every five-column packet is identical and the common E₀ vanishes, the projection retains the entire X₂, all readings used to construct it, and in addition any prescribed set of at most **twelve** T₂ products on rows 0,…,14. There is no extra unit hypothesis on the sum of the native columns, nor on the actual root-mask sum. This includes the explicit nonzero dense-packet example of repeated.md.

The results preserve the actual L1 stopping decision. No L1 proposal multiplier is needed because the rank calculation uses a prior comparison conditional on the full X₁ and the search tables, which determine that decision. The exception may simply be discarded from the original reached submeasure. The good-rank observation does not license subsequent conditioning on unpriced outputs.

## The projected equations

Use D=2048, R the big ring and S the degree-128 ring. Use t, d, V and W as in repeated.md. The eleven phase products are Y=C(d)V, and the actual product of row i∈[66,109) is indexed by the phase (256i−16768) mod 11. Off the joint event <2⁻³⁰⁶⁷ in repeated.md this circulant with reversal is invertible. Write B for the finer earlier observations in that proof, namely t, W, the first 32 setup slots and the upper setup product with z₀. They determine X₁. Conditional on B the uniform affine law of Y has scalar deficiency ≤4095, or zero under its matching-slot hypothesis. This is used **only** in pricing rank failures. In the actual projection the first 32 slots need not be held.

On band b use big positions j=64b+v, 0≤v<64. Each consumes sixteen ordinary S cells. Before packing the row r∈[24,29) uses at v the digits from big offset h=(v+4) mod 8 in the product of index

    i=4+8(r−16)+floor((v+4)/8).

These are all interior products. For fixed offset h and fixed index of an ordinary cell within that offset, the raw digits occur in eleven packed cells, one per phase. The same eleven cells are reused across the rows and bands. They are treated as eleven variables, never as independent copies on different occurrences.

Take a nonzero tuple of five output functionals on one band, with s=1 or 2 active small CRT signs. On one active sign write the tuple as five elements of the degree-64 field by the trace pairing. The transpose on setup variables at a particular ordinary cell uses the linear combination of the eleven packed cells with these five coefficients in phase positions determined by i, and is evaluated by the nondegenerate field pairing. For fixed h, different choices of v give shifts of this coefficient vector through distinct steps of the length-eleven cycle. Indeed the steps are 256 times the distinct offsets floor((v+4)/8) modulo eleven, while changing r shifts by 8·256.

The eleven translates have rank at least ten. Up to a monomial and the permutation of indices by 8·256, the polynomial of the five coefficients has degree at most four. Over the small sign field every nontrivial eleventh root has degree five since the order of q⁶⁴ modulo eleven is five. Hence only the trivial frequency can be zero. Over a splitting field, diagonalizing the cyclic shifts gives rank eleven or a single dependency proportional to the all-ones vector. **Any proper subset** of translates is therefore independent. In particular one may use up to eight distinct v per h, without a consecutive-index requirement.

Consequently on n such big setup positions the digit-to-functional map is onto the product of the s active small sign duals on all sixteen cells per position. For a restriction on increments by p big linear equations and d' arbitrary scalar equations, the transpose rank on the digit variables is at least

    R_s = (n−p)1024s − d'.

Indeed before restriction the only output loss is projection of each setup slot to its active small signs. The two-big-sign argument of suffix.md gives at least (n−p) times its one-slot rank on the big kernel, and scalar losses then cost at most their number. This applies after fixed linear corrections too if those corrections do not contribute any varying target digits and the pulled-back big equations remain ring-linear.

On a complete independent raw grid this costs at least (8/s)R_s bits. For s=2 use ordinary four-bit raw pivots. For s=1 write each logical pair as x±ιy in the indicated field, ι²=−1. On each group of four the projection after packing is an invertible linear transform of these pairs: the singleton stays unchanged, and on the other three the transform is I∓ιJ with J reversing the within-group indices 1,2,3. Its inverse is (I±ιJ)/2. Each prescribed logical pair determines both short digits, by the sum-of-squares argument of grouped.md. Thus a projected scalar pivot costs eight bits. The number of dual choices is at most 2q^(5·64s). Extending eleven uniform Y products to the radix-16 grid costs below two.

In testing failure of the full fifty-product map, restrict a putative joint annihilator to changes in any one band with a nonzero component. The constructions below keep all other bands' contributions to the functional fixed in the **varying digit variables**. In the second proof some auxiliary correction positions can feed the other bands. Their contributions are fixed offsets depending on the rest of the dual tuple, so the appropriate handling of those offsets is specified separately below.

## All repeated blocks

On a chosen band take local positions v=4,…,59, so all eight offsets have seven occurrences and n=56. Preserve W by correcting each change at a slot of the same residue modulo 11 in [640,1408). This is a fixed R-linear map. Preserve t with one big equation and preserve V with eleven. Impose the extra requested m≤21 or 37 big equations. The first two big slots do not change. Preserve the upper product with z₀ and both first formal compression products of the root. Their known inputs follow from W and t, and the second compression uses only the first two slots once the first outputs are preserved. This keeps all of X₁. Impose the upper product with z₁, formal D₁ and its first compression product as well. As the reduced product with z₁ is fixed when all T₁ are fixed, imposing the upper setup product alone is sufficient **only if the required T₁ are all known**. When some T₁ are not fixed, impose directly the 2047 readings of Stock.aQuotient instead, which are linear with coefficients known from X₁ and the masks. The total scalar charge is

    d' ≤ 2047+510+2047+511+255=5370.

The D₁ first compression coefficients depend on the D₁ value. To avoid conditioning on that value in pricing, the D₁ compression uses setup slots [0,4) only, none of which is varied on any band. Its extra 255 allowance is harmless. All other direction coefficients are fixed by B and the L1 tables. No coefficient of these direction maps needs the Y values when the rank failure is priced. The corrections occur outside every T₂ band. Thus the preceding one-band union applies directly with p=12+m. Pay q^4095 for the conditional law of Y under B, or one in the matching case. The smallest remaining exponent is above 4000 before the common sign, band and grid factors.

For identical packets the matching corrections exist by repeated.md. The first sixty X₁ rows are even shifts of a period-30 sequence, so their big ring rank is at most fifteen. Adding the five indices 60 through 64 and the two boundary products 65 and 109 costs at most seven more. Thus the earlier bound indeed retains every T₁ in this case.

## Full X₂ retention when E₀ vanishes and the packets are identical

### Pricing marginal

Use the earlier observations B and additionally the sixty fixed-input T₁ readings indexed 0 through 59. For each residue modulo eleven the big setup changes of repeated.md at j,j+30 for j=40,…,50 are available with their opposite changes at j+660 and j+690. These preserve W,t,the upper product with z₀ and the first 32 slots. The latter corrections have matching native multipliers and z₀ multipliers by period five. The changes within [0,256) annihilate every period-30 fixed row. The resulting increments on V span the zero-sum subspace by the connected cycle of differences. Hence the conditional law of Y permits all zero-sum changes too: the circulant with reversal preserves this subspace and is invertible on the good t. The other five fixed-input rows vanish since E₀ is zero.

Use as fresh digits only the first **two** of the eight big digit slots of each phase. They are exactly the digits of its first 512 field words, due to the width-256 layout. Holding all other Y field words fixed, the chosen words are jointly uniform on an affine image of scalar deficiency ≤512 by the preceding zero-sum argument. Thus for estimating rank failure one may pay q^512 and use independent field words in these positions, then the complete digit grid at density below two. This does not condition on the actual values of 65,109, the auxiliary products, the suffix or subsequent decisions.

### Actual readings

Preserve W and the first **sixteen** setup slots, t and the root upper product. Preserve both first root compression products. The D₀ input vanishes and the first B₀ compression costs only 255 formal coordinates. This determines X₁ and all actual L1 choices. Preserve every T₁, the whole A₁ quotient and the four B₁ and one D₁ formal products. The retained first sixteen slots suffice for both L1 compression layers given the formal products. Thus all of X₂ is fixed. Also preserve the twelve specified earlier T₂ products. These observations are made in their true order on an affine tree. In particular the B₁ direction maps use the **actual** digit multipliers once T₁ is fixed. In pricing rank failures on this tree only their restrictions to the directions used below are needed.

For any changes at j<640 make the opposite changes at j+660, outside the ten T₂ bands but inside 1408. This automatically preserves W,t and the entire setup product with z₀ by congruences modulo 11 and five. At a high band any local changes therefore work before imposing the extra T₂ products, since all other setup observations use only the first 256 slots. Use v≡4,5 mod 8 in that band, giving n=16 positions. No other band's dual contributes.

Consider a nonzero dual tuple supported on low bands. If any band b=1,2,3 has a nonzero component, choose one such b. Otherwise choose b=0. On the chosen band use the positions j=64b+v with

    16≤j<256,   j mod 8 in {4,5},   j outside [80,88) and [216,224).

These give n≥14 positions for b≠0, and n=12 for b=0. Their target digits are precisely from the chosen h=0,1 offsets. The setup directions there can be freely prescribed while restoring every period-30 sum on [0,256) and V. In fact take auxiliary positions j satisfying the same endpoint and exclusion tests, with residue in {2,3,6,7} modulo eight. Use only bands 0 and b, or bands 0 and 1 if b=0. In each case the bipartite graph with 11 and 30 vertices and edges (j mod 11,j mod 30) is connected, as verified by the checker. The signed incidence matrix on a tree solves any divergence of total zero, over R by leaf elimination. Negating the second shore gives exactly the joint corrections of the two families of sums, whose desired totals agree. Take a fixed R-linear section. These changes preserve 0,…,59 and all interior T₁ products. The exterior opposite changes still apply.

The auxiliary positions do not use any chosen Y digits in the target rows, since (j+4) mod 8 is in {2,3,6,7} there. If b≠0 impose as further constraints that the five target products in band zero have zero increment, costing 640 scalar equations. Only the auxiliary positions see band zero, hence these coefficients use no chosen digits. This removes any need to count the other band's unknown dual. When b=0 every other component vanishes by the choice of b.

On **all** of these active and auxiliary directions, a B₁ multiplier from any slice starting at 0,27,55 or 82 uses big digit offset j mod 8, or is padded zero. Thus it uses no chosen digit. Moreover the only possible occurrences of 65 and 109 are in [80,88) and [216,224), which were excluded. The other B₁ entries here are determined by the fixed earlier readings, the zero E₀ rows and the held part of Y. The two reduced equations for products 65 and 109 have known multipliers from X₁, irrespective of their actual values. The D₁ and A₁ direction maps are known from X₁ and the masks. The twelve additional products have multipliers from the response and openings, fixed before the varying words. The first root compression uses W and t. Thus every constraint in this test of the actual affine projection has coefficients fixed in the pricing marginal. Auxiliary contributions to the selected target dual itself give only fixed offsets.

The remaining big equations number two. Charge scalar equations

    255 + 2047 + 5·511 + 12·128 + 640·1{b=1,2,3}
      = 6393 + 640·1{b=1,2,3}.

The first summand preserves the first root compression since only sixteen setup slots were frozen on the actual tree. At high bands the same pessimistic bound with n=16 suffices. The price (8/s)R_s minus 32(512+5·64s) is above 4000 bits in all cases. This pays for the conditional density and all duals of one band. Including up to ten bands, the grid density, the sign patterns and the original circulant exception gives the claimed result.

These comparisons concern only the stated fifty outputs. In particular the proof does not assume that the other retained products are free, that every X₂ product is independent or that this rank-one structure occurs for arbitrary inputs.

## If the additional unit test holds

On the A−B unit event at the end of repeated.md all eleven V values are jointly free given the pricing marginal with F rows 0 through 59 retained. Indeed the zero-sum changes above and the additional parity-weighted transfer in that proof work with +660 as the exterior shift. There is no q^512 price. In the complete-X₂ result one can then retain **all 150 outputs on rows 0 through 14**. Each rank test sees at most two bands, hence at most 30 such extra scalar-vector products, costing 30·128 instead of 12·128. The minimum margin is above 2000 bits, so the joint rank exception on this event is below 2⁻¹⁹⁹⁹. Charge the failure of the unit test separately as in repeated.md when its further hypotheses apply. There is no independence assumption on those 150 outputs.
