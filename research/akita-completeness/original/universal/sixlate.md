# Seven late intrinsic increments for a repeated native block

Assume a nonzero native block is repeated identically at all 1024 indices. The ordinary query is arbitrary. Use the fixed projection below. It is automatic when all 512 packets in the repeated block are identical. On reaching X₂, outside joint mass below **2⁻⁶⁷⁹**, the seven X₂ rows 23 through 29 are independent modulo the first 23 on both small signs. This is an intrinsic assertion about the actual X₂ row matrix, before imposing any earlier readings on T₂ directions. It does not require the 43 interior T₁ products to be jointly free. Such a joint projection is impossible here.

## A fixed comparison space

Take Vⱼ=Σ U_c over c<256 with c≡j mod 11, as in [phase10.md](phase10.md). On setup increments over the big ring impose

1. zero first 32 big slots,
2. zero sums by residue modulo 11 over [0,1408),
3. zero T₀, and zero Σ_c z[c,k] δU_c for each k=0,…,2047, where z[c,k] is coefficient k of the actual root response slot c,
4. zero F[0:61], the fixed first 61 T₁ products.

Require the projection to V to have dimension at least six over each degree-1024 sign. This test needs only the repeated input, ordinary query and returned root proposal. With arbitrary repetitions the two full formal-map multipliers B₀,D₀ each repeat every eleven big slots because each native block gives the same reading and opening, with the same eleven-plane expansion. Thus the second constraint preserves those maps. The third preserves even the full formal response product, by collecting powers of its individual coefficients, so the actual root quotient is unchanged. The first constraint preserves compression calculations once the earlier measurements are held. Consequently the indicated directions preserve the actual X₁ and all root data. In particular one could use any other fixed big-ring submodule with these preservation properties and the same V rank.

For identical packets take the elementary changes at big position j and opposite at j+275 for 32≤j<256. They satisfy the first three conditions by the periods five and eleven, as in [packetphase.md](packetphase.md). Among these changes combine j and j+30 oppositely whenever 32≤j<226. This preserves F[0:60] because the response stream of X₁ has period thirty. The resulting V projections are the differences of residue coordinates separated by 30 modulo eleven. They span the entire ten-dimensional space of sum zero. Imposing the last F[60] equation leaves dimension at least nine per sign.

## Two actual rank prices

On X₂ row 23 use only columns [704,832), consisting entirely of product T₁[66]. All entries on these columns in rows 0 through 22 are fixed by X₁, the L1 mask and point, and F[0:61]. For rows 24 through 29 use columns [0,64). Their sources are the used halves of

    T₁[68], T₁[76], T₁[84], T₁[92], T₁[100], T₁[108].

All six are entirely interior. At these columns all rows 0 through 23 are fixed by the same data. These assertions follow from [Stock.foldParts](../StockFold.lean) using the offset 15808. Neither comparison uses the value of T₁[65] or T₁[109].

Write d for the eleven big digit slots of the common uniform T₀ product. The six rows on V are consecutive shifts of d by step 8·256 generating the eleven-cycle. Over a splitting field choose six eigenvectors independent on the projected V directions. Such a choice exists since the eleven eigenvectors span the coordinate dual and its restriction has dimension at least six. Set the first row formally to their sum. The six shifts give an invertible Vandermonde minor after a choice of six setup directions. A nonzero minor of degree six therefore exists over the sign field. The single row at 66 needs only a degree-one test. The actual d grid price from [coloop.md](coloop.md), summing both signs and both tests, is at most

    14·(5·8⁹/q)^256 < 2⁻⁶⁸⁰.

On every good native fiber the two sets of products are thus separately uniform even at fixed root readings and F[0:61]. No mutual independence of the two sets is used. The L1 mask and point may be retained since proposal selection depends only on already fixed data. Price the preceding bad event on the original uniform native product without conditioning on the root readings.

On the good fibers use the independent radix-16 grid for each set at density below two. On a small sign any rank-d subspace of the restricted rows contains at most 2^(512d) possible packed digit arrays, by choosing d determining cells and using short injectivity. Apply this to the first 23 rows at the first test, and at the second to the first 24 rows plus each preceding new row in sequence. Each candidate is compared against at least 64 independently packed cells. Thus the remaining failure mass over both signs and all seven tests is at most 28·2^(−512(64−29)). The two separate intrinsic increments imply the joint one by transitivity. Run [sixlate.py](sixlate.py).
