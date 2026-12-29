# All 126 high products without the far-tail lift

Assume the three conditions of [nofar](nofar.md) on the original setup, input, ordinary query and returned root proposal. Thus T=T₀ is onto using big slots [640,2560), T is independent of the joint reading (P₀,D) of the first 256 big slots and formal D₀, and test 2 of [nearjoint](nearjoint.md) holds on P₀. No rank condition is imposed on [1408,2560). Then [outerbands](outerbands.md) holds, including the simultaneous substitution of 126 products, retaining X₂, its L2 mask, response and opening and the other 174 products. The new joint exception remains below 2⁻¹⁷⁵. The seven separate residual comparisons follow from nofar by the same restriction argument as in outerbands. Run [exterior126.py](exterior126.py) together with the checks cited there and below.

The affine rank calculation fixes P₀,T,D, the root upper product A and eight formal B₀ products. The point and proposal tables are fixed too. This fixes X₁ and X₂, including both compression layers and all actual selections to that point. A linear change in big slots [256,640) is corrected for T by a fixed section through [640,2560). The pullbacks of D,A cost at most 2558 scalar constraints in total. Until the last two steps impose the pullback of B₀ as another 4088 constraints. These may depend on T. All other T₂ bands are unaffected when using just one band before correction. Use the projection order of outerbands, integrating on successful affine leaves, and price each failed rank test on a prior marginal.

## Late products

For rows 23,…,29 use the full suffix comparison of [near](near.md) exactly as in nofar. It preserves T and the other X₂ cells. Therefore the B₀ direction constraints are fixed when counting the grid digits of one multiplier. Even at row 29 there are 192 cells. The surplus after counting a nonzero band dual is at least

    4(192·64−2558−4088−29·128)−4096 = 3624 bits.

## Response products

Remove row 6 first, using local big positions U=[39,64) in the chosen band b=4,…,9. Then use U=[28,64) for the other eleven rows. In a target row r take every u in U with 3 dividing 64r+u. These are the low planes of C={(64r+u)/3}. Use also the next position u+1 for the middle plane whenever it is in U. Call all positions used J. No other remaining response row on J reads a column of C. No remaining response coefficient there uses columns [129,141), where the first quotient can enter. The checker verifies both facts including the last position of the band.

Choose a nonzero dual component on one small sign. Within the band restrict each setup increment on J to that sign. Other products in the band thus contribute only 64 scalar dual dimensions each. There are 22 other retained products during row 6 and at most 21 later. For a given nonzero scalar on that sign, the required short plane array lies after projection in a space of dimension at most

    d=2558+4088+64·22     or     d=2558+4088+64·21

respectively. By the one-sign count of [together](together.md), each projected letter has at most 16² possibilities and fixes both short digits. The array count is at most 2^(8d). Allow a further 2048 bits for the scalar. Use the same argument if both signs occurred in the original dual, since all the other increments have been suppressed.

To see that the space being counted can be kept fixed, use the P₀,T,D marginal with the independent B₀ substitution of near. On the raw grid choose X₁ rows t in [66,109) avoiding the openings at J in rows 14,15. The last of these two rows reads only fixed products on J. Require every underlying eleven-plane group meeting 256t+C to have all its B₀ positions below 640 and outside band b. Explicitly for every c in C and j=0,…,7 put g=floor((8(256t+c−16768)+j)/11). For all h=0,…,10 require

    p=floor((11g+h)/8) mod 1408,   p<640, floor(p/64)≠b.

This keeps both the direct B₀ constraints and their pullbacks through the T section fixed in the digit count. Unselected digits are fixed, including boundary tops with the charge of [twohole](twohole.md). No independence of A from T has been used. All remaining multipliers on J are independent of the selected letters at this counting step. Among eligible t take the first eight when possible, otherwise the first six. Row 6 has nine low positions and eight eligible rows suffice in every band. The other targets have twelve low positions and at least six rows. Use the even-power Fourier estimate of twohole, with modulus 256 where both planes are specified and 16 at an unpaired low plane. Each underlying group lacking a selected top costs 256/3 bits. The minimum surplus after the array and scalar counts is 5487 bits. Include all 4096 prospective L1 masks in the failure union.

## Separating two kinds of B₀ duals for the openings

Now remove row 14, then row 15. A failed rank test gives a nonzero dual on the target and arbitrary duals on the other retained high products plus a tuple of eight formal B₀ duals, with total pairing zero on the T-corrected directions preserving D,A. This follows from the annihilator of a kernel. The original B₀ value stays fixed in the multipliers of all the product maps. There are at most 66 retained high products including the target.

**Largest Hankel rank h≥2.** Take a B₀ slice i attaining h. Use the [nofar correction calculation](nofar.md#recovering-b₀-with-high-products-retained), now for all the retained products at once. Vary the T₀ digits of that slice in big positions 256,…,639. Their X₁ slots 16768+1408i+[256,640) meet two interior opening rows. In all six bands remove the positions of those two openings and of opening 109 in rows 14 and 15, allowing both entire rows in this count. At least 348 big positions remain. Vary only the digits feeding those positions. All other coefficients on the remaining directions are fixed as in nofar, including the B₀ terms pulled back from outside the first 640 slots.

As in nofar impose the 66 small products first before subtracting the 2558 equations. The two-rotation shortening bound in [row29](row29.md) gives rank at least

    8·348h − 2558 − (66h if h<64 else 66·128).

For each h use ≤(4q^(2h))⁸ tuples, including zeros in all but the chosen slice. Two bits per pivot leave at least 4716 bits, including h=2. This prices an event on the original P₀,T marginal. In particular the calculation uses no replacement conditional on passing a later test.

**Every Hankel rank at most one.** This includes the zero tuple. Fix the entire tuple at cost ≤8·66 bits. Choose a band with nonzero target dual. On each width-256 chunk the fixed dual pairing with a variable B₀ multiplier has image dimension at most one as a linear functional of setup increments, by the Hankel rank. Hence **one scalar direction constraint per chunk** suffices to kill that contribution simultaneously for every value of that multiplier. Pullback by the fixed T section cannot increase its dimension.

For row 14 take the positions [28,64) within the band, using X₁ opening rows 78,…,95. For row 15 take [0,26), using 96,…,108. Call this set of opening rows I. All other retained multipliers here are fixed by the input, points, proposals and P₀. For each of the 256|I| big slots with global address 256t+c in these rows, the local address of the corresponding B₀ multiplier is

    p=(256t+c−16768) mod 1408.

Only positions in band b or at p≥640 can act. Let n count slots that cannot act. We have n≥1920 and n≥1152 respectively, counting multiplicities. Thus kill the part of the B₀ dual depending on these X₁ rows by at most 8(256|I|−n) scalar constraints. The rest is a fixed translation after fixing the raw digits outside the selected X₁ rows. In particular we have not conditioned on the whole B₀ direction matrix.

Apply the interior half-column argument of [raw](../terminal/raw.md#independent-low-digits) on the original marginal of T₀ and P₀. Its varying words lie entirely inside the selected halves, so digits outside I may remain fixed through the comparison. Use this once per row on the union of all the tests just described. The point and the unchanged digits may occur in the fixed terms. Using [row15](row15.md), a target dual in the chosen band imposes at least

    32·64|I| − 2558 − 10·128 − 8(256|I|−n) = 8n−3838

conditions on the opening digits. The ten other products are killed on the directions with the fixed multipliers. Four bits per pivot, less 4096 bits for the chosen band dual and the 528 for the B₀ tuple, leave at least 16,888 bits. The two interior opening substitutions together cost at most 4·2⁻¹⁷⁸ including root grid density.

## Total

The B₀ substitution for the earlier marginals costs below 2⁻¹²⁹⁰. The full late-grid comparison costs below 2⁻¹⁸⁷. In addition to these and the two opening substitutions, use 2³⁵·2⁻³⁶²⁴ for all enumerated failures. This covers the 4096 choices when needed, at most 126 row and band choices, two signs, 256 ranks, eight choices of a maximal slice and densities below four, with slack for the different tests. The sum is below 2⁻¹⁷⁵. At every earlier test, failure has been priced without retaining success indicators of later tests. With the linear projections proved onto in the stated order, integrate them on the true affine leaves as in outerbands.
