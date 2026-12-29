# High donors even when T₀ reveals the first 256 setup positions

Use the original process of StockSource.lean, StockFold.lean and Challenge.lean. Fix the request, ordinary point and returned root proposal. Use T=T₀, D formal D₀, A the root upper product with Z₀, P the first 256 big positions, L the positions [1408,2560). The following hypotheses give simultaneous conditional uniformity of these **114** products of X₂ in T₂ through **every other product**, all X₂, L2 selection, response, opening and P. The joint discarded mass is below **2⁻¹⁷⁶**.

    b=4,…,9,   r=0,…,11 or 14,15 or 24,…,28.

Any subset of these rows can instead be used, dropping its unused source conditions below. Each row increments through every other row. This proof uses neither a change of P nor a 45-product comparison, and requires no independence of T from P. There is no claim concerning the binary suffix of X₃ or the remaining M columns here.

[localouter.py](localouter.py) gives 62 supplied products covering all columns except M=[208,224), keeping the four disjoint faces of [bridge.md](bridge.md). Change its four-row design at the sixteen-column starts 64,80,96 to X₃ rows 8,7,7. All other choices off M are unchanged. For this list only rows 0 through 11 as needed, 14,15,24,25,27,28 need testing. For column coverage alone without requiring the four faces, the responses and just row 25 suffice.

## Input tests

Use big offsets W₀=[0,4) and W₁=[53,64) within a band. All hypotheses below concern linear maps or positions before observing setup.

1. For each required high band, changes on its used offsets preserving D there admit corrections beyond 639 keeping T,A,D fixed. Only changes on the specific windows of each test below are needed. One may check separately on pure small signs. In particular no lift of any interval of P is required.
2. Require exterior B₀ correction and substitution as in [damaged.md](damaged.md). A sufficient fixed test follows below. In particular this permits arbitrary interaction of T with P.
3. For each call below require only the indicated native blocks isolated, meaning that their T values project jointly onto at fixed P,D and all remaining T values. This is a rank increment of 2048 scalar equations per native block. It may be tested separately for each call. For the late products an alternative suffices as specified below. The isolation test can use all other T values even when redundant. One need not hold A for these tests.

Here is one sufficient input criterion for test 2. Choose n big slots in [640,1408) such that the native blocks whose digits occur on these slots across the eight B₀ slices are jointly onto in T. Only the marginal on those blocks is needed. If e is the larger sign rank loss of T on L relative to the full tape, require n−e≥384. Use exactly the exterior proof of damaged.md. First correct T modulo its far image then lift in L. Impose D,A for at most 2558 scalar equations. At concatenated Hankel rank r for the eight formal duals one has at least 8(n−e)r−2558 scalar pivots on the selected T digits. The two-bit count with at most 2q^(9r) choices and the grid density gives exceptional mass below 2⁻⁷³⁷. Thus on passing leaves the entire formal B₀ can be corrected exteriorly through P, all six high bands, T,A,D. One may use its independent replacement in failure prices and drop this good indicator. For actual high-band changes first use test 1, then correct B₀. The first root compression and its successor are preserved by these readings and P. Thus X₁, all X₂, and the specified L2 data are fixed. No low T₂ product is disturbed.

For example, let the first 256 native rows be the unit readings at positions 0 through 255, and the next 768 the unit readings at positions 1408 through 2175. These are legal native rows from single coefficients 128^j in the appropriate five-column groups, as in damaged.md. T determines the entire P. On the six high bands the native multipliers and Z₀ all vanish, so test 1 holds. Test 2 uses n=768,e=256. D sees none of L. Every subset of native rows at or above 256 is isolated even for arbitrary ordinary queries. All the following numerical choices use only such rows. This example only illustrates the scope of the tests and is not part of the proof.

## A common price for a short window

For a chosen target and high band use setup increments on the given window, on one pure ordinary sign K at a time. Hold at most 28 other nonzero products there. This suffices on W₁ because row 29 vanishes after ordinary position 30535, and on W₀ in the opening test by the removal order below. A failure to vary that sign of the target through the others gives a nonzero scalar functional λ on K. In the projected multiplier array, it forces membership in the K-span of the fixed other arrays plus a scalar space of dimension at most 447 after dividing by λ in the trace pairing. The latter is the D pullback on these directions. Each width-256 setup polynomial is divisible by the opposite degree-64 factor, so the formal output has at most 511−64 coordinates of freedom. These are tests before applying the exterior corrections.

As in [tenhigh.md](tenhigh.md), choose at most 28 determining ordinary cells of the K-span. Each packed target cell has at most 2⁵¹² choices. After fixing these, the remaining affine dimension is at most 447 by injectivity of projection on that span. Each determining scalar coefficient has fewer than 2¹⁰ choices because the sum and difference of balanced digits have at most 31 values each. The sign projection determines the entire short cell by 2·32²<q. Thus including λ there are at most

    2^B arrays,   B=28·512+447·10+2048=20854.

One may increase the allowed peer count to 29 when needed by adding 512 bits. All failure prices below apply on earlier marginals, before actual observations, not conditionally upon their success.

## Response rows through all other rows

For a row r=0,…,11 use

    W={j in W₁ : 64r+j divisible by 3},   C={(64r+j)/3 : j in W}.

There are at least three whole low planes at these offsets. Vary the columns C of seven X₁ source rows t among 66,…,108. The following exclusions suffice.

* Exclude t=64+floor(j/2) for j in W, so opening 14 is fixed. Opening 15 uses fixed-input products at W.
* Exclude t=floor((64v+j−988)/8) for v=23,…,28 and j in W, so all late raw products seen there are fixed.
* Require isolation of the native blocks containing the slots 256t+c−16768 of the raw T digit stream for the chosen t and c in C. A block has eleven consecutive big slots. One fixed set of seven rows satisfying the positional tests for all r is 77,78,79,80,81,82,85.

After B₀ substitution freeze P,D, all other T, and on the centered grid all nonvaried raw letters in these blocks. Thus root compressions are fixed. The root quotient can depend on these changes but only touches X₁ row 109 at columns 129 through 140. No response at W reads these columns, no opening at W sees row 109, and no T₁ reading at W uses row 109. No other response there uses a column in C. The true upper quotients and compression bits of X₂ occur only outside W. Thus all peer arrays used in the price are fixed. This also works when a selected digit group crosses a row boundary. Its other letters enter the nonvaried data.

The seven-row [response entropy estimate](../rank/fullrank.md#entropy-for-the-low-response-planes) gives at least 7200 bits per column. Its proof only uses the independent eleven-digit grids of the underlying words, conditioning by the stated top-digit list bound, and the odd mask weight per row. In particular at columns 253 through 255 a group crossing into the following X₁ row is still in an isolated native block, and its exterior letters are fixed in that count. No top digit is treated as conditionally fresh given the other letters. At each prospective mask the surplus is at least 3·7200−B=746 bits. Include all 4096 masks in the union. This gives each response product through the full complement.

## Late raw rows by hashing one native block

For r=24,…,28 use W=[60,64). The target consists of the first half of T₁[t] at t=8r−116, all eight digit planes. Choose one full native block whose eleven digit slots are internal to X₁ row t and avoid the columns

    {floor((64v+j)/3) : v=0,…,11, j in W}.

The respective native blocks 256,431,617,803,993 qualify. Require its isolation. More generally it is enough that the block be uniform and independent of P,D and those other T readings entering the calculation on W. This includes the unvaried parts of row t, all peer multipliers, and any inputs to their computation besides B₀. It does not include A.

After the same B₀ substitution, the other terms in T₁[t] are fixed at fixed earlier data and setup key P. All response columns used on W avoid this block. The openings on W use only rows 94 and 95 or fixed-input raw readings. Other late raw terms on W use other rows. The actual A quotient is again irrelevant, and row 29 is padding. Hence every peer coefficient on W is determined without this block.

To price the target one may replace the first half of this T₁ reading by 1024 uniform field words at error at most q⁻⁵¹²/2. Indeed for each P hash the q²⁰⁴⁸ possible native outputs by their eleven digit slots times the corresponding eleven P slots, summing in the big ring and taking its first half. For any two distinct outputs a difference slot is a unit since it has nonzero short coefficients. Thus over the marginal uniform P the collision probability is q⁻¹⁰²⁴. The expected sum of squares of deviations from uniform on the half is at most q⁻²⁰⁴⁸ by expanding collisions. Cauchy gives the stated variation bound. At each P its conditional error is unchanged by adding the other terms of the reading. By isolation the conditional input is uniform regardless of the unvaried data. Consequently the same error holds after averaging those data at fixed P even if they reveal P. There is no claim of key uniformity after fixing the unvaried data.

The 64 ordinary cells determine all 1024 words. Their price is at most 2^B q⁻¹⁰²⁴ after this substitution. This increment uses no L2 masks or selections. The comparison is used just for a failure estimate. No independence among the five hashed readings is asserted.

## Opening rows

Test row 15 on W₀ and row 14 on [58,64). Require isolation of all native blocks meeting X₁ rows 96,97 and 93,…,95 respectively. Use the independent interior-opening comparison in [terminal/raw.md](../terminal/raw.md) on these five rows. Only its internal T source argument is needed, with no quotient substitution or boundary cases. The openings may use the same point. One call suffices by isolating the union, or two calls with separate prices. At each call the independent full native grids allow exactly the two halves, split axes and internal unused positions of that proof, with later restrictions dropped. Its price per call is below 2⁻¹⁷⁸.

For these two increments first drop the already projected response products from the list to be held. Their directions are available through every opening product, so the increments combine by linear correction. Keep the other opening and all raw products. On W₀ row 15 uses exactly X₁ openings 96,97, whereas row 14 uses rows 64,65. Row 29 here uses raw T₁[108] and no quotient. No raw row seen at W₀ uses 96 or 97. On [58,64) row 14 uses exactly openings 93,94,95, while row 15 uses fixed raw readings. The raw peers there see neither these three rows nor row 109. In each case, the source variations of the opening comparison are internal to the specified X₁ rows. Hold the other letters in any overlapping native blocks as in that proof. Therefore the retained peer arrays are fixed by the data retained in the price. Each selected opening array determines at least 1024 field words, so even with the density allowances the previous array price suffices.

If only a subset of response rows is to be projected, still test all the response rows needed to drop them from the opening proof. Alternatively for these two calls alone one may retain all response arrays by invoking the interior-opening comparison with exactly the columns read there removed from the donors, provided that comparison's split-half counts hold. The unconditional numerical layout here uses the first method with all twelve response rows.

## Costs and limits

Take the root price 2⁻⁷³⁷, two opening prices 2⁻¹⁷⁸, and at most 2³⁰ copies of 2⁻⁷⁴⁶ to cover the remaining calls, signs, masks, auxiliary variation and grid densities. This costs less than 2⁻¹⁷⁶. The opening tests do not depend on L1 masks once response products are dropped. Use the same affine history through X₂ for all tests and union the failures on the actual law. This gives the conditional high products before either B₂ measurement. The rank tests do not price their own input hypotheses. In particular this argument permits T determining P but would not justify high-band changes if T itself determines those high slots.
