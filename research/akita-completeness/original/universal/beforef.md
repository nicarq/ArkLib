# The late projection criteria without seeing any T₁ values

**Later reduction.** [One early restriction](onewindow.md) needs just the final 33 direction tests below together with condition 1, including for the T₅ conclusion.

Use [beyond.md](beyond.md) with [pairedh.md](pairedh.md). This alternative replaces **both** its numbered early conditions. Its first test uses only the fixed input, ordinary query and returned root mask. The second uses X₁, L1 point and the selected L1 proposal, before any F or other T₁ value. In particular there is no assumption on an X₂ multiplier formed from T₁ values. The price for passing these tests and losing any of the corresponding implications is below 2⁻¹⁷⁴ in addition to the earlier theorem. There is no estimate for failing the tests.

## Conditions

1. Use the weak root lift. Among F[0:61] require that the following 19 products project freely while preserving the others and D₀ modulo its exterior image, on all big slots [0,640):

       4,12,19,20,27,28,31,35,36,39,43,44,46,47,49,51,52,58,59.

   Call this set J. At an externally correctable D₀ this is just a rank increment of 19 on each big sign. More generally it is a scalar increment of 19·2048. There is no requirement on F[61:65] and the remaining F rows may have dependencies. Any other predetermined subset J of indices 0,…,60 passing the geometry checks works too.
2. Use the maps A,P of [fourrank.md](fourrank.md). Obtain A* by deleting the two early formal B₁ products. Use P* for just the low products of X₂ rows 0 through 14. The direction map M=(A*,P*) is already known. On each of the 924 ordinary cell sets D of [beforef.py](beforef.py) require

       rank M(D) = rank A* on its full domain + rank P* on its full domain.

   These are repetitions of one test on different column restrictions, with the same right side. Equivalently test this equality once on Q of beyond.md. Compute a basis for the kernel of M on Q and test whether its restriction to each deleted set Q minus D has full row rank. Indeed that surjectivity is equivalent to the image of M being unchanged by deleting those positions. This uses one common matrix reduction with subsequent tests of projections. All D have at least 1851 cells and the right side is at most 1844 cells' worth of scalar dimensions. This size check alone does not imply rank.

## Comparison before the F values

On the actual leaf first keep the root readings including formal B₀, the actual root quotient, the full first 32 big setup slots and the proposal tables and points. On the good exterior lift of [response.md](response.md) the chosen F products are free at this time even with the remaining F[0:61] readings held. To see this take the desired change on the full domain from test 1 and restrict its A* component. It includes the actual induced changes on all T₁ coordinates, the higher F rows and the other maps. Test 2 allows the same A* change on D, below big slot 256 and avoiding the first 32. Cancel D₀ on the exterior, then lift through the other root readings. This does not require joint independence of F and the root compression when the prefix condition is dropped.

Thus for the next **rank failure** estimates one may use independent field products on J with all F[0:61] outside J retained. The conditional directions depend only on the earlier data. No later stopping or rank indicators are conditioned on. Extend the products to the independent radix-16 grid at density below two. The actual selected L1 mask is already determined on the root leaf, so these estimates require no prospective-proposal factor.

## Recovering all 28 tests

Use each set C of Hs in beyond.py. First add the early formal B₁ pair to M on C. The script chooses 80 degree-256 positions with both ordinary cells in C and both corresponding multiplier slices in J. On these positions test 2 gives a section through M with its corrections on the corresponding D. All chosen fresh letters are absent on the correction positions. The two slices start at products 0 and 27, and the range below ordinary address 3456 avoids the padded end of the shorter one. The Hankel count of [complete.md](complete.md) for maximum rank r costs at most 16q^(4r) against 4·80r bits. This proves both full formal increments.

Now add the low products of rows 15,22,16,17,…,21 in order, each in bands 0,1,2,3. After h additions use 21+2h whole ordinary cells of the target multiplier from raw products in J. In particular the mixed row 15 uses its raw part only. A selected local cell j of row r is the raw cell at p=1024r+j−15808. Its product is floor(p/128). If this product occurs in an early B₁ slice then its setup address there is p−128a, a=0 or 27. Freeze both halves of that degree-256 slot, and every previously added copy of this digit position in another band of the same row. The checker chooses the positions disjoint from all such freezes. Other raw rows have disjoint digit locations even when bordering a common field product.

Apply test 2 on the residual D. We have all chosen cells free through M with the required freezes, before charging 1022 early B₁ equations and h earlier products. Their restricted multipliers are fixed over the variation. For one active small sign use the paired-coordinate calculation of [fullrank.md](../rank/fullrank.md) before packing. An independent projected coordinate prescribes two short digits, at cost eight bits. For both signs use four bits per pivot. The saving for s active signs is at least

    (8/s)(64s(21+2h)−1022−128h) − 2048s ≥ 528.

Consequently all the additions are jointly free after M on C. Since the rank achieved is the sum of the two original unrestricted ranks and every new output dimension, the corresponding rank equality for (A,P) follows. In particular every one of rows 15 through 22 is independent modulo the earlier rows on each small sign.

Finally [outerbands.md](outerbands.md) already implies that rows 0 through 11 and 14 are independent modulo 12,13 on each small sign, outside its exception below 2⁻¹⁷⁵. A relation on one sign would persist in every high band, contradicting the simultaneous projection there. For this implication discard unrelated indicators before counting. This gives the small-sign condition of beyond.md even in the presence of arbitrary opening dependencies. The checker combines the 28 formal tests, 896 raw increments and earlier exceptions.
