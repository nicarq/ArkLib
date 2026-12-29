# Replaying three physical three-column examples

All three fixed inputs below can produce an X₃ with [TwoTail.third](../TwoTailLaw.lean) true and L3 admission above .95. At each witness the first-passing transition has zero excess above forty times the fresh passing measure. These are pointwise statements. The probability lower bound in [thirdfloor](../universal/thirdfloor.md) has a separate proof. The traces give no estimate of the unrestricted admission average or of the mass of any selected prefix.

## Inputs and proposals

The ordinary query is zero. In the [six-slot input](../universal/maskfloor.md), use block 1016 and slots 310,335,2352,2368,2480,2496. In the [twelve-slot input](../universal/thirdlayout.py), use block 1022 and slots 137,310,335,484,674,850,989,2352,2368,2480,2496,2559. For either block b, slot s denotes the packet of 2048 field coefficients starting at 2048·(512b+⌊s/5⌋). Put 4·128^(s mod 5)·v in the packet, where vᵢ is one if i mod 128 < 64 or i mod 4 = 0 and zero otherwise. All other coefficients vanish. The replay checks the five signed native digits of every active coefficient using the original representative rule. Every slot s has value 4v. There is no contribution at the zero query because every active packet has positive packet index.

Both witnesses use the same setup, endpoints and root mask. The shared setup uses the PCG64 state at seed 452. The two endpoints follow the tape in the same stream. The mask generator uses Python Random with seed 452. The active root row takes one 128-bit word. L1 uses one 129-bit word per active row in ascending order and L2 uses 30 more. Inactive rows can use arbitrary valid words. The code then imposes the support and sign event of thirdfloor on rows 55,58,109 with I={2,3,10}. It samples the shared support restriction and independent completions, repeats until the five parity labels agree, and draws signs until the signed sum at 16 is 2 modulo four. The row 109 support uses the 42 allowed positions. Every chosen support is encoded as an allowed colex word and decoded by the same routine as the ordinary words.

The twelve-slot trace keeps the original L2 tuple. For the six-slot trace we selected tuple 1490, counting from zero in a separate stream seeded at 452+4125, to illustrate a large middle energy. In the displayed witness this tuple is the first prospective L2 draw. The selection is a diagnostic choice. These reproducible seeds are a way to specify the field and mask words. Reachability requires only that the words are allowed.

## Checks on the fold

[physical.py](physical.py) builds [physical.cpp](physical.cpp) with the helper definitions and level parameters preceding the driver in [native/source.cpp](../native/source.cpp). The replay uses the shared setup at every stage and implements the decompositions, openings, upper products, signed response, compression and packing of [StockFold](../StockFold.lean). It omits all-zero native blocks and stores only active rows of X₁. It checks digests of these rows in increasing order, X₂ with zero padding, and the 755712 signed bytes of X₃ before padding. All 300 T₂ products are independently recomputed with the native dot routine. Their 38400 field words and all their packed cells are compared to the generated witness on each run.

The high L1 response columns tested for zero on I are 42,138 and 106,138 respectively. The two wanted X₂ cells at i and i+512 have absolute values eight in rows 6 and 1 respectively and zero elsewhere. Each low response plane in the table therefore contributes 14336 twice. In the twelve-slot case the replay also verifies the eight middle T₁ pivot slots against the root reads and the seven other rows. For all fifteen T₂ pivots, it checks the absence of earlier tape reads, a nonzero short cell, and zero multipliers in preceding rows in that band. The set of pivot addresses agrees with thirdlayout. The step from these checks to the distributional argument in thirdfloor requires its additional hypotheses and proof.

| Block | Root range | L1 range | L2 range | X₃ SHA-256 |
|---|---|---|---|---|
| 1016 | [−40,60] | [−62,62] | [−336,279] | `afa6f8991eaa28e0b5a0c21679dd1b7789d10e8070398e25211b7911038fd15c` |
| 1022 | [−40,60] | [−74,59] | [−339,299] | `262aab95802957b009539c1ec313a49b3ebe10763510a96d9de2f2b94fbfd3e7` |

## Physical prices

The response cells follow the [cyclic layout](../columns.md). In column 30 the low pair uses 10 and 522, the middle pair uses 351 and 863, and the high pair uses 180 and 692. The suffix contributes zero to all listed columns.

| Block | j | Low | Middle | High | Opening | Five image energies | V |
|---|---:|---:|---:|---:|---:|---|---:|
| 1016 | 6 | 28672 | 7270 | 3 | 0 | 5105,4926,5438,5167,4811 | 61392 |
| 1016 | 9 | 28672 | 6635 | 0 | 4811 | 4344,4568,4441,4758,5546 | 63775 |
| 1016 | 30 | 28672 | 8225 | 0 | 6083 | 4216,4349,4727,4741,3907 | 64920 |
| 1022 | 6 | 28672 | 7872 | 14 | 0 | 5000,5271,4809,4493,4552 | 60683 |
| 1022 | 9 | 28672 | 8212 | 12 | 3549 | 4407,4583,4338,3871,4708 | 62352 |
| 1022 | 30 | 28672 | 8309 | 4 | 4627 | 4486,4884,5263,5613,5049 | 66907 |

In both witnesses these are exactly the columns exceeding their cutoffs. All three use 59900. The first event is false, the third event is true and TwoTail.total equals 505310561407. Substituting this total divided by 512000000000 into the retry expression gives a number between 2⁻⁷⁸ and 2⁻⁷⁷.

Let p be actual L3 admission and q=1−p. The [unconditional direct rotation tables](../l3/rotation.md) bound q at these individual packed arrays. Sum direct12 in columns 0…79 and direct11 elsewhere, with energies rounded upwards to multiples of 50. Divide each reported numerator below by 512000000000. The second numerator replaces actual binary-cell energies by 224 as in TwoTail.column.

| Block | Physical numerator | With allowance | q⁴⁰⁹⁶ below | W below | Sample rejected / 8192 |
|---|---:|---:|---:|---:|---:|
| 1016 | 14902035742 | 14905793849 | 2⁻²⁰⁹⁰⁰ | 1.029979 | 95 |
| 1022 | 19870853024 | 19908969340 | 2⁻¹⁹¹⁹⁹ | 1.040378 | 144 |

For the first-passing rule W=∑ₖ₌₀⁴⁰⁹⁵ qᵏ ≤ 1/(1−q) multiplies the fresh passing indicator. The resulting total mass is 1−q⁴⁰⁹⁶. Both max(0,1−40p) and max(0,1−q⁴⁰⁹⁶−40p) are exactly zero by the physical upper bounds. The sampled counts in the last column are optional diagnostics using the same 8192 fresh L3 proposals for both witnesses. Admission estimates are .988403 and .982422 respectively. None of the pointwise bounds depends on these estimates.

## The twenty-one-slot product example

For [block 315](../universal/productfloor.md), remove slot 310 from the twelve-slot list and add 2347, 2358, 2475 and 2486 with the same 4v value. Use constant 32 in slots 145, 161, 641, 817, 993 and 2385, with the same power of 128 scaling each packet. These six slots have first digit zero and second digit −4 in X₁. T₀ starts at row 79 column 9.

Use the seed 452 streams with an ordinary L1 word for row 79 and the original L2 tuple. Row 109 only needs to avoid translating [0,256) into cells 2,3,10, leaving 72 taps below 126. The observed response ranges are [−96,480], [−87,104] and [−437,381].

For each i in {2,3,10}, inspect X₂ rows 0,3,9 at 341+i and rows 1,4,10 at 853+i. All eighteen absolute histograms contain 48 zeros, 32 fours and 48 eights. The replay checks all 38,400 T₂ words against the native dot routine, including their packed locations. The pivot lists change with the input.

| j | Low | Middle | High | Opening | Five image energies | V |
|---|---:|---:|---:|---:|---|---:|
| 6 | 28672 | 9480 | 9 | 5200 | 5186,4808,4898,5104,4033 | 67390 |
| 9 | 28672 | 7694 | 10 | 5145 | 4878,4807,5354,4300,4926 | 65786 |
| 30 | 28672 | 9185 | 0 | 3941 | 4313,4265,4720,5355,4646 | 65097 |

The X₃ digest is `d5d16d2be5d966f764d6378a9e0d4ce104887cdb6fca5be10af36077c4e6ded3`. Only these three columns exceed the cutoffs. The total charge is again 505310561407. The direct numerator is 25130889895, or 25181643896 with the allowance. At the physical witness q < .0491, q⁴⁰⁹⁶ < 2⁻¹⁷⁸¹¹ and W < 1.051618. Both shortfall and lost mass are zero. The optional sample rejects 192 of 8192 proposals.

## Replay

From the original directory use Python with assertions enabled and a C++17 compiler supporting the same 128-bit integers as native/source.cpp. The driver uses the standard library and a temporary build directory. Set CXX to choose the compiler. The second invocation adds the optional mask sampling.

    python3 -B diagnostics/physical.py
    python3 -B diagnostics/physical.py --samples 8192
