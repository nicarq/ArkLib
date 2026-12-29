# Triangular earlier ranks suffice for all T₃ readings

This is a direct pre-T₂ alternative to [fourcolo.md](fourcolo.md), applicable with arbitrary earlier T₁ dependencies. It does not require full T₂, a weak root lift, or any prescribed number of independent T₁ readings. With the stated tests the joint price below 2⁻¹⁵⁵ covers both B₂,D₂,V₂, all 96 T₃, both B₃,D₃ and V₃. This is a sufficient conditional implication. No probability for failing the directional tests is asserted. The intrinsic rank hypotheses, distinguished below, have separate unconditional prices on some input families. Run [triangular.py](triangular.py).

Use the actual earlier observations, X₂, the accepted L2 mask and point, **before** observing T₂. Use ordinary cells, including for setup indices, and [StockFold.lean](../StockFold.lean). The six response rows Z of X₃ and its opening part are already known. C₀,C₁,H₀,H₁ mean the two earlier full first formal compression maps at each early stage, as in [extension.md](extension.md).

## Which T₂ readings are needed

Test on the true incoming affine directions preserving all earlier readings. Compute the linear map of all 300 T₂ products. Require these projections, allowing a different test on each line.

1. Products 230,…,299 are jointly onto with every other T₂ fixed.
2. For each r=6,7,8,9 take a donor s and exterior band b from the table. Put i(r,j)=floor((512r+j−3312)/8). The indices occurring in that raw part form the interval I. At each test keep fixed all T₂ indices strictly before I. For the interior test require the five products 10s,…,10s+4 to be jointly onto. For the exterior test require product 10s+b to be onto while further holding all indices in I whose band is different from b. The band of index i is i modulo ten.

| r | I inclusive | s | b | exterior first offset | interior first offset |
|---|---|---|---|---|---|
| 6 | 0…33 | 1 | 0 | 320 | 320 |
| 7 | 34…97 | 8 | 5 | 408 | 368 |
| 8 | 98…161 | 15 | 0 | 416 | 416 |
| 9 | 162…225 | 20 | 5 | 344 | 304 |

The first line gives seventy full products. Each second-line comparison needs at most five, and need not retain future raw rows. One sufficient situation is when T₂ has its intrinsic image on these directions. In that case the first line follows if rows 23,…,29 of X₂ are independent modulo the first 23 on both small signs. The second line follows if on each sign X₂[1] is nonzero, X₂[8] escapes the span of 0,…,3, X₂[15] escapes 0,…,9 and X₂[20] escapes 0,…,16. Indeed the unrestricted band images form a product and those spans contain all row indices before the applicable I. [packetphase.md](packetphase.md) and [sixlate.md](sixlate.md) price all these **intrinsic** increments together below 2⁻¹⁵⁶ for every nonzero identical native packet repeated throughout, independently of the query. They do not give the affine image condition.

## Directional tests before T₂ values

* Let Γ preserve all earlier noncompression readings and all T₂, with [0,32) fixed. Require simultaneous surjectivity from Γ to [32,512), the 1572 exterior cells reserve in the checker, and the 42 Z products in the seven exterior bands. This test only involves known maps. No projection onto any part of a band beyond the eighth T₃ band is stipulated.
* For the second B₂ use test 4 of [few.md](few.md), namely at most 30000 lost scalar dimensions when varying [4240,4800) through the root noncompression readings with corrections restricted to setup indices ≥10240.
* On [272,512) require the joint image of C₀, the second D₂ and the six Z products of band zero to be the entire C₀ image times seven full outputs. On [168,256) require C₁ deficiency at most four from its 255-dimensional formal codomain and the first D₂ onto through it. [The four reductions](fourbinary.md) remove both the separate C₁ test on [64,256) and the H₀,H₁ test for V₃.

## Preliminary reductions

The section on Γ allows the prefix calculations of extension.md without needing any root correction assumption. The first D₂ can be supplied on [168,256) through C₁, correcting C₀ and the second D₂ on [272,512). The same projections through Z will still be available later. For the first B₂ use the six addresses J2 on Γ with [0,512) zero. Their digits are from the seventy readings and no correcting positions in the first B₂ map use these particular letters. Use four contractions and two final tests as in beyond.md. The second B₂ correction on [4240,4800) is exactly that of few.md. These preliminary estimates precede the later B₂ correction through T₃, so there is no reliance on a later projection to obtain its own comparison grid. For V₂ allow four scalar conditions on [32,64) from C₁, correcting on [168,256). Use the two-output projection of [fourbinary](fourbinary.md) on the resulting directions with both H maps.

Integrate V₂, then B₂,D₂ on their actual fibers when pricing the next rank failures. The binary suffix is thus fixed independently of the T₂ comparisons. Use a separate marginal for each of the required rank failures, dropping previous success indicators after their implications, as in beyond.md.

## Exterior raw products

Correct the exterior Z products by the prescribed projection leaving all reserve positions unchanged. Add the exterior products of rows r=6,…,11 successively. For r=6,…,9 use the eight consecutive offsets in the table. They use exactly one T₂ reading in band b. All earlier X₃ rows are fixed in its comparison. Within row r at every other offset whose index has band b the multiplier may change arbitrarily, even as a function of the chosen eight letters. Every one of these offsets in each exterior band is held fixed as a setup coordinate during the addition. Indeed all its copies are reserved and none is used as a pivot of a preceding row. This is why different residues modulo 80 are used for the four tests. Directions of earlier corrections can be chosen by fixed linear sections using only the earlier rows and known maps. The B₂ readings are not yet imposed in this rank proof.

Thus for a given r the test sees eight fresh packed cells, one per offset, with no other change in its multipliers on the allowed directions. Apply six contractions and two final tests for seven outputs as in fourcolo.md. For rows 10,11 use the other two offset lists of the checker on the seventy-product comparison. Every addition leaves J2, F2 and the paired B₃ addresses untouched. Now recover the first B₂ using J2. Its fresh letters occur in the exterior T₃ only on F2, which is held fixed. The second B₂ can be corrected last. These corrections leave all paired B₃ addresses available and permit the entire preceding prefix lift.

## Interior raw products and completion

Use the deterministic interior Z tests. Add rows 6,…,9 in order, using forty consecutive positions beginning at each listed interior offset. They are all in [272,512) and correspond to the five tested products. The earlier rows are fixed during the comparison. Changes of other T₂ entries in the current or later raw rows have no effect on this rank calculation. In fact one may test directly on prefix directions supported on the forty positions, preserving C₀, the second D₂ and earlier interior T₃ there. All exterior effects can be corrected afterwards without touching this prefix, regardless of the values used to construct the exterior correction. For one active small sign the surplus before constants is at least

    4(40·64−255−128−10·128)−2048 > 200.

The two-sign bound is larger. Use forty high positions of row 10 from the seventy fresh products in the same way. Row 11 vanishes here. The low interior proof on [64,77), both D₃ readings and the opening of row 10 are as in fourcolo.md. Use both B₃ readings on the six pairs starting at 560 and the joint [V₂,V₃ test](fourbinary.md) with at most four C₁ equations. The only new numerical costs are the already budgeted preliminary B₂ tests. The earlier deterministic projection assumptions replace the more expensive earlier estimates. The allowance of beyond.md therefore suffices.
