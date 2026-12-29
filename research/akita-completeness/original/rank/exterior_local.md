# Clearing band 1 of T₃ locally

Use the comparison, I,J,F and setup conventions of forward.md and fullrank.md. This improves the conditional reduction by removing band 1 from the exterior proof. Here are the earlier hypotheses.

* With the first 64 big slots fixed, preserve all earlier noncompression readings and T₂ bands 1–9, and allow arbitrary increments on J while holding F fixed. Only the part of F in bands 2–7 of T₃ matters here.
* Arbitrary changes to the odd big slots in [32,64) lift through these same readings. No preservation of J or F outside [0,64) is required in this second assertion.
* On odd slots of [32,64) other than 47 the 30 products of T₂ band zero are locally onto with the first 512 ordinary cells fixed.

Suppose in addition the 72 products of T₃ bands 2–7 are onto with [0,64) big slots and J,F fixed, on the incoming kernel including T₂. This last assertion is the outstanding nonlocal test. On its successful paths the exterior conclusion of forward.md follows, with additional charge below 2⁻¹⁹⁸⁰ besides earlier failure probabilities and the B₂ correction costs there. In particular no L or H projections are needed in T₃ band 1.

## Local proof

Write W for the ordinary offsets of band 1 whose local big slots are odd and different from 15. These are 240 positions avoiding F and I. On W alone test the 30 T₂ products and 12 new products of T₃. These maps are linear over the ordinary ring. On each degree-64 CRT field it suffices to establish full row rank. Add the six Z rows first.

On row b and each eligible triple j,j+1,j+2 in W with 3c=512b+j vary a single raw radix-16 packed input of S₂ donor 16 at c. Exclude any triple meeting the set of offsets c'−512 for **all** eligible c'. At least 52 triples remain by exterior_local.py. Restrict the tested equations to their union for this rank step. The T₂ products in band zero then see no varied inputs. Earlier Z rows see none either. On a passing proposal, the three packed planes determine the full response at c by unpacking and recombining with weights 1,16,256. This then determines the varied raw input, by invertibility of its mask and packing as in combine.md. The projection of any single plane onto either CRT field determines the 128 raw digits by the paired short-injectivity argument of fullrank.md.

If the new row is in the span of the preceding rows, the row on the specified positions lies in a known subspace of dimension at most 30+b over this CRT field. Choose that many or fewer coordinates distinguishing all points of the space. Each coordinate is an ordinary packed plane and has at most 2^512 possibilities. Thus at most 2^(512(30+b)) lists can work. The probability cost is bounded by multiplying this count by 2^(−512s) when s triples were used. This is an event bound on the full comparison grid, after union over prospective L2 tuples. No earlier successful rank is used as conditioning data.

Next add rows 6 through 10. All their entries on W∩[240,512) are fresh Y₂ digits in the independent comparison. For each row 128 cells are available against a preceding span of dimension at most 40. The same coordinate count applies with 512 bits per cell. Add row 11 last, on W∩[80,272). These 80 binary cells are independent of the previous multipliers after the binary comparison. Each gives 128 bits by the same short-injectivity argument with a binary input. The previous dimension is at most 41. Use the comparisons in reverse order when bounding these tests, dropping unrelated indicators, as in forward.md. The checker includes the factor two for density, two CRT signs and all prospective L2 tuples where needed.

## Assembly

The local proof gives arbitrary corrections on the first T₂ band and T₃ band 1, leaving I fixed. They lift through all preceding noncompression readings and T₂ bands 1–9 by the second hypothesis. Then the nonlocal test corrects T₃ bands 2–7, preserving the local values. To correct B₂ use J and the nonlocal test alone with [0,64) fixed. The dependence of this last test on the raw digits at J disappears when F is fixed. The preceding local tests need not be consulted in constructing this B₂ correction. The second B₂ output is handled beyond 4096 as before. Arbitrary changes on I lift by the same order using the free odd slot 47. For arbitrary prefix increments on [0,512), use the original earlier lift through T₂, then clear T₃ bands 1 through 7, B₂ and I by these operations. Thus the rest of forward.md applies unchanged.
