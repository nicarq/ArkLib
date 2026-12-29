# Retaining X₂ using only local tests on the fixed rows

Use the strong root tests, observations and seven groups in [retain.md](retain.md). Write F for the map to T₁[0:65], including every dependency and zero row. In each group keep the actual low products E on rows 12,13,16 through 22 belonging to this group. This variant asks **no test on E, the values of F, or the L1 point**.

For each low target (r,b) outside E use the sets W,C of [shape.py](shape.py), or any choices obeying the same checks fixed from F before observing the setup. Test on each degree-1024 CRT sign whether

    rank F(W∪C) − rank F(C) ≤ 1.

Here F(S) restricts its input columns to S. For rows 14 and 15 even a difference of three is allowed. No equality with the global image of F is required. These tests involve only fixed coefficient matrices of size at most 65 by 256. For example the entire test holds automatically at rank at most one on each sign. Another sufficient condition is that on each sign the row space of F has no two-dimensional subspace supported outside C for each relevant C. This follows if any set C of the stated sizes spans all but at most one dimension. The tests may instead be applied target by target, omitting unqualified low targets from the claim.

On reaching X₂, except for joint mass below 2⁻¹⁷¹, the **264 products outside E** project jointly in each group separately on the actual directions keeping X₂, its earlier observations and that group's E. This includes all high bands with the usual deterministic zeros of [grouped.md](grouped.md). With partial tests keep only the qualified low targets and all high targets. No assertion is made about retaining omitted targets or other groups' E, or the probability of passing the input tests.

## Corrections

In any call the attainable changes at W preserving F with corrections in C form a big-ring submodule. Its codimension on either sign is exactly the rank increment in the test, by mapping the W changes into the image quotient by F(C). Thus on W one can work subject to a single big-ring equation, or three for the two opening rows, by padding and combining the two CRT systems. A fixed linear section into C suffices. In particular the two-sign projection of [suffix.md](suffix.md) gives rank at least (|W|−1)h on W for a repeated one-slot map of scalar rank h, even if it is a small-ring map whose signs differ from the big signs.

Use [arbitrary.md](arbitrary.md) without its second test. Keep E as equations of total cost at most 8·128 per group, without assuming any rank. Its D₁ argument does not use the B set. For the opening calls take all 22 local positions 4 through 25 for W in the target band and forbid their copies in every band for C. Correct F through the section just described. The varied opening letters occur nowhere on C in D₁ or the opening targets. At most three big equations now replace the full freedom on 19 positions in arbitrary.md. In case of overlap with D₁ the mixed map of [opening.md](../rank/opening.md) has rank at least 8·52 per big slot. It is the same map in each position, so the two-sign bound gives at least 19·8·52 before the same scalar costs and dual count. Off the overlapping band use 19·1024 before charging D₁. This proves the same opening increments. The subsequent variable T₁, A₁ and late formal B₁ steps of arbitrary.md use no rank of F, hence are unchanged.

## Responses

Use fourteen complete triples for the target, with one low plane selected in each. The two bands carrying the same response row have all triple positions forbidden in C. The fourteen source columns and the opening pairs of seven interior donor rows are forbidden in both W and C. Select the donor rows outside every retained opening row 14 or 15 as in arbitrary.md. Thus no retained opening changes its multiplier in this variation. As in [retain.md](retain.md), all restricted T₁ multipliers used to choose a section on W,C are fixed when the selected donor letters vary.

On C alone first add the 43 interior T₁ products in order after F, leaving 65 and 109 aside. Every column in C lies in [4,254). Each interior addition uses raw T₀ letters supported within that row, with the preceding multipliers fixed in the count. There are at least 130 positions. At most 65+42 ring equations precede each test. As in suffix.md the one-sign surplus at two bits per pivot is at least 2(130−65−42)1024−32768 > 10000, and two signs only increase it. It follows that the projection to W is unchanged after adding the 43 interior products. Choose a fixed section using these restricted maps.

Charge both remaining T₁ readings directly as 4096 scalar equations in addition to the usual 5112 scalar constraints. This is legitimate since the two restricted multipliers stay fixed over the donor variations. Holding them also permits using just the upper part of the Z₁ product as usual. Let h be the number of other group products in the low bands through row 22, including E, at most fifteen. For s active small signs the array count of [together.md](together.md) and the entropy of [fullrank.md](../rank/fullrank.md) leave

    14·7200 − (8/s)(5112+4096+128h+1024s) − 2048s ≥ 700

bits. The term 1024s is the loss of one big equation on W. The other multipliers are fixed on the restricted directions exactly as in retain.md. The 7200-bit estimate applies separately to all fourteen triples with the same seven masks.

## Late rows

For rows 23 through 29 use nine whole raw positions W from T₁ indices 65 through 109, except that row 29 in band zero uses eight. Exclude copies in every other affected band and the corresponding B₁ addresses from C as in retain.md. At least 90 positions of C remain in each of [130,254) and [4,126). On the high set alone add 65 after F, then on the low set alone add 109 after F and 65. The smaller surplus is at least 2(90−66)1024−32768 > 15000. The interior additions work on the entire C as before. Thus the section preserving all T₁ leaves at most one big equation on W. With h other low group products, including E, the independent T₁ grid from [complete.md](complete.md) gives

    4((|W|−1)1024s − 5112 − 128h) − 2048s ≥ 500.

The eight-position case has h=11. The B₁ address exclusions ensure the varied raw letters do not change the restricted constraint maps. The high bands are handled with the entire low prefix fixed just as in retain.md. Excluding [4,256) changes entirely there preserves every E. All estimates use the same earlier comparisons and selection accounting as arbitrary.md. Its allowance of 2⁴⁰·2⁻²⁵⁶ more than covers the changed counts, so its joint price applies unchanged.
