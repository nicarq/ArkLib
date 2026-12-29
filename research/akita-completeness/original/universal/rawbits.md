# The two early B₁ products on arbitrary repeated blocks

Use the nonzero repeated native block of aperture2.md. In this note retain the actual X₂ inputs at a stated set of k apart from their five or six late donors. The conclusion is the same joint field-word comparison for those donors on that set, with the same density. Auxiliary setup observations made to prove the result are not granted as observations on the final comparison.

* For each aligned block of sixteen in [432,688), take the two positions with one fixed value of k mod 8 among 0,1,2,3. This covers all first negative bits of the early slices. Use the actual selected L1 data.
* For either of the blocks [352,368), [368,384) take all eight positions of one parity. This covers the entire two early B₁ upper outputs. Use one prospective L1 draw, dominating the earlier passing selection at its usual price when necessary.

These are separate marginals, not a joint comparison across choices. In addition to the aperture2.md price the total exceptional mass for these calls is <2⁻¹⁵⁷ including the root test. Checks are rawbits.py, rawupper.py and universal/aperture.py. One more application to later B₁ outputs appears in apertureB.md.

Write b=0 or 1 for the B₁ slice, I=[0,27) or [27,55), and s for the sum of the two big-sign ranks of the F rows in I on the unrestricted prefix [0,256). Thus these readings have scalar rank 1024s. Both their multipliers and s are fixed before setup once a returned root proposal is fixed. Call a native slot beyond position 1407 an exterior slot. Let h be the number of touched i<65 outside I, ignoring i in [33,60) if no exterior slot is active since then these F vanish.

## Direct comparison at low rank

Use this for the bits if s≤5, and the upper call if s≤11. On one parity we require n=128 field words per target. In the direction test of aperture2.md use only [224,256), correcting the eleven residue sums outside this prefix as before. These directions have the entire cyclic action for the targets, including the second half of 65. They do not affect setup coefficients of either early B₁ slice, since even the longer slice ends at 224. Preserve F[I] entirely and the h touched peer chunks. This fixes the actual B₁ output. The cost g in that note becomes

    1024s + 128h + 2048·1{no active exterior slot} + A.

For the bits A=2047. For an upper call A=256. Indeed at k=352,…,383 the only height of an X₂ response which can touch the varying A₀ digits is row 6, which uses column 135 of X₁. Row 109 there meets exactly the eight width-256 planes numbered 45,…,52 in A₀, after skipping the consistency term of eleven planes. All belong to group number four. The X₂ opening on row 15 sees X₁ row 107, not 109, and the raw images use indices 7,15,…,103. Thus no further A₀ digit is needed. Use the prospective L1 masks to avoid a passage restriction on the unrecorded quotient.

Use the plain affine count of aperture2.md with dual dimensions m+r−11 when positive, m=5 or 6. In the upper calls m=5 and only r=10,11 occur. At r=10 the missed mode is constant. The allowed packet subspace of dimension at most g+D contains the D-dimensional constant-mode kernel in its direction space whenever it is nonempty. At each of the D coefficient positions exactly one of the eleven balanced digits is the top letter of a radix-eight expansion, since the eleven plane numbers progress by eight modulo eleven. Their projection on the constant-mode kernel is onto. Choose them first in a determining set of coordinates. Each has only five values, saving (8/5)ᴰ in the count. The checked minimum exponents are 1538 bits for the bits and 2155 for the upper calls including the next case.

For the upper call of slice 1 with no active exterior slot, s≤12. At s=12 the only possible nonzero F rows of I are 27 through 32. The multiplier for B₁ therefore ends at big position 48. Use all [48,256) in place of [224,256). If F[27] is zero there the restriction loses at least one row on each sign. If it is nonperiodic modulo eleven there, its direction is outside the eleven-periodic subspace on both signs, by short injectivity. Thus the rank loss on the cyclic projection from imposing the six F rows is again at most ten signs. This uses the intersection dimension of their span with the period-eleven coordinate dual, before imposing the other observations. Use s=10 in g.

The remaining possibility, F[27] nonzero there and periodic, costs <2⁻¹⁵⁸ on the actual returned root. Apply the argument of universal/aperture.md on this interval instead of its interval in F[4]. There are at least 33 whole consecutive six-plane lists. Their native slots are fixed in advance. If all vanish, periodicity makes the interval zero. Otherwise the same fixed pair at distance two with nonzero difference Mᵢ−8Mᵢ₊₂ exists, since each alternating list has length at least 16 and each coefficient has magnitude at most 64. The modular consequence and prospective root sampler price are unchanged, including the 4096 calls. There is only one such test.

## A common method at higher rank

First expose t, the common native product, and the eleven sums W on [0,1408). The prefix is still free before imposing t, since W can be restored outside it. Thus F[I] is uniform on an affine image of dimension at least 1024(s−2), or 1024s with an active exterior slot. Its direction image is a big-ring submodule. These facts are used for the failure probability only.

On the actual setup expose all earlier root information determining X₁, but in place of the first 32 big slots record the formal first compression products and the upper words of the second compression products. This costs at most 510+126 scalar constraints in sequence. The first multipliers are fixed given t,W. The second multipliers use the two 128-word first reductions, known after the first observations. For the upper comparison we can also fix the first two big setup slots, making the second compression automatic. Then expose F[I] and the other touched raw readings. On this affine leaf the required B₁ reading has fixed multipliers. If onto, substitute its uniform value and discard the indicator, then forget all extra observations unused by the target test. The ordinary aperture2.md comparison is now legitimate, with the original ancillary marginal, since only X₁ and touched inputs are needed. In this order no B₁ uniformity conditional on the whole setup prefix is used.

For a rank test vary just the prefix positions used in this slice, with opposite corrections in [256,1408) to restore W. Preserve t and the full formal product with the root response. Preserve the compression data just specified, F[I], and the indicated touched readings. None of the touched rows uses T₁[109]. All coefficients of the test directions are fixed given t,W, except possibly the second compression multipliers. Count failures before conditioning on F[I] or any passage.

## Reduced product for binary cells, s≥6

Preserve only the 128-word chunks at the tested parity of each touched raw reading, at most fourteen. The restriction codimension is at most

    d=1024s+6143+636+14·128.

Allow all q²⁵⁶ possible first compression reductions when fixing the second multipliers. A dual on the reduced output has one or two active degree-128 signs, say a. Its pullback to unconstrained setup positions, on each 256-word slot, is an injective linear function of the corresponding digit multiplier projected on those signs. A failure places this list of projections in a scalar subspace of dimension ≤d. For a=2 choose at most d scalar coordinates determining the full list, with ≤16ᵈ choices. For a=1 the projected scalar is a short pair x±ιy, hence determines both digits and has ≤16² choices. In either case there are ≤16^(2d/a) lists and a list determines all F[I] by recombination. This applies equally to dependent F rows and identically zero rows.

At the t,W exposure every possible F[I] has probability at most q^(−1024(s−2)). There are at most q^(128a) dual choices per sign pattern. The surplus in rawbits.py including the two first-reduction candidates is at least 1060 bits per pattern, before summing over calls.

## Upper product, all other cases

Here s≥12 and in the absence of an exterior slot this branch concerns only slice 0. The aggregate root mask m has integer coefficients of magnitude at most 2048. If zero all F[I] vanish, so it is a unit on both signs by the native short-pair argument. Since the reduced formal product with the root response equals m times the native reading, preserving the formal product already preserves t. Hold the h peer F rows and all five touched Y products in full. Together with F[I] and the formal root product these are polynomial product readings with rank at most

    d=1024s+(h+5+2)D.

Hold the first two big setup positions fixed, and preserve both first compression formal products of total rank at most 510. As in apertureB.md take an upper dual of rank r, normalized at its first nonzero entry, so there are at most q^(r−1) choices. Its vanishing through the constraints limits the last r digits of each 256-word multiplier slot to a subspace of dimension at most

    16r + min( floor(dr/256)+510, floor((d+510)r/128) ),

where use the second term only when r≤128. The first 16r is for the frozen first two big setup positions. Apply the nonincreasing shift-increment proof of apertureB.md first on width 256, charging the compression constraints in full. Alternatively apply it on width 128 including the first compressions, since every reading is a polynomial sum respecting simultaneous shifts within those chunks. The last r of each 256-chunk are then a subset of the tested endpoints, so their projection defect is no larger. This proves the claimed bound without any assertion about alignment of the other ring equations.

The digits so restricted include all eight planes of the last r field words in every 256-word chunk of F[I]. The scalar rank of these field words at t,W is at least 4r(s−2+2·1{active exterior slot}). Indeed take a determining set of scalar coordinates of the big-ring image. Each coordinate appears r times among the 256 cyclic translates of the endpoint pattern. Some translate contains at least r/256 times the full scalar rank in determining coordinates. All translates have the same rank by invariance under negacyclic multiplication by X. Thus each possible list of these words has probability at most q to the negative of that rank. Count sixteen possibilities for every determining digit of the constrained subspace. After the normalized dual count the surplus checked in rawupper.py is at least 205r bits. Summing all ranks, the four parity calls and the earlier exclusions gives the announced price.
