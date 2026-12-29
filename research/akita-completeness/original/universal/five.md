# Five joint projections outside [208,240)

Use the same law and retained data as [joints.md](joints.md). The five sets are now

    [0,88)    [88,168)    [168,208) ∪ [240,280)    [280,384)    [384,512).

At each eight-column tile take the donor from [five.py](five.py). The first three entries of each witness are its start j and Y(r,b). Use both late rows of [rankloss.md](rankloss.md) in the last set where indicated in the checker. Under the following tests each set admits independent simultaneous replacement through every other X₃ cell of the same set, with summed variation below 2⁻¹⁹⁵ including passage back to the original retained marginal. The actual D₂ can be kept in the second and third sets where needed. The results are separate across sets. Together with [fourM.md](fourM.md) this gives six separate groups covering all sixty-four products. The comparison on [208,240) also uses its own tests and variation price.

## Partial setup keys

Use the same tests as joints.md with the refinements here. The last two entries of a witness encode L and F as bit sets. The first packet test is unchanged. For each c∈L let s=64b+3c−64r, the big slot of its first digit plane. Select some of the eight successive 256-word chunks of s, using all the setup entries on these chunks as key. In the second rank test require this key through **all other slots and chunks of the ten bands** and the same input observations on L and F as in highkey.md. This is tested before observing the other native data. The checker uses precisely the chunks g for which the eleven native planes, at columns

    (16768+11s+floor(i/8)) mod 256,      11g ≤ i < 11g+11,

miss L and F. These are the correct addresses for the unit layout and give the required rank increment there. More generally a selection satisfying the tests suffices. The two larger digit planes, remaining first-plane chunks and the peers' setup positions all lie in the complement of the key.

Modify the variable v used in the collision argument. It is now the **unpacked low digits on just the chosen chunks** of the response in L. Their joint law need not be uniform. Their computation uses the full response offsets on L and the anchor packet. In particular the event that two copies agree in v is independent of the chosen key on averaging, including the conditional pair after leakage. The low-digit convention in joints.md is common to all comparisons.

At fixed c let p be the number of chosen scalar places. For any desired v these impose p equations modulo 16 with prescribed translation on the raw anchor letters of that column. The expanded mask is invertible over the ring modulo 2 by its odd weight. Hence any p rows of its multiplication matrix have p pivot columns with odd determinant. They stay invertible modulo 16. After fixing the other letters these p are prescribed, since raw letters lie in a range of width below 16. This remains valid for prediction from e and the initial exterior, because the offset is known there. In bounding the joint collision with H by averaging P one first tests agreement of the projected **difference** modulo 16, independent of the offsets. Agreement in H for a given dual then also requires the r' pivots per column in F as before. The pivot solve in L uses no F letters. The H-dual restriction on F is unchanged since the key P of H is the entire original prefix and the part of the difference in L is already determined. Thus the proof via prediction for a fixed second copy still applies even though v need not determine all of L.

Use a price k of three bits per selected scalar position, minus 256 per L column with a top plane and 86 per L column unconditionally. Indeed if there is no top in that column all pivots are in the same degree-256 group and the loss from an unprescribed top is at most 256 log₂(5/4)<86. With a top, for the first group in the column charge either one bit for a top pivot or log₂(5/4) for a nonpivot top for each word, so ≤256 bits. Any second group loses at most the other 86 bits. This upper charge also permits pivots in touching F columns, which still receive their own earlier prices. The relative squared collision calculation for v and H therefore uses the same bound 4·2^−k q⁻⁴⁰⁹⁵.

After all labels, different v values give a nonzero short packed difference in a complete key cell. Contributions from the other cells can now vary with the copies, including all other digit planes. The strengthened second test includes the setup there. Their translated differences are jointly independent of the key after averaging, exactly as required for a collision of probability q⁻¹²⁸. No assertion about pairs with equal v is necessary beyond the diagonal upper bound.

## Order of removal

Remove donors in the order of the witnesses. For a witness retain only those peers on the same row still needed, dropping every earlier independently replaced product. The corresponding leakage l of joints.md and the price above satisfy k−l−4096≥1200. In its clipping argument replace 500 by 240 and 1000 by 480. The discard is at most 5·2⁻²⁴⁰ and the relative squared deviation at most 2⁻⁷²⁰, giving variation below 2⁻²³⁵ per step.

Every step is proved on the **original prospective marginal** with the previously removed donors deleted. At the level of the common observable these are tensor-product replacements. Thus the next estimate can simply be multiplied by the independent preceding fields, a contraction in variation. The last step for rows 27 and 28 uses their own full-response marginal restricted to that same surviving observable. Its hypotheses hold on the unit layout as checked in rankloss.py. Adding all steps gives the announced variation bound. The order is important since the checker charges only the remaining peers at each step.
