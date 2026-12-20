# Earlier rank one with two projected interiors

Use the assumptions of [minimum.md](minimum.md) with post ranks one and at least three distinct moving interiors in the union over the two signs. If either earlier interior rank equals one, the case $m=a$ is already excluded by that note and its successors. For $m\ge3$ use [lateone/smaller.md](../lateone/smaller.md) on the sign of earlier rank one. Its three-or-more count works unchanged. It only uses the opposite post rank for the paragraph on two projected interiors, and that paragraph does not apply here.

It remains to treat **$m=2>a=1$**. We use no equality of the image at z with an unrestricted image. Both signs have earlier interior rank one. Test each sign separately. Both counts must use the same block, band and larger T0 rank p. In the notation of [lateone/smaller.md](../lateone/smaller.md), take $v,c$ there. Use the sign of larger T0 rank p to measure T0 label ranks, and the sign being tested to supply the known spaces. Write D for the interiors active on this latter sign with active endpoints added for $v=0$. Every active interior remains active by the endpoint inclusion and survival of the one dimension. Thus $|D\cap I|\ge2$ for I the seven physical interior rows. At equality both endpoints move as well, so use the augmented set $D'$ of [lateone/smaller.md](../lateone/smaller.md) for the exterior pair bounds.

Use the same pair bounds, endpoint rank bound, all individual anchors and upper limit $p\le103$ as in [lateone/smaller.md](../lateone/smaller.md). The exterior allowance here is $q_*=p+1+v-16-4c$, which must be positive. Take a maximum projected pair T of interiors. It meets D since it spans on the chosen sign. Again start with the first anchor in $D\cap T$, bounding the greater T0 rank $r_T$ from the labels meeting T. For all labels avoiding T the simultaneous interior cap in that proof now uses $x=r_T+2$, by the same known-projection test from [projections/groups.md](../projections/groups.md). This is the only change in the local test. We still enlarge K just to the full band in the numerical slot allowances and retain the true projection throughout.

Run `bash ../lateone/check_higher.sh`. The lines after the three original tests in [the forward replay](../lateone/smaller.log) and [the control](../lateone/smaller_control.log) give the following counts. The second replay branches over the exact joint pair restrictions. The last column of each method counts possible maximum pairs T including the profile.

| v | c | Tried | Coarse | Anchors | Pairs | Exact anchors | Exact pairs |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 880,704 | 45,192 | 284 | 24 | 284 | 24 |
| 1 | 1 | 244,800 | 36,880 | 2,675 | 25 | 1,317 | 22 |
| 1 | 2 | 233,280 | 14,750 | 1,516 | 0 | 1,516 | 0 |

Even the longer forward lists suffice. In block 28 every surviving profile has exactly the two active interiors 4 and 7. This holds for either endpoint gain, so both signs have the same two interior movers. Use [the two-interior comparison](../interiors/two.md).

The remaining profiles all have block 27, $p=25$ or $26$. At $p=26$ the active interior set is $\{3,4,7\}$ and the only candidate T is $\{1,7\}$. Its projection onto row 1 is already full. Either 3 or 4 is free when 1 is held on this sign. The sibling argument therefore forces another projected pair containing 1, absent from the list.

At $p=25$ both endpoint gains vanish. Apply the count on both signs. The active interiors are $\{1,4,5\}$ on both. Neither $\{1,4\}$ nor $\{4,5\}$ appears among the possible T. A missing projection for either pair therefore forces the local whole-ring duplicate relation on both signs, as in [minimum.md](minimum.md). The three active rows have width cap 15. All remaining interiors have cap p. Read the interiors first, with endpoint cap $p+1$ afterwards. With the two outer losses this gives
$$
                    11p\le3\cdot15+4p+2(p+1)+17,
$$
impossible at $p=25$. Hence neither gain case remains.

Use the same family of one-sign prices as [lateone/smaller.md](../lateone/smaller.md). Its 128 choices of the interior set T already include pairs, and its 128 local support choices include all subsets used here. The projected-half, activation, local offset and pair comparisons retain their existing prices. All claims are for the original fixed honest proposal and shared setup.
