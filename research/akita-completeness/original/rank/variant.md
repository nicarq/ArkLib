# A fixed family with all L1 point exceptions priced

The following small variant of the inputs in family.md gives its eleven-donor conclusion and the full 32-column group conclusions of windows.md, on the original honest law, at a **combined exceptional mass below 2^-148**. In particular the opening source rows 12–14 do not require omissions on the good event. The claim concerns the joint rank and donor comparisons used in earlier.md. It leaves the separate hypotheses and losses there unchanged. This is a family of particular inputs to Stock.native and a zero query. It does not establish the all-input quantifier of Stock.Challenge.

Run python3 -B variant.py after the preceding scripts. All previous point and mask laws are unchanged. The five changes below are made once to the native data before the random draws.

## The input

For c with 256t+c divisible by 6 write k(t,c)=(256t+c)/6. The original early column in row t was k(t,2t+24). Use family.md with these changes.

1. Move the early column for t=26 from k(26,76) to k(26,226).
2. Multiply the early column for t=21 by X^15.
3. Put an additional 8X^16 in block 0 of the formerly empty column k(20,10)=855.
4. Replace the unit of terminal column k(52,8)=2220 in its own block by 8X^16.
5. Replace the unit of terminal column k(54,0)=2304 in its own block by X^15.

The two scaled columns both have index zero modulo five, so their coefficients use the lowest native digit in Stock.decompose. The proposed signed sums still fit the centered field interval. Each terminal pivot is a unit in the large ring, and the only pivot required to be exactly one for the upper-product correction in root.md is the unchanged block-0 pivot. Every root proposal still passes Stock.admits, since expanded mask coefficients times the largest scale have magnitude at most 16. In the two scaled columns the only nonzero response plane is plane one, since its coefficients are 8 times integers of magnitude at most two. Thus their occupied S₁ columns are 11 and 9, respectively. In Stock.openingEarly these two cells contribute at h=0 and odd coefficient indices i=1,3,…,127. The unscaled columns in rows 20–30 and 52–54 contribute at even i, with h=0 except for the X^15 shifts, which use h=15. Neither shift wraps across the degree-2048 boundary.

The scaled cells are below column 32 and hence outside every variable setup interval for Z in family.md and geom.md. In those intervals all fixed rows still use only even slots. Every changed singleton or terminal projection used there is still a unit multiple of its original mask projection, with the same atom bound, or has moved to an unused singleton position in the same residue class in R. In particular 226 is never in W. When retaining common pivots in geom.md also retain 226 whenever present, at cost at most one more even position above 91. The checker verifies at least 36 removable even slots are still available. All independent-mask arguments on the other slots, including elimination of the fixed rows before counting ranks, apply as before. The remaining proofs involving variable rows need no changes.

## Fixed opening rows

For all points without Boolean reading coordinates the weight proof of opening.md still applies, including when fewer than three low coordinates generate. In row 12 the five columns there remain available. The weight at 66 now uses h=15, so given the four h axes its ratio is multiplied by a fixed nonzero field element. The four independent uniform ratios retain their law. The extra column at 11 cannot cancel the entry at 64 because it uses odd i. In row 13 the modified column at 8 in t=52 was outside the five tested indices. Row t=53 is unchanged. Thus the original prices for both tests can be used once for this whole event.

For exactly one Boolean reading coordinate, choose any surviving weight in each of the following lists, based only on which axis and which Boolean value occur. In row 12 use t=20,21,22,24,26,28 at their primary columns and additionally t=20 at 11. Every column bit takes both values in this list, and both h=0 and h=15 occur. In row 13 use t=52 at all columns congruent to 2 modulo 6 except 8, together with column 9, and t=54 at 0. Again every column bit takes both values and both h extremes occur. All these t are available simultaneously for the relevant bands, as checked in variant.py. For the band-3 determination in opening.md they are all beyond D₁.

Conditional just on this Boolean pattern, each chosen weight is a product of eleven independent uniform elements outside {0,1} in the degree-four field. By holding ten fixed, the probability of zero projection to components 2 and 3 is at most (q²−1)/(q⁴−2). With nonzero projection the chosen entry forces nonzero P in row 12 by the parity separation above. In row 13, conditioning on all masks except the chosen one, its contribution to P is injective, so the extra cost is at most 2^-128. This calculation is before any setup or selection conditioning. Any further restrictions on the point can be dropped for these bounds.

## Raw opening rows on the exceptional points

Apply opening.md unchanged on regular points. For the remaining points discard the following events, by their joint mass before any conditioning.

* Two or more Boolean coordinates, at cost at most 4 binom(12,2)/q^8.
* A Boolean coordinate and any other coordinate of degree below four, at cost at most 24·11/q^6.
* Fewer than three generators among the six axes formed by h and the two lowest bits of j, at cost at most binom(6,4)/q^8.

For all remaining irregular points we construct 128 disjoint pairs per i before erasure. If there are no Boolean axes, use groups of four consecutive j aligned at multiples of four in [4,252). At least sixteen such groups have all four raw planes below nine for the chosen i. In each group the 64 pairs (j,h) partition into eight cubes on three generating axes among the six. Each cube gives two projected independent weights as in opening.md. If the sole Boolean axis is in h, at least 202 eligible j each give one full cube on the three remaining h axes. If it is in j, at least 100 surviving eligible j each give two full cubes on three h axes. Keep just 128 pairs. The same bound of two selected digits per word for fixed i holds.

Use the erasure proof of opening.md with parameters 128 and 32 in place of 404 and 160. Loss of more than 96 pairs costs at most (43/32)^128 / 12^48 for fixed i and t. The total over all such choices is below 2^-104. The scalar Fourier atom at n=32 is below 2^-5. This gives rank-r atom 2^(-5r), and 32·128 still supplies the 512 digits used for the 2^-7 finite nonzero root bound. In the final joint D₁ and opening-product proof use five bits per rank throughout. The mixed row-14 displacement exponent remains at least 3504, and the combined cost of the common-root and relation tests is below 2^-120 for all 141 calls. The last P at t=90 costs at most 2^(-5·256).

These conditional raw-grid prices, including density factor two, are multiplied by at most 30/q^4, the mass outside regularity. The additional fixed-opening prices are multiplied by at most 24/q^4 for the single Boolean event. The discarded events are added directly. The total extra cost is below 2^-183. Together with the original estimates in opening.md and geom.md this yields the stated bound without any remaining point restriction.
