# Adding both fixed opening rows to the pre-T₀ tests

Apply [cut21.md](cut21.md) with the following changes. Write O for all eight products from opening sources 12,13 in bands 0 through 3. Their multipliers use only fixed X₁ rows and the L1 point. Denote the first two bands by Oₗ and the other two by Oₕ. Allow every intrinsic rank, including zero. Require the following fixed scalar image tests at the returned root mask, ordinary point and L1 point, before T₀. Use geometry(D) of [open12.py](open12.py).

* The full image of L is attained on B.
* The image of (L,Oₕ) on EH equals the product of the two full images. Oₗ on EL has its full image.
* The image of (L,O) off the 40 complete positions in C equals the product of the two full images.

The conclusion of cut21.md now includes the entire intrinsic image of O independently of A*, at the same price below **2⁻¹⁷⁴**. The remaining P* products are the 12 response sources and source 14. No estimate on these tests or on those remaining products is included.

## Keeping the opening rows through small remainders

Extend the first range of r through 210. EH consists of cells in the high region outside all positions of B, EL of cells in the low region. Both use only within-slot cells 2 through 13. At r≤210 choose a projection Π of rank 61r modulo G vanishing on B, EH and EL. Here is the construction.

Take the factors at zero and infinity of multiplicities a and b. At least 61 copies of each of the first a and last b coefficient positions occur outside the positions of B. None touches the two extra sets. These coordinate readings are components of the projection modulo G. For the remaining finite part of degree r−a−b with nonzero constant, use 61 big positions outside all three supports having two consecutive available ordinary cells within indices 2 through 13. These 256 consecutive coordinates can realize arbitrary remainders there because X acts invertibly, while changing neither endpoint. Thus Π consists of 61 copies of each endpoint scalar coordinate and the 61 finite-part readings. The checker verifies all availability claims on the 924 cuts.

On B directions through L, correct Oₕ by a fixed section in EH preserving L. The corrected directions also preserve Oₗ and Π. In testing D₁, vary just the independent opening digits on B, using the same interior opening comparison as in cut21.md. The EH corrections involve none of these digits, so the shortened equation rank is unchanged. Therefore D₁ is free through L and O on high directions with Π fixed. On these high directions all of (L,Oₕ,D₁) can now be corrected at fixed Π. Together with EL this corrects (L,O,D₁) through Π on C.

In adding 65 on high pay another 512 scalar equations for Oₕ. For 109 impose Oₗ at cost 512 on the low directions before correcting through high. For every interior step charge all 1024 equations of O in addition to the two boundary products, D₁ and the temporary opening omissions. These extra equations do not enter the auxiliary pure-space estimates at these ranks.

## Remaining ranges

For 211≤r≤600 retain m=60 and the ordinary remainder projection outside B of cut21.md. Do not impose O at the preliminary tests and charge all 1024 equations at the anchor, increasing the direct cost to 5631. For r≥601 include O throughout the preliminary and auxiliary tests. Its 1024 scalar equations fit in the total and single-sign estimates. The last fixed test gives Π free through these initial readings. Thus at the anchor the direct cost stays 4607. No new observation reveals any raw digit being varied in a test.
