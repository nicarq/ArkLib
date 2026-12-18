# A root where every image repeats

The following test replaces the [image certificate](rows.md#family) while keeping the mask certificate. The same 0.6748% joint L3 bound applies. The change concerns **which T0 images are actually visible during each rank test**. Later observations may reveal every image without affecting a rank already established.

## A smaller set of observations

Use the T0 indices in the following union $V$.

1. All indices with a slot in rows 65 through 109 of $S_1$ at a column in $[16,128)\cup[195,256)$. This contains every $J'_a$ used to enlarge the early minor.
2. All indices with residue modulo 128 in $[2,24)$ or $[77,85)$. These suffice to know the B0 multipliers on the original changes and on the auxiliary repair in the mixed comparison.

[Enumeration](copies.py) gives 772 indices from the first test, 824 after union. For $k\le384$ obtain $D'$ from the 180-row set by replacing 280, 536 and 792 by 286, 542 and 798. For larger $k$ use the original 256-row set, which contains this new 180-row set. Require in each big field factor
$$
   \operatorname{rank} M_{V\cup D'}-\operatorname{rank} M_{V\setminus D'}=|D'|.
$$
Also require the [fresh-image test](../response/response.md#tests-on-the-root) on the four response anchors against their respective compression indices. These indices can extend beyond $V$. The extra test is necessary for the stated route to the 296 comparisons.

Here is why the smaller condition suffices.

* The [early mask argument](rows.md#early-rows) uses no raw images. For the late minors the openings in row 65 are fixed by the query. The suffix of row 109 is excluded. Every other coefficient of each minor comes from an image in $V$. Fix only the images in $(V\cup D')\setminus\{i\}$ when counting a possible first failed diagonal in image $i$, plus the unaffected words of $i$. Conditional uniformity follows by [fiber translation](FreeImage.lean). Nothing requires freezing the other images. The smaller set still passes all matching checks at $p=12$.
* All 64 auxiliary images are in $D'$. Their joint uniformity before conditioning suffices for the [ordinary compression repair](products.md#eight-ordinary-b0-products).
* In the [mixed comparison](products.md#the-mixed-low-and-middle-moments) vary just $[32,128)\cup[195,256)$, giving 157 columns. The same six-row test still has at least 22 candidates in every row. One selected image has all eleven slots inside these columns, with residue at least 24 outside 77 through 84. The three replacements are needed for this particular choice of columns in rows 77, 88 and 99. The small pivot minor uses only images in $V$. The B0 repairs read only images from the second test. The residual D0 functional is determined by these and the query. In counting failure, expose just $(V\cup D')\setminus\{i\}$, with the same recovery of the hidden image $i$.
* Now fix all T0 images and the L0 measurements as in the original argument. The B1 entropy and binary lists need the certified **rank** of those earlier maps. They do not invoke the previous conditional distribution after additional measurements. For example, a suffix entry may reveal a copy of a previously hidden value. The ability to change the T1 products using the chosen columns is already an algebraic property at that point.

## No individually independent image given the rest

Take $k=180$, $A=D'$, all background entries one and all tags one. For each $i\in D'$ choose a distinct partner outside $V\cup D'$ and give it exactly the same row of $M$ as $i$. There are 197 possible positions, leaving 17 spare. Give the four anchors partners with residues at least 59. This affects only rows outside $A$ and only columns in the modified interval.

All rows now have an identical partner. Given the remaining 1,023 images, **every individual image is determined**. The global rank increment for $D'$ is zero. On the restricted union there are instead 180 distinct changed rows and a common row. Removing $D'$ leaves only the common row. Thus the visible rank increment is 180. For the separate anchor test, neither the anchor nor its partner occurs at the observed residues. Subtracting the common row shows that the missing column gives a new direction in either factor.

The [fixture](copies.py) checks the label counts and the physical slots of the partners. The [reconstruction](history.log) checks all 843 repeats beyond the first occurrence of each of the 181 row types on a single tape. Its equality check is a control for the address calculation. The rank argument is algebraic and applies to every tape.
