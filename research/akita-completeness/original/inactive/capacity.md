# Gaps in the low response at physical columns

Fix a nonzero native table and ordinary query in Stock.Challenge, then any passing root proposal before drawing setup. Use StockSource.lean, StockSampler.lean, StockFold.lean and the activity comparisons of universal/marginal.md. The counts below are deterministic. Any use of the marginal laws still incurs their original exclusions. Run python3 -B capacity.py and python3 -B pairgap.py.

Write G for the nonzero native blocks, N=|G|. Use structural activity for t<109 in X₁. The prescribed prefix consists of the first 16768 big slots. Row t is active if it contains a nonzero prescribed slot or meets [16768+11g,16779+11g) for some g in G. All other such rows, their openings and their T₁ products vanish. Define A as the residues t mod 8 of these active rows, a=|A|.

For p=16k+i with 0≤i<16 call k missing if neither of the following holds.

* There is a direct T₁ donor. This means floor(((k−28) mod 64)/8) belongs to A, since the raw segment starts at cell 12288+3520 and each product has 128 cells.
* Some c<256 with 3c=k mod 64 meets an active native packet, i.e. c=(16768+11g+u) mod 256 with g in G and u<11. The corresponding low cell in X₂ is in row floor(3c/64). Its 16 possible offsets i all use this same slot.

The raw packets may touch row 109. The direct donor criterion never uses row 109.

For each a the columns below bound N, number U of missing k, number J of pairs k,k+32 both missing, sum of counts of active X₂ cells over all missing p divided by 16 rounded up, maximum active X₂ cells at a missing p, and number of missing k admitting at least 15 active X₂ cells at one offset. The first line uses pairgap.py for tighter bounds. Physical columns with both low cells missing number exactly 16J since p maps to 3p mod 512. No collocation of the middle plane is assumed.

    a     N    U   J   sum  max   15+
    0    11   51  20   214    9     0
    1   146   48  16   646   17     7
    2   286   43  16   606   17    14
    3   426   38  11   548   17    17
    4   554   32  11   480   17    19
    5   671   24   6   378   17    18
    6   787   16   6   264   17    16
    7   904    8   0   136   17     8
    8  1024    0   0     0    0     0

For a>0 use just one active g. It supplies the eleven residues 3(11g+u) mod 64. Enumerate its start, upper bounding each uncovered p by twelve response cells plus all E₁ and T₁ cells whose row is allowed by A or is 109, and every unpadded suffix cell. The partial final group is allowed in full in this bound.

Rows 24 through 28 of X₂ are entirely T₁ cells from t=68 through 108. A product t touches rows floor((123+t)/8) through floor((124+t)/8), since the start in units of 128 cells is 123.5+t. Each g touches one or two consecutive t, hence at most two of the five X₂ rows. At least max(0,5−2N) of these rows are zero. If 4 is absent from A a single g cannot touch two of the rows, improving the bound to max(0,5−N). For U≥47 and a=1, unless A={4}, at least one of the five rows is zero. To check this last endpoint, after choosing one g there are at most 48 uncovered k. Choose 47 of them and allow every g consistent with their absence and with A. Their union still misses a row. Each forced zero removes ten T₂ products and an eight-plane opening.

## Capacities at every N

For n=64 retain missing k, and for n=32 retain paired gaps. Equivalently select c mod n whose 3c mod n has no direct donor at any of its 64/n lifts. Each g has start s=11g mod n and occupies eleven consecutive c from s. Count multiplicities w(s) after deleting all g touching any forbidden t<109. For u selected c the maximum number of admissible g avoiding all selected positions is the total multiplicity less the minimum covered by the union of cyclic intervals [c−10,c]. For consecutive selected i,j around the circle, the new charge is the sum of w over [max(i+1,j−10),j], using cyclic extension in the last gap. These disjoint charges cover exactly the forbidden starts. Enumerate the smallest selected c, then dynamic program over final position and number selected, adding the closing charge. This is frontier in capacity.py.

More generally test positions with no direct donor and at most L live native occurrences over their four low c, counting separately in each lift. Choose an inclusion-minimal subfamily of [c−10,c] with the same union. Each retained interval needs a private site. For at least three retained intervals the two gaps adjacent to each center thus sum to at least twelve, since otherwise the two neighbors cover the interval. Summing gives at most floor(n/6) retained centers, also valid for one or two. Thus reinstate at most L(64/n) min(u,floor(n/6)) active g. For a=0 use N≥2 as proved in the companion note.

The checker prints bounds on u for each listed N and L=0,1,3,6. In particular these are sufficient N for excluding even one such gap.

    L                      0      1      3      6
    single                752    753    755    758
    paired                511    513    517    523

Thus at N≥758 every physical low cell has a direct donor, one c with four active occurrences, or two c each with at least two. Indeed if neither multiplicity condition holds the four counts sum to at most 3+1+1+1=6. The same alternative holds in at least one low cell per physical column at N≥523. These are activity implications. No independence between the two cells of a column is needed.
