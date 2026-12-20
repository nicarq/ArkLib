# At least eight live rows when one direction moves six or more halves

Work at the fixed request in `rankone.md` and use its notation. Assume one remaining direction after z and $U_K$, moving at least six retained halves. This means at least three moving interiors, or two with both endpoints moving. Then **a miss requires eight or nine live rows**. In particular at least one endpoint must be live. The result uses all six physical windows with the same ideal setup, early coins and proof size. High bands and $\min(f,g)\le 1$ have already been excluded there.

## A projected set containing any basis

Take any interior basis A modulo L on the surviving sign. The sibling argument in `deficient/two_short.md` gives full projection onto A from $W_s=P_s\cap Z_K$ on each sign s. Enlarge A by inclusion to T with this property, requiring both signs throughout.

T spans both interior spaces modulo L. Indeed, if some j outside T is free on one sign given T, every projection equation on $T\cup\{j\}$ has to involve j since the projection on T is onto. The same sibling argument covers it, even if T has dependencies. Thus T could be enlarged.

For $s=|T|$ this gives
$$
 s\ge\max(f,g),\qquad
 R=8s+4U\le\min(p+f+u-1,p+g+v).
$$
Use $o=p+g+v-R$ as the unconditional exterior cap on the frozen sign. As T spans both signs, the interior projection spaces needed in (1) of `rankone.md` are known after the labels of T. In fact the span of L and the rows of T is then $P_0$ on each sign. For every other j at least one of these projections fails on $T\cup\{j\}$. The local test applies to all such rows with the same T.

## Counting every possible moving anchor

Run `python3 -B joint.py` beside `rankone.py`. The coarse search is the pair of necessary inequalities in `rankone.md`, now using $a=\min(f,g)\ge2$. To obtain its second inequality use a basis on the sign of rank a first. There are at most two crossings touching each basis row and at most one per endpoint. The $20a+10e$ allowance pays for the possibly omitted fragments at the later group.

For each profile the new search places A first, then other interiors, then endpoints, with caps $k+o$, $p+f$, J respectively. Here A is on the surviving sign regardless of which sign was used in the coarse search. Impose o on every row of the full basis. For a surviving A try all possible T as above. Place $T\setminus A$ immediately after A with the same $p+f$ cap. Count labels touching T to bound $r_T$ on either sign. Apply the smaller of $p+f$ and (2) of `rankone.md` to all other interiors after T. Endpoints remain last.

Each moving interior extends to some basis A. The union of candidate bases must contain every moving interior. The replay counts both alternatives.

| Moving rows required | Coarse profiles | Survivors | Exterior caps |
|---|---:|---:|---|
| At least three interiors | 450,960 | 16 | Fourteen at one, two at two |
| At least two interiors and both endpoints | 291,648 | 2 | One at one, one at three |

All survivors have seven live rows and block at least 24. For exterior cap three the only layout is block 27 with band zero and live rows $0,1,2,3,4,5,8$. The two gaps outside K have lengths 16 and 192. The other layouts need only the four-column alignment.

## Distinct exterior slots

In blocks 24 through 28 all slots in these rows come from eleven-slot labels, with no fixed prefix. At the fixed request each active label has a uniform full image. This is the single-label marginal of `residualrank/zero.md`. Each of its slots is nonzero on both signs outside the activation exception. To see the bound directly, a zero projection determines that short slot. Recording the ten others costs at most $8^{20480}$ possibilities against $q^{2048}$ outputs, below $2^{-4095}$ for a given label and slot.

Every moving row has a nonzero slot outside K, since a row supported in K vanishes on fixing $U_K$. On the frozen sign all exterior rows belong to the projection of $L_-$ away from K, of dimension at most the indicated exterior cap. The single-label projection test of `residualrank/zero.md` also bounds the number of slots outside K of **each active fragment** in each row by that same cap, even for labels outside any chosen basis.

Consider a gap of the complement of K within the 256 columns. Its length is at least twice the exterior cap by the gap calculation above. Any nonempty exterior fragment must touch an edge of a gap. An entire label has length eleven and a fragment shortened at a row cut touches the edge of the row. A fragment cannot cover an entire gap. Thus exterior slots in that gap lie in disjoint runs from its two edges, each no wider than the exterior cap.

For a fixed edge, nonempty lengths from different rows are distinct. The inner end of the run is a label boundary. Label boundaries on absolute row j are at residues $16768-256j$ modulo eleven, distinct throughout the window. Consequently in any nonempty subset of rows with exterior slots, choose a used edge. The column furthest from that edge among the runs there is nonzero in exactly one of those rows. A linear dependence with all coefficients nonzero on its support is impossible. All exterior-bearing rows are independent on the frozen sign. In the first count three movers exceed dimension two. In the second count four movers exceed dimension three.

## Checks and costs

`extra_controls.py` recomputes the coarse ranks and examines all 27,970 possible short exterior fragments across the four low bands, every mask and the five full-source blocks from the physical addresses. The one-sign and local equation union for this supplement is given in `nearfull.md`. The single-slot test adds at most $6\cdot10\cdot512\cdot211\cdot11<2^{27}$ tests at $2^{-4095}$ per test. The marginal projection test on an active label uses its earlier allowance in `residualrank/zero.md` or the same union again. All prices concern the original unselected proposal.
