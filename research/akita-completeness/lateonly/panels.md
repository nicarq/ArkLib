# A family missed by both 16-row tests

## Construction

Use the [dense row formula](../earlyspan/family.md#dense-inputs-of-ranks-1003-through-1024) with $n=8$ and any root rank $1003\le k\le1024$. There are eight representative panels of 128 columns, numbered 0 through 7. Use each once in this order at positions 0 through 7. Choose a label from 4 through 7 at position 8 and any labels at positions 9 and 10. In the last nine positions 11 through 19 use all eight labels with a single repeat. Require both occurrences of the repeated tail label to lie in positions 13 through 17.

The 1,024 representative columns have the same tag assignment for every order at a given rank. Write $Z=X^{16}$, $Y=X^{32}$ and $V_i=Y^{i\bmod64}(1+Y+Y^{3+\lfloor i/64\rfloor})$. With tag $j$ the entry is $V_i(1+Z\lambda_{i,j})$, otherwise it is $V_i$. The vectors $\lambda_i$ are the first $k$ basis vectors followed by the [earlier signed combinations](../earlyspan/family.py). The [new assignment](orders.py) uses two starts 72 and 132. For each start $s$ and $0\le x<24$, reserve column $43x+s/6$. These 48 diagonal columns are all different. In sorted order give them the even tags 0 through 94. Put the matching odd tags at the first 48 unused positions avoiding **all** columns read by either square below, including the five opening columns. Fill the remaining tags up to $k-1$ in increasing free positions.

All 1,024 representative columns occur on the tail, so scalar repair is available. Every representative panel has at least 107 tags unique to its own columns since at most 21 columns in total are untagged. Different orders therefore give different root tables. The [scaled-column argument](../earlyspan/family.md#rank-and-repair) gives rank $k$ in each factor and the same admission check. At rank 1,003 every image can be recovered from the others. The [restriction to image indices 13 through 1,012](../earlyspan/family.md#a-smaller-deficit-for-every-constructed-input) still has combined deficit at most 16. That argument depends only on the row coefficients and the existence of all tags on the tail.

Each panel occupies three whole rows of $E$, the early response matrix. Row $x$ has label $3b_{\lfloor x/3\rfloor}+x\bmod3$ for panel order $b$. Equal labels force equal rows on every passing proposal. Rows 24 through 26 copy three rows in 12 through 23. The repeated tail panel copies three rows within 39 through 53. Hence **both** sets $[11,27)$ and $[38,54)$ have rank at most 13 on every column subset. In particular both choices of the [earlier 16-row condition](../earlyspan/rank.md#early-tests) fail deterministically.

## All fixed queries with three products

Take the first 24 rows as representatives. For each start $s=72,132$ form the square with entries $E[x,s+2y]$ for $0\le x,y<24$. The first square lies on $J_0,J_2$ and the second on $J_1,J_3$, using [the correction regions](argument.md#tests-before-observing-the-setup).

Use the [paired-mask count](../earlyspan/family.md#counting-failing-pairs). At a first singular leading square of size $x+1$ the diagonal is the low slot of column $43x+s/6$. All other entries use smaller columns. On the other columns read by this square the two rows assigned to the diagonal agree after multiplication by $Y$. At the diagonal they differ by $-YZV_{2j}$, of odd coefficient sum, where $2j$ is the assigned even tag. With all other masks fixed, each value of $C_{2j}+Y C_{2j+1}$ permits at most one passing pair that makes this the first singular square. This uses the cofactor and the low digit modulo eight.

There are $9^{64}$ possible sums at most and $2^{256}$ original mask pairs. Over both starts, signs and first failures, the probability of a passing proposal missing the test is bounded by
$$
 4\cdot24\cdot9^{64}/2^{256}<2^{-46}.
$$
The test is on a prospective draw before selection. On success the 24 representatives are independent in each factor on every repair region. The rank of the first early band on all columns is 24 per sign, so the larger band has combined rank at least 48. Adding the five opening rows can cost at most ten directions across signs. The two untested rows cost four. With $\Delta_a\le16$ the [three-product half comparison](argument.md#tests-before-observing-the-setup) therefore applies with $t\le14$ for every ordinary query.

## A nonzero opening with only two products

The two-product proof has a different sufficient condition. Require the five complete opening rows $O$ to be independent on $B=[53,58)$ in both signs. The query is fixed and this condition uses no mask or setup. The zero opening also works by simply omitting the five zero rows.

For nonzero openings meeting this test, put the five rows of $O$ first and the columns of $B$ first in each square. The initial determinant is nonzero. The opening rows are fixed throughout. The extra entries in each early row use strictly earlier columns than the diagonal by [openingBefore](LateOnly.lean). The tags were placed to preserve the paired-mask identity there. The same first-failure count now proves rank 29 on both augmented squares, with the **same** $2^{-46}$ exception. We use this as an alternative argument, without requiring simultaneous success of the unaugmented squares. Since all other early rows are copies, $d_a^\pm=0$ and $t=4$. Two late reductions suffice even for the half comparison. Independence of the early representatives also follows from this augmented test.

For a concrete set of queries, put the first five packing coordinates equal to zero and allow all remaining coordinates to be arbitrary. The [ordinary partial evaluation](../selectors/openings.md) reads coefficient $32j$ for carrier index $j$. Only $V_i$ contributes in that lane. The tag corrections use exponents $16\bmod32$. Across the 512 polynomial positions the value is constant, so the multilinear weights sum to one. In every row the result on the first extension coordinate is
$$
 \left(\sum_{a=0}^4 128^a\right)V_i
$$
in the 64 carrier indices. The other three extension coordinates vanish. This is a nonzero opening for every matrix in the family.

For opening row $u$ starting at zero, slot $j$ and native group $g$ from 0 through 7, divide $2048u+8j+g$ by eleven. The quotient is the root row and the remainder selects its balanced radix-eight digit. Place that digit at offset $256g$ plus the carrier index. Compute the five-column determinant in the integer negacyclic ring. The coefficients at degrees 139 and 1,163 are **0 and 251**. Therefore the projections of the determinant have nonzero degree-139 coefficients $\pm251\sqrt{-1}$ modulo $q$. The [calculation](opening.py) uses subset expansion and separately sums all 120 signed permutations for the coefficient pair. Both give the [recorded residues](opening.log).

## Counting the layouts

At a start $s=0,4,5,6,7$ consider $x=s+4j$ for $0\le j<14$. Successive entries have distinct labels because their phases modulo three differ. When two labels agree their phases agree and their panel indices agree modulo four. Conversely each residue class of panel indices modulo four occurs in full at one common phase in some layout. For residues 0, 1, 2, 3 one may start the corresponding subsequence at rows 0, 4, 6, 9 respectively and increase by 12. The last subsequence lies in the layout starting at 5.

Thus the maximum multiplicity $h$ is the maximum number of copies of a panel label in a single residue class of panel indices modulo four. The first eight positions contribute at most one per label and residue, the next three at most one more, and the tail at most two more. Hence $h\le4$. The [moment argument](argument.md#response-moments) keeps the same representative product when it is read again.

There are $4\cdot8^2\binom52 8!=103{,}219{,}200$ possible orders at each rank. To count orders with multiplicity at most a chosen $h$, fix the first eleven labels and the positions of the duplicate. This leaves a bijection between eight tail classes and the eight labels. For each class, forbid a label exactly when its addition would exceed $h$ in some residue. The permanent of this zero-one matrix counts the bijections. The [assignment program](orders.py) sums the permanents and takes successive differences. The [second check](enumerate.cpp) visits every order, constructs the actual 60 labels and measures multiplicities on all five layouts.

| Maximum multiplicity | Orders per rank | Joint L3 bound for each fixed input |
|---:|---:|---:|
| 1 | 927,744 | 0.6149% |
| 2 | 81,702,336 | 0.6453% |
| 3 | 20,266,560 | 0.6845% |
| 4 | 322,560 | 0.7329% |

The family contains 2,270,822,400 input tables over 22 ranks. The [counts](orders.log) describe only this deliberately structured family. In particular the probability estimate is pointwise, independent of any distribution over these orders.

## Physical checks

The [replay](history.sh) uses the pinned masks and the earlier [response constructor](../earlyspan/physical.cpp). The [six examples](history.log) include all four multiplicities, ranks 1,003, 1,004 and 1,024 and a nonzero opening. In both big fields the [checker](physical.cpp) measures the old ranks directly, checks the 24 early pivots for each start and computes the remaining five-by-five determinant after eliminating the early rows. On the early rows it uses the subring in $Z=X^{16}$. On the opening it uses the full degree-1,024 projection. The augmented rank is 29 in all cases. The tape checks verify placement and arithmetic. They do not measure a rare-event probability.
