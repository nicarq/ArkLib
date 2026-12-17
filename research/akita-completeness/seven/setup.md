# Preserving earlier formal products with one shared tape

Use the [sparse placement and notation](argument.md). These are two sufficient tests for obtaining an A2 pair. Choose the first successful test and smallest usable pair by a fixed rule before seeing the tape. Only the input placement matters for the decisions.

## What the comparison retains

After the earlier integrations in [the energy argument](energy.md), row 6 uses only E2 and T2 indices 0–33. Row 7 uses T2 indices 34–97. It suffices to retain S2, the relevant earlier data, A3, the L2 coins and the products of S2 blocks 0–9 except for the eight target images. One can expose additional setup coordinates outside the designated directions.

Use big slots of 2,048 scalar words. The active A0 inputs read $I=\{43r:4\le r\le59\}$. Keep them fixed. For each active root block, its raw T0 image is a sum of distinct independent uniform slots with signed unit multipliers, and distinct active blocks use disjoint sets of these slots. Therefore the raw images are independent uniform **in the initial marginal**. Evaluate exceptional probabilities there. Never assert they are uniform after observation.

All setup directions used below are at big slots at least 256. A3 stops before 256, as do the A1 matrix, B1, D1 and earlier compression matrices. Z0 has support on $I$ and E0 vanishes. Holding the raw active A0 reads and all B0 formal products preserves S1 including its quotients. This also fixes S2 and therefore E2, given the early one-draw coins. See [the earlier exposure order](../placement/argument.md#observation-order). The only additional earlier measurements in these directions that need attention are the B0 products.

The eight B0 slices use blocks with the same quotient under division by 128. For any active block $b$, put $t=b\bmod128$. Its contribution to the slice uses big slots $11t,\ldots,11t+10$. This follows from [Akita equations (43)–(46)](../refs/akita.pdf#page=35) and the [subcolumn and digit addressing](../independent/sources/akita-params/src/witness.rs#L1078). One interval contains 88 degree-256 taps, ordered as eight subcolumns of eleven digit planes. Actual big-slot addresses coincide across slices. The argument preserves the full unreduced product of degree at most 510, including the data used for quotient lifting.

## Test A, delete the used slots

For pair $a,a+1$ with $a=4,6,8$, remove the fixed slots $I$ and the B0 intervals from both rows. Test the [required low-slot counts](argument.md) for all four source blocks. If any pair passes, revealing everything outside its surviving low slots fixes B0 and permits the rank argument directly. Block 4 and block 1 use exactly the same low slots.

The [enumeration](geometry.py) finds 34 possible low residues $t<59$, each with three eligible block choices. Residues above these begin beyond A2. The first two-row window can meet the low residues 24–33, the second 35–46 and the third 46–58. Resolve separately whether residue 46 occurs. Within either case the three remaining sets are disjoint. Enumerate each local failure set, then convolve the counts by cardinality. The smallest failure uses six residues. For example the blocks 280, 281, 419, 420, 303 and 304 together fail the deletion test, with repetitions allowed. Failure of a sufficient test does not establish low rank.

## Test B, compensate changes using higher addresses

Partition the six possible active slices into even $\{2,4,6\}$ and odd $\{3,5,7\}$. Each has 34 eligible high residues $t\ge59$. The even and odd high residue sets are disjoint. Require that, in one parity, each of its three slices contains at least **two distinct active high residues**. Fix that parity. Use A2 pair 4–5 for even and 6–7 for odd. Remove $I$ and all intervals used by the opposite parity. Even if every opposite low residue occurs, [the address counts](geometry.json) pass. We will allow the chosen parity's low addresses to vary. Its three formal observations will be preserved by correcting the higher addresses.

Pick two active high intervals per chosen slice by position alone. Each is beyond the entire A2 prefix and below slot 1408. The 11 consecutive big slots of one interval meet $I$ in at most one slot because elements of $I$ have spacing 43. Retain at least 80 of its 88 degree-256 taps. Take the union of these available addresses across the chosen intervals. Except on uniform mass below $2^{-268}$, their map to the three formal B0 outputs is surjective. Here is a proof allowing shared intervals.

### A simultaneous Hankel calculation

A linear functional on one formal product has 511 coefficients $y$. Its pullback on a tap whose coefficient polynomial is $d$ is $H_y d$ where $(H_y)_{ij}=y_{i+j}$ for $0\le i,j<256$. A nonzero annihilating tuple for the three outputs has maximum Hankel rank $r\ge1$. Fix the tuple and choose the first slice with that maximum. Freeze the source words of all other slices. On any available tap in either chosen interval of this slice the equation has the form
$$
 H_y d = c
$$
where $c$ accounts for **all** contributions of the other slices at this address. Distinct blocks within the chosen slice use disjoint tap intervals.

Choose $r$ independent columns of $H_y$. In each of the eight subcolumns fix the raw field scalars outside those $r$ coefficient positions. This fixes the nonpivot digits for all eleven planes. Every available plane now has at most one solution for its pivot digits. There are at most eight missing planes across all eight subcolumns, giving at most $8^{8r}$ completions by the balanced digit alphabet. The digits determine the original scalars by recomposition. The denominator for those words is $q^{8r}$, without a uniformity assumption about digit planes. The two chosen blocks have independent raw T0 words. Thus the probability for this tuple is at most $(8^8/q^8)^{2r}$.

There are at most $2q^{2r}$ possible Hankel matrices of rank at most $r$. For $r<256$ the exact count $q^{2r}$ also follows from [Dwivedi and Grinberg, On the rank of Hankel matrices over finite fields](https://arxiv.org/pdf/2109.05415#page=1). For completeness, take $n=256$ and let $d$ be the index of the first row dependent on its predecessors, starting at zero. When $r<n$ it exists and $d\le r$. The resulting length-$d$ recurrence holds for the first $n$ shifts. Its coefficients and first $d$ symbols determine an infinite extension. The extended Hankel matrix agrees with the first $d$ rows of the given matrix. Those rows are independent on their first $d$ entries since any combination zero there vanishes by the recurrence. Subtract the extension. Any first discrepancy at symbol $j$ is at $j\ge n+d$. The residual has a nonzero antidiagonal giving a triangular lower-right block of size $2n-1-j$ and is zero outside that block. Its rows belong to the original row space and have zero in the first $d$ columns. Thus the discrepancy length is at most $r-d$. This includes the zero-prefix case $d=0$. Counting the final arbitrary symbols gives at most $\sum_{d=0}^r q^{2d+r-d}<2q^{2r}$. At $r=n$ count all strings directly.

Union over the **whole tuple**. The unconditional bad mass is bounded by
$$
 \sum_{r=1}^{256} 8q^{6r}(8^8/q^8)^{2r}
 \le 8z/(1-z)<2^{-268},\qquad z=8^{16}/q^{10}.
$$
All interval choices and excluded slots were fixed by the input. No union over adaptive choices is used.

### Returning to the low addresses

Condition on the tape outside the free low and compensating high sets, then observe the three formal outputs. On a passing leaf the high map is onto. For each low assignment exactly one coset of the same high kernel gives the observed outputs. The number of completions is constant. Consequently the low slots are jointly uniform on the leaf. An adjustment to the high slots does not affect the opposite parity or any later retained product. This proves the uniform-tap hypothesis of [the pivot argument](argument.md). The rank test only fixes the **other** T2 outputs of blocks 0–9 at this stage.

## Counting placements, independently of the probability bound

Every one of the 56 entries has 306 block choices with replacement. Each slice has 34 high choices in its own disjoint block set. For a specified set of $j$ slices, the number of assignments with at most one distinct high block per specified slice is
$$
 N_j=\sum_{i=0}^j {j\choose i}34^i(-33)^{j-i}(306-34j+i)^{56}.
$$
Indeed for one slice sum the 34 singleton allowances and subtract 33 copies of the empty allowance. Inclusion–exclusion for a deficient slice of each parity gives
$$
 \sum_{i,j=1}^3 (-1)^{i+j}{3\choose i}{3\choose j} N_{i+j}
$$
assignments failing Test B. Its complement is 99.9321307…% of the ordered assignments. A [second count](test_rows.py) tracks zero, one or at least two distinct choices in each slice after each of the 56 entries. It gives the same integer. The calculation counts layouts. It plays no role in the tail probability, which is for **each fixed passing placement**. Test A covers additional choices including the rank-one examples.
