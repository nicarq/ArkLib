# Upper tail of the maximum of the 512 low pairs

Work on the law of tail.md. For every fixed request the joint selected mass of reach and max_j L_j≥28193 is at most .016091616. At 28097 it is at most .020027076. The uniforms, marked choices and exceptions are detailed below. The entire near-cap argument concerns the actual low energy of the prospective mask, without an opening or an L2 pass condition.

## What one bit plane gives

For a nonzero root consider the active B0 slices, their locations in S1 row 109 and the binary tests of tail.md. Fix a column pair j, k=171j mod 16. At each active slice b the 16×16 plane with a=(6+b) mod 8 is read in the low L1 cell at c=152+floor((6+b)/8)+v for its own plane index 0≤v<32. Interior columns use c=153,...,183. All eight chunks of such a slot are bit planes, with zero chunks for inactive slices. In the edge group j=384+3k a slice uses c=152 when b=0,1 and c=184 otherwise. Within each of those two lists the chunks have the same meaning as in an interior slot. The remaining chunks can be arbitrary. These addresses and the common mask of row 109 are essential. See pooledcost/coupled/side/digits.md.

A high pair requires both sides to be within δ of 14336. Where any packed input is nonbinary apply U(δ) from tail.md at that side with all earlier data fixed. Otherwise all chosen logical outputs must be divisible by four. Each location provides a congruence for the same signed mask in row 109. The shift

    8k−16a−g mod 128

contributes the lane values at times 16a+g+u mod 128 to logical outputs u=0,...,7. Use the binary columns of this map, with all output rows stacked if two cells are used. For any independent subset of columns, prescribing the signs and positions outside the subset determines the remaining signed entries by the two reductions of tail.md. Independence in one of the cells suffices. The right side of the congruence may depend arbitrarily on setup and the other masks.

## Cost of disjoint windows

Choose disjoint windows of shifts, each with independent columns internally. No independence between the spaces spanned by the windows is required. In a colex layer (n,h) partition the n free and 31−h forced positions between each window i and the complement. For a_i free and b_i forced locations, j_i selections from the free ones allow

    N_i(j_i)=C(a_i,j_i)·2^(j_i+b_i)

signed assignments there. On a tuple of counts summing to h, the number of signed solutions is at most

    [N_rest(j_rest) Π_i N_i(j_i)] / max_i N_i(j_i).

Delete the window with the greatest number of possibilities. As just proved, the other assignments leave at most one way to fill it. Summing and dividing by 2^(98+31) gives the bound. For the calculation form products of count-generating polynomials truncated at degree h. At each threshold z among all window values, retain exactly those coefficients whose N_i≤z, never truncating the complement by this test. The differences between consecutive counts give the sums for max_i N_i=z. An optional hit restriction subtracts the case where every window is empty. The script checks every layer total. Denote the sum over all k of this bound by D for a whole sixteen-column group. Here and below the sum over k uses each actual orientation on the colex law.

## When the columns are independent

A failure is charged under the one-plane grid density ρ=(2^32/q)^256 and local exception 2^−12000 from tail.md. For a window of ℓ=14,15 shifts beginning at g=−5, a nonzero combination has 17−ℓ common output times using only this bit plane. The first nonzero coefficient furnishes a distinct leading position at each time in every lane. Under the grid the failure probability is therefore at most

    A(ℓ)=(2^ℓ−1)·2^(−16(17−ℓ)).

If the preceding sixteen-time chunk is zero, take x≤g≤y with −7≤x<0 and 9≤y≤15. For a nonzero combination let g be the largest index used. At max(0,−g)≤u<min(8,16−g), the last used tap is in the bit plane. All other reads are from this bit plane or the known zero neighbor. The leading bits are distinct, giving failure at most

    B(x,y)=Σ_{g=x..y} 2^(g−x−16·[min(8,16−g)−max(0,−g)]).

If the successor is zero, use the reflected range 8−y through 8−x. This reflection only proves the same grid estimate. It does not reflect the law of the mask.

For t windows with these failure ceilings e_i, use one smaller backup window with failure ceiling e_0 and size u. If the first choice fails but the backup is independent, apply the signed deletion bound P_u from tail.md to the mask. Hence the total group charge with this backup is

    D + 16 [ ρ(e_0+P_u Σ_i e_i) + t·2^−12000 ].

The backup uses one of the same bit-plane marginals. The estimate follows by splitting at fixed setup and using a union bound. It applies also if the main charge was restricted to masks hitting a designated window.

## Groups still to cover

For each nonzero root use the fixed T0 run and a passing L0 response row r<60 outside the activation loss 2^−128. Here T1[r] is marginally uniform because its multiplier is fixed and nonzero. Mark this eight-group run as well as all pairs meeting any T0 low slot of any active root row. The 11 T0 groups of a single such row advance by three modulo 32 and intersect the T1 run in at most three groups. Thus at least 16 whole groups are marked, leaving at most 16. Charge all marked columns at the worse of the two indicated moment bounds of events.md. Choosing one mark per column suffices.

* With three or more active slices take any three distinct a. Use g=−5,...,9 on each and the first fourteen shifts of the first window for backup. They are disjoint on the mask because their starts differ by multiples of sixteen. The script takes the largest D over all triples. Including backup the sum over at most 16 remaining groups is below .015155441.
* With exactly two active slices the interior has a pair of chunks v,w in cyclic order, with zero predecessor at v and zero successor at w and 1≤w−v mod 8≤6. Choose g=−7,...,13 for v and g=−2,...,15 for w. These disjoint windows have failure bounds B(−7,13) and B(−7,10). Use the fourteen-shift backup at v. Moving both chunks cyclically by the same number of chunks merely permutes k in the sum that defines D. Charge the maximum over all six separations, below .000382675 including backup. For the edge use the first method with two windows. Its ceiling exceeds this interior bound. Fifteen times the interior bound plus the edge charge is below .011710765.
* The single active slice needs a separate argument because its 23 relevant shifts can all miss together in many columns.

## One active slice

Let J be the 23 shifts g=−7,...,15. Charge any miss of J once for each k across all columns, summing the exact miss probabilities. This is below .012944724 by the colex layers. In a layer a miss is impossible if a forced shift belongs to J. Otherwise its numerator is C(n−|J∩[0,n)|,h) over denominator 2^98. Every k has the same J in all columns.

Interior unmarked slots have a single nonzero bit chunk at row 109 with all other chunks zero. In the same column c every multiplier before row 109 is fixed before setup, because any active T0 entry would have marked this pair. Thus after fixing all masks, the parity offset is fixed before the grid comparison. For the nonzero 23-bit incidence vector v of the selected shifts on J, the map from each lane of sixteen bits to the eight output parities has binary matrix

    H_v[u,j] = v[j−u+7],    0≤u<8,   0≤j<16.

For each v of rank d this costs 2^(−16d) on the grid for the prescribed output. The number of support completions is at most C(105,30), since at least one shift is in J. Enumerating every nonzero v in rank23.cpp gives multiplicities at ranks one through eight of 3,12,48,192,768,3072,12288,8372224. Therefore the cost for an interior column on a hit is at most

    ρ C(105,30)/2^98 · Σ_{v≠0} 2^(−16 rank H_v) + 2^−12000
    < 2.374·10^−8.

The edge always has a zero neighbor in its own list. Use the 22 shifts −7 through 14 with a zero predecessor, and −6 through 15 with a zero successor. Use a twenty-shift backup −6 through 13 or its reflection. The cost of missing these 22 but hitting J is the difference of the two colex miss sums, in the actual orientation. Add D on a hit of the 22, with the backup term. Together the extra edge cost before using the fresh point is below .011867189.

For the edge only, consider J4=[171,183] in the root, as in pooledcost/lastrow/README.md. If it is empty of occupied columns, T1[109] supplies a mark covering the whole edge on one side. The proof there uses at most four varying B0 slices and here there is at most one, even if several T1 residues are live. Use its local failure 2^−244. When J4 is occupied choose one occupied column and a nonzero row in it in advance. Unless some E1 time polynomial of S1 row four is nonconstant, at all 64 times of one occupied stride-32 lane the six corresponding L0 radix-eight digits agree. Each scalar is then a multiple of 37449. Holding the other masks and supports fixed, two sign assignments differ at any scalar by less than 37449. The 41 signs are injected into the lane response by the unit argument of pooledcost/twosides/setup.md, Both address sets occupied. Thus all times being constant costs at most 2^−41 on the raw law. This test needs only the fourth row.

Outside this last exception each edge pair reads an E1 cell of row four at p=128+k, covering all times. For its packed input to be binary all logical digits must be divisible by four. The selected nonconstant time supplies this with probability at most (2^32/q)/4+11/q^4 by the slope test of proof.md. This is a bound at fixed earlier masks and setup, so it multiplies the extra edge cost. This step uses just one time per pair and a union over k. In total including all J misses and the 256 interior charges the single-slice contribution is below .015917598.

## Totals

Use the largest of these three contributions. Add 1024 U(δ) for any nonbinary side of a near pair, 512 times the greater marked probability from events.md at side threshold 14336−δ, and the stated losses. Divide the two early L0 exception costs by p0 only. Multiply by 1/p1 after this addition. multiwindow.log gives the selected ceilings in billionths. Every new test in this argument is a proof split on the original law.
