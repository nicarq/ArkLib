# A weighted path for two moving rows

Use [lateone/paths.md](../lateone/paths.md) for the geometry and [deficient/one_sign.md](../deficient/one_sign.md) for the uniform input law of one T0 component. Let C be any specified set of the 256 columns and let G be a known linear space of dimension at most g on these columns. Suppose two distinct rows i and j obey
$$
             \alpha B_i|_C+\beta B_j|_C+v=0,\qquad
             v\in G,\qquad\alpha\beta\ne0
$$
on the tested large sign. Neither ratio needs to be known. Choose either T0 sign for the label ranks.

Refine the two eleven-column grids into edges. A vertex represents a label in one row, with a zero vector for fixed data, and an edge joins the two labels covering its columns. The widths of internal edges alternate between $d$ and $11-d$, where d is the smaller circular distance of the two row residues modulo eleven. Give each edge the cost equal to its number of columns in C. Apply the following change to disjoint edge pairs from left to right.

* If $d\le3$, an edge other than the first has true width d, and the following edge has true width $11-d$, and **both** lie entirely in C, replace their costs $d,11-d$ by $d+1,10-d$.

Let u be the number of cheapest costs fitting $g+1$, including all zero costs. Then the T0 rank of all labels touching i or j is at most $1+u$, outside the exceptions below. This remains true conditional on earlier labels provided G is known there and rank is measured modulo those labels.

## Homogeneous walk

Hold all opposite T0 components. The first vertex is free. Walk to the right along the whole path, using a label for fixed data with a zero input vector at every artificial position before the source. At every edge there is just one incoming vertex and its neighbor is held. A vertex in the current span is known without a rank gain. The input ranks alone determine which vertices add one dimension.

Maintain the homogeneous solution space in $(\alpha,\beta,v)$ on the columns in C of the edges already visited. Its dimension starts at most $g+2$ and at least one dimension must survive. If the next vertex adds rank, normalize its coefficient to one in this space. The new slots in C must lie in a known affine image of this chart, using the held neighbor's values. Any deficiency gives a specified equation on distinct slots of this independent label, costing below $2^{-137}$. If the image is onto, requiring the incoming slots costs their full number in the chart. Provided a solution with both coefficients nonzero still exists, the drop in homogeneous dimension is the same. This also justifies changing the normalization at the next vertex. The proof uses the same homogeneous argument as the unweighted circuit test.

## One more unit at a short entry

For a pair where the cost changes, a gain at both edges consumes at least eleven dimensions as required. A gain only at the second consumes at least $11-d$. It remains to consider a gain only at the first. Denote the incoming label at that edge by i. Its first d slots are columns zero through $d-1$ in the label since the arrival is at a true grid cut. On the next edge, the other row begins a new label j at slot zero. Here the letters i and j denote the two rows in their arrival order.

Suppose the next edge costs no dimension at all. Then the homogeneous space obtained from the first edge already satisfies its equations. Choose any deterministic solution in that earlier space with both coefficients nonzero. This choice uses only the earlier labels, the opposite T0 components and the first d slots of the fresh label. For that solution, specifying either of two aligned projected slots on the second edge specifies the other one by an affine bijection. Its multiplier may be an arbitrary nonzero element of the large field. A prescribed projected slot determines its small digits by shortness, as in [projections/strips.md](../projections/strips.md).

Work at the smaller observation just before reading i, with no condition on either rank test succeeding. The free component of i supplies four independent 256-word native groups, one per opposite pair. Read the complete native groups used in the first d slots. The deterministic solution above is now known. Any subsequent group has scalar linear rank conditional on these observations. In particular let t be the rank of the first native group of j. The smaller observation gives its uniform affine law, even if these labels are dependent. Eight specified digits have at most $8^3$ preimages per scalar.

| d | Groups of i read | Next slot of i | Fresh planes there | Large-rank threshold for t |
|---|---|---|---:|---:|
| 1 | 0 | 1 | 5 | 194 |
| 2 | 0,1 | 2 | 2 | 73 |
| 3 | 0,1,2 | 3 | 0 | 6 |

For f fresh planes and t at least the threshold, allow all $8^{256 f}$ possibilities. Each specifies the aligned j slot zero. The cost is at most $8^{256 f}(8^3/q)^t$ by selecting t pivot coordinates. For smaller t, hold the first j group as well. With $d=1,2$ the f fresh planes are prescribed in the next i group, of rank at least $256-t$ since it was independent uniform before the last revelation. This costs at most $(8^{11-f}/q)^{256-t}$.

With $d=3$ move to the next column too. Slot 4 of i uses seven fresh planes in group 3. Slot 1 of j uses five planes outside the first j group. Allow every assignment of those five planes. Each prescribes the seven planes on the other side. The bound is $8^{5\cdot256}(8^4/q)^{256-t}$. All these estimates are below $2^{-137}$ at $q=2^{32}-99$. They use only the original marginal at the specified observation. Consequently there must be another dimension loss on the second edge. This proves the cost replacement. No unknown field ratio was enumerated.

## Prices and verification

The labels and edges depend on the block and the oriented pair. In the three-interior application the column sets are complements of the full band or of the three interior and two endpoint groups. The spaces are the corresponding exterior restrictions of L. Even allowing all 512 masks, 128 interior subsets, six blocks, four bands, 72 ordered pairs, four sign pairs, 50 steps and four tests per step, this uses fewer than $2^{38}$ events at $2^{-137}$ each. The honest selection factor is the original $251/250$.
