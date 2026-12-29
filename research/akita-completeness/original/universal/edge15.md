# An intrinsic opening test at arbitrary native rank

Use [Stock.openingEarly](../StockSource.lean) and the recombination and fields E,K of [opening15.md](opening15.md). Write Q=q⁴. This alternative does not assume any repetition. For **any** nonzero native input and ordinary query, test the following condition before the L1 point. On paths satisfying it, X₂[15] avoids the span of the first ten rows on both signs except on joint mass below **2⁻²⁴²**. A sufficient test before setup involves projections to at most 34 native rows per test. It has the same budget including its intermediate exceptions. Neither condition is claimed for every input. See [edge15.py](edge15.py).

## Boolean edges of the L1 opening

Select twelve of the thirteen X₁ rows 96,…,108. For a vertex v of the 12-cube write v=16c+h, 0≤h<16. For each selected row take its big slot at c, extract the 128 digits at positions 16j+h, apply Stock.pack and project onto the chosen small sign. Denote the resulting vector of twelve K-entries by A(v). On each of the twelve axes require the vectors

    A(v) ∧ A(v+2ⁱ),  v with bit i zero,

to span the 66-dimensional exterior square of K¹². Test both signs. This uses only T₀ values. Select the rows before the L1 point.

As in opening15.md recombine the eight digit planes and take just **one** embedding E→K on the twelve selected openings of X₂ row 15. This is a K-linear column map. The resulting vector is the multilinear interpolation of the A(v) at twelve independent uniform E coordinates, the four low and eight high axes. The first ten X₂ rows are already fixed before this point, as are all L1 mask choices. Their transformed span has codimension at least two. Choose any two independent K-linear functionals vanishing on it and apply them to the interpolated vector to get multilinear polynomials f,g over K. Row dependence requires both to vanish.

For each variable xᵢ write f=f₀+xᵢf₁ and likewise g. The polynomial f₀g₁−g₀f₁ is nonzero. Otherwise evaluating on the Boolean vertices of the remaining axes shows that the nonzero exterior product of the two functionals vanishes on the stated spanning list.

If at a common zero some derivative f₁ is nonzero, the other eleven coordinates must annihilate that nonzero polynomial of degree at most 22. The last coordinate is determined by f. This costs at most 12·22/Q² by interpolation on the independent E grid. Otherwise take a derivative of f of minimum order k nonzero there. Such a derivative exists since f is a nonzero multilinear polynomial, and k≥2. In its set of axes choose the first two, fixing all other coordinates. Deleting either chosen axis from the derivative gives a vanishing partial of order k−1, affine in the deleted axis with nonzero slope. To see that the two values are determined simultaneously, further differentiate f only in the other k−2 chosen variables. The result is bilinear in the two remaining axes with nonzero mixed term and both first derivatives zero there. These two equations give a unique pair. Union over at most 2¹² derivative sets. The total probability for both signs is bounded by

    2(12·22+2¹²)/Q².

## Input tests sufficient for the edge condition

For each axis prescribe 66 disjoint edges. The default uses rows 96,…,107 and the first 66 vertices with bit i zero, in integer order. Each endpoint v on each selected row b uses the native product of index

    floor((256b−16768+floor(v/16))/11).

Require the distinct native rows for that axis to be independent over both big factors. There are at most 34 per axis for the default. These twelve tests may use different native sets. Alternatively each axis can use any fixed edge list of the required size, with the same twelve opening rows.

For a given axis all touched native products are therefore independent uniform big cells on the **prior** setup law. The digit entries at all endpoint-row pairs are disjoint as entries of the expanded stream, since the big slots are distinct unless c and b coincide, and in that case different endpoints have distinct h. They need not come from disjoint sets of original field words.

Process the 66 edges in the prescribed order. At a first failure take a nonzero alternating form annihilating the preceding wedge span, chosen deterministically from those preceding vectors. It must annihilate the new wedge as well. Union over its at most 66 choices of a nonzero upper triangular coefficient at row pair b,b′. Vary only the new left entry on row b and right entry on row b′, fixing all other digits. The form is unchanged in this variation. Its vanishing is a bilinear equation in the two varying K-entries with nonzero mixed coefficient.

Each entry uses eight radix-eight planes at the same sixteen lane positions of one or two consecutive 256-word chunks. At most one plane is the top one. Choose seven nontop planes per entry, varying 112 digits each, leaving all other digits fixed. The two chosen entries together touch at most 64 original field words. Enlarge just these words to the independent digit grid with ten digits of size eight and a top digit of size five. This dominates the original uniform law at density at most (5·8¹⁰/q)⁶⁴. Projection after packing is injective on these short cells. Each varying K-entry thus has maximum atom at most 8⁻¹¹², independently, on the enlarged grid. Conditioning on all other digits before using that count is legitimate there. The bilinear equation costs at most 2·8⁻¹¹², allowing the one value making the slope zero.

Sum this cost with the enlargement factor over both signs, twelve axes, 66 additions and 66 row pairs. It contributes less than 2⁻²⁹⁷. No mask factor is needed since the tests depend only on T₀. The actual opening comparison is performed on its own later marginal after setup, before any point-dependent decisions.
