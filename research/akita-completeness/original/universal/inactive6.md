# Paying for row 6 from other fixed products

Use the intrinsic assertion for row 6 of [high68.md](high68.md). The following test on a repeated nonzero native block replaces the rank condition on the root upper product. It only uses F and t as **maps** on the unrestricted setup, fixed by the native table, query and returned root proposal. No condition is imposed on the root opening. Run [inactive6.py](inactive6.py).

Choose seven different rows in [15,23) in some order. For each new row s choose one line from the following table. The last line is compulsory for s=15.

| a | cells j of X₂ | raw index for row s |
|---|---|---|
| 5 | [128,192) | 5+8(s−16) |
| 6 | [192,320) | 6+8(s−16) |
| 7 | [320,416) | 7+8(s−16) |
| 8 | [448,576) | 8+8(s−16) |

For this a require that the indicated raw F reading increase rank on **at least one** big sign through the readings on **the same line** of the previously chosen rows. When a<8 and row 15 has already been chosen, use t in place of its raw index. Signs and lines may vary at each step. Thus independence on just one sign of the seven multipliers with indices 6,14,…,54 suffices by itself. The choice is fixed before setup.

This test gives the row 6 intrinsic conclusion outside joint mass below **2⁻¹⁶⁸**. It can be used in high68.md with the other increments, and with the same exterior requirement for the actual high products. It does not imply that exterior requirement.

## Holding the root quotient through the B₀ comparison

Strengthen the common formal B₀ estimate in high68.md to retain A as well. On the same eleven positions preserve the entire formal product with Z₀, at most 4095 scalar equations. This implies preservation of t provided the expanded aggregate root mask is a unit. It is either a unit or zero since its coefficients have magnitude at most 2048, so vanishing on either big sign implies every paired coefficient zero. In the zero case Z₀=0 and one may impose t alone. Add formal D₀ as before. For Hankel rank r the available digit pivots now number at least

    R = ceil((88·256−4095−511)r/256)   if r<128,
    R = 88r−4095−511                  otherwise.

The full formal product is an allowed constraint in the chunk shortening bound of [complete.md](complete.md). The r spanning digit columns per chunk can be chosen at the same indices for each of the 88 chunks. All chosen pivots therefore touch at most 8r distinct original words of t, since each of its eight groups uses eleven planes. Each word with n pivots saves at least 3n−1 bits. With the top among them it has at most 8^(11−n) assignments of nonpivots. Otherwise there are at most 5·8^(10−n). This gives the improved total 3R−8r. The minimum surplus before the projective factor four and grid density two is still 173 bits, and the total cost below 2⁻¹⁶⁹. Consequently at fixed t, U on [0,256), A, formal D₀ and reduced B₀, all 255 upper words of B₀ are uniform on good earlier leaves.

## Rank on cells that do not use the B₀ upper words

Let J be the union of the four intervals. Test the chosen seven rows on both small signs. At each step keep just the measurements on the indicated line for the previous rows. The exceptional case of row 15 before a<8 uses X₁ openings of indices 100 through 108, which are fixed at t and the L1 point. The new product has at least a whole big sign free. The line includes the first or second 64 cells of its 128-cell expansion, thus all eight planes of the corresponding 1024 field words. Projection from one pure big sign to either half of coefficient positions is injective. A prescribed array has probability at most q⁻¹⁰²⁴ even if the other sign is held. Here use the unconditional affine marginal at the fixed L1 point, with no extra setup observations.

On a small sign the span of the earlier rows on that line contains at most 2^(6·512) possible arrays of packed digits by the determining-cell argument of high68.md. Seven steps therefore establish rank at least seven on J, with total exception below 14·2⁻²⁹⁰⁰⁰. Dependence on the union would imply dependence on the line used at that step. This price precedes all later rank and selection tests.

## The remaining coordinates

Use the row 6 low response cells for c=141,142 as in [sparse68.md](sparse68.md), calling their set S. At the stronger B₀ comparison fix a prospective L1 tuple and the L1 point. All 22 predecessors on J and S, and row 6 itself on J, are fixed. Indeed no tested cell visits the opening of X₁ row 109. On J no response reads a source slot touched by the upper B₀ expansion, and on S only row 6 does. Actual first quotient terms are fixed by t,A.

The predecessor span on J∪S has dimension at most 22 and projects to dimension at least seven on J. Thus at fixed row 6 array on J, the possible extensions in that span to S are empty or an affine space of dimension at most fifteen. At most fifteen determining cells suffice. Each admissible short array on S recovers the full upper product by the two-column argument of sparse68.md. The conditional price is at most 2^(15·512)/q^255 per small sign. Sum over signs and 4096 prospective proposals to obtain the claim.

More generally it suffices to demand rank increment at most fifteen from J to J∪S for the predecessor matrix on that earlier marginal. This diagnostic before observing the upper words requires no condition on F. The explicit test at the start is one way to price it.
