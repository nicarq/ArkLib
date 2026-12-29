# Six separate comparisons on arbitrary inputs

In perprice.md replace the periodic assumption by the following tests. Use an order of Z₂ rows 0 through 5 fixed before the comparisons. For each r choose one complete T₁ product with index congruent to (5,6,7,1,2,3)[r] modulo eight. For that comparison hold the other X₂ inputs needed to compute response digits appearing in r and its predecessors in the order. This includes any relevant suffix and quotient inputs. Require the product to admit a uniform comparison with these entries held, with the density specified below. No comparison jointly varying the six products is needed. This is an implication on the original unnormalized law, with all additional projection exceptions external. Arbitrary input rank alone does not establish these tests.

Equivalently, after the radix-16 comparison, it suffices for the selected X₂ physical packed cells to have independent uniform logical digits under the comparison retaining those other inputs. In fact, use only the cells whose raw response position k has 3k,3k+1,3k+2 entirely in the 512-cell row. Thus the product's digit letters crossing a row boundary can be frozen on the auxiliary grid. The product need not be in one physical X₂ row. Each varying cell still has just one prospective mask acting on it. The proof works with one independently varying input per such k, even if these inputs come from several products, with the remaining inputs held as specified. Require total density at most 2²⁰ for each separate estimate including any proposal or grid factors needed. This covers 4096 prospective L2 attempts and density (2³²/q)^(65·2048). One may use the fixed-leaf first-success domination instead when available.

## Geometry and proof

With positions and packing in Stock.foldParts, the product begins at column (15808+128t) mod 1024. Select the last row seen by a fixed character. The private low starts in that row have local columns

    J = {j∈[0,510) : 512r+j=3k for a selected k}.

Run sixfresh.py. The respective starting k are 64,192,320,576,704,832. Each J has at least 106 positions and at least 21 on each of the twelve Boolean faces of perprice.md. The applicable high vertices, each corresponding to 64 consecutive cells of the row, are 3–7 for r=0,3, 1–6 for r=1,4 and 0–4 for r=2,5. Inside each such vertex every 8-cell group contains two complete private triples by the alignment check in the script. Each vertex set contains two disjoint edges and a further vertex.

A selected low has maximum atom L=2⁻¹² when read by the nonzero K functional of row r, as in tenz.md. The private triples from separate starts here are genuinely independent. Therefore the five selected vertices have independent function-field entries of maximum atom d=L². In the regular triple calculation the cost of a nonzero constant ratio is bounded by

    (9d⁴)² + 6d (12d³+9d⁴)².

If both edges have zero a at all endpoints use their second alternative in tentiles.md. Otherwise a good endpoint fixes the nonzero ratio. The fifth vertex must satisfy its nonzero polynomial equation of degree at most six. This gives the additional 6d by the polynomial zero bound on the eight independent values, since the coefficient transform is invertible. The identically vanishing determinant cases cost 3(4d³+d⁴)²·2d by the same fifth-vertex step. The cases of a and a second coefficient vanishing and of a common z factor cost 3d¹⁰ and (d²+d³)⁵ respectively.

For all other possible common factors use the increasing-j rank-one test of perprice.md. Count the entries with j∈J and at least one of bits 4,5 set. An earlier correction term or anchor entry is available even if outside J. It uses only the retained rows' data and earlier exposed donor cells. The scalar guessing bound there gives total cost ≤2⁻¹⁷⁴ for every row, including the sum over S. A constant face costs at most L²⁰ and a globally constant polynomial costs at most d³⁹. With the entire 2²⁰ density allowance the algebraic error is below 2⁻¹³⁷ and both constant errors meet the requirements of pergeom.py. The remainder of perprice.md is unchanged.
