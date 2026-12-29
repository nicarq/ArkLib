# A finite list of scalar rank tests for the exterior

This is a further variant of scalar.md and proof.md. It **replaces** their exterior tests and the treatment of T₃ band 3. The same joint bound <2^-236 holds on paths passing the resulting tests. All exterior tests here are ordinary ranks on fixed submatrices over F, including a separate projection to each CRT sign on one window. No minimization over functional tuples is needed. Run exterior.py for the offsets, dimension budget and bounds. No early frequency estimate is claimed.

The first 1792 cells suffice for every T₄ and later read. Reserve U[0,1808), aligning with the last binary/padding boundary in S₃ row 11. In band 3 of width 512, interior means local [0,272), exterior means local [272,512). The latter has no row 11 contribution. Bands 4 through 7 are wholly exterior. Set P to the projection of K on this shorter prefix, E to K with the prefix fixed, using K from proof.md. Require six Z products on each of the five exterior portions jointly onto on E and call their joint kernel there E₀.

## The tests before T₂

Require all projections in the following list to be onto. A projection to whole cells is an ordinary scalar projection with 128 outputs per cell. Offsets refer to all indicated bands jointly, with one output for each band and cell.

| Kernel | Bands | Offsets | Projection |
|---|---|---|---|
| K with first 4096 cells held fixed | global | [4096,4114) | whole |
| E₀ | global | [1808,1905) | whole |
| E₀ | 4–7 | [0,49) | whole |
| E₀ | 3 | [272,290) | whole |
| E₀ with U[1808,1888) held fixed | 4–7 | [0,45) | whole |
| E₀ | 3–7 | [272,363) | each sign separately |
| E₀ | 3–7 | [272,338) | whole |

Each test is unconditional on the values of T₂. For interior band 3 only, replace both earlier interior T₃ tests by whole-cell surjectivity onto [0,18) from P directions supported in that band's local [0,272). No Z test on this portion is needed. Use the first three full interior bands as in scalar.md. Continue to use the D₃ prefix requirement there.

For any subsequent test referring to P use the shorter prefix. In particular on width-256 band 6 the local T₃ equations to retain in a z₃ projection test can be reduced to row 11 alone, since the other eleven can be cleared in the exterior. Retaining all twelve is also sufficient. As in scalar.md, require any tests on the actual kernel for the later digits.

## Proof

If the setup kernel projects fully to m whole positions jointly on a set of bands, its contraction rank there for any nonzero tuple is ≥64m. When both CRT factors occur among the tuple the lower bound is 128m, even if the two components appear in different bands. Indeed whole projection allows varying one coordinate in each active factor independently. An onto projection to one sign alone also suffices for 64m if the tuple is supported on just that sign. Losing k scalar directions by additional equations reduces all bounds by at most k. Only the number of constrained values of the new independent digits matters. This argument does not require embedded spaces in the initial kernel.

First clear B₂ output 1 beyond 4096 and B₂ output 0 on E₀, as in proof.md. Each obstruction is charged on the corresponding single global interval in the table. The permissions for the auxiliary B₂ replacement are unchanged. Once that replacement is made, all binary data are fixed along with the first 64 setup cells, D₂ and the auxiliary pair. Work in the independent radix-16 grid and use the following order.

1. On E₀ add together B₂ output 0, the four products of row 11 on bands 4–7, and the product of row 10 on the tail of band 3. A nonzero B₂ functional is tested using Y₂[1808,1905), absent from those row-11 products and the row-10 tail. The rank bound is 97·64 and the dual parameter count is at most 6·128 scalars. With no B₂ functional but a nonzero row-11 tuple, use Y₂[2320,2369). For a tuple using a single sign the rank bound is 49·64 and the dual count ≤4·64+128. For both signs use 49·128 and ≤5·128. If the tail alone occurs, its digits start at Y₂[2080] because row 10 starts at 1808 and its tail begins at local 272. The 18-cell projection suffices.
2. For the remaining row-10 products on bands 4–7, restrict temporarily to E₀ with U[1808,1888) fixed. The preceding B₂0 map restricted to that space no longer sees Y₂[1808,1888). Neither do the preceding row-11 or tail products. Impose the preceding six products at cost ≤768 scalar dimensions. The rank is now ≥45·64−768 or 45·128−768 according to the number of signs. The dual counts are ≤4·64 or 4·128. Thus these four products are jointly onto modulo the preceding ones. Using the temporarily restricted subspace for this test gives the asserted rank increment on E₀ itself. Return to E₀ without the extra freeze.
3. Add the five products on bands 3–7 for each of rows 6,7,8,9 in order. The common high interval is entirely fresh, since all these digit indices are below 1808, and the exterior B₂0 map begins at 1808. At worst there are ten earlier cell equations from the first two steps and three preceding groups of five. For a tuple using one sign the contraction rank is ≥91·64−3200 and the dual count ≤5·64. For both signs use 66·128−3200 and ≤5·128. These estimates finish all required exterior products. Correct B₂1 last using its far interval.

Every displayed test has 4·rank minus 32·dual count ≥256. As in proof.md the scalar rank increment is justified by restricting the prior products to the stated kernel before exposing the fresh digits. For a putative nonzero scalar functional annihilating a new product, the test forces the stated number of independent linear equations on those digits. No conditional digit independence on the event of earlier successful tests is used.

The exterior therefore clears B₂ and all T₃ products in bands 3–7 except the band-3 row-11 product. The latter uses no exterior addresses. Add it on the interior using the independent Y₂[2320,2338) and the whole 18-cell projection. Its other coefficients are held fixed. It touches neither D₃ nor the first 64 setup cells. The other eleven products of that band can then be corrected without changing it. Bands 0–2 proceed as in scalar.md. Correcting exterior products never changes the first 1808 cells. Thus every subsequent test in the scalar argument still uses the true projected kernel. In particular a direction supported in the last interior width-256 band with its row-11 increment zero can be lifted without keeping the other eleven local T₃ increments zero.

In this count each two-sign test is charged once for the two-factor case and once for each one-factor case. Even charging all six initial products for the first three interior bands separately, the resulting total number of charges including global densities and selected-mask unions is less than 2^20, as checked in exterior.py. This gives the claimed <2^-236.

## What the dimension budget establishes

The exterior in [1808,4096) contains 2288 cells. Allowing 110 full degree-2048 T₁ rows costs 1760 cells. There are at most three T₂ bands at 30 equations each, 16 cells for the first high A₁ product, 16 and four for the formal B₁,D₁ products, and 30 for the fixed Z equations. This leaves 372 cells before root-level constraints or additional dependencies. Early F₁,H₁ and both root binary compressions are below the exterior. The largest whole projection asks for 330 cells. The two single-sign projections ask separately for 227.5 cells' worth of scalars. These counts show compatibility with this **dimension budget**, and do not imply that these coordinates project fully. In particular the root observations and T₂ equations on later bands must still be accounted for on the one shared tape. A full projected-coordinate proof for the early stages is not obtained here.
