# High products through each earlier exterior row

Use the X₃ row order 6,7,8,9 and preserve X₂, the L2 response and opening, the first 256 big setup positions and all four low T₂ bands. At each step keep all earlier X₃ rows. The following are **separate projections** on this history. They do not require that future rows or other high products in the same row be independent. For any repeated nonzero native block use the actual high-band correction in [high68.md](high68.md) and the intrinsic tests there for rows 6,7,8 of X₂, admitting the replacements of [sparse68.md](sparse68.md), [broad8.md](broad8.md) and [inactive6.md](inactive6.md). Also use the two fixed F tests below for row 9. Outside joint mass below 2⁻¹⁵⁹ the following sets then project freely.

| X₃ row | X₂ rows, all bands 4 through 9 | local T₂ offsets v |
|---|---|---|
| 6 | 0,1,2 | 34–39, 44–49, 54–59 |
| 7 | 6,7,8 | 30–35, 40–45, 50–55 |
| 8 | 14,15 | 46–51, 56–61 |
| 9 | 17,18 | 12–17, 22–27 |

Here the index is 64r−414+v for X₃ row r. This is before B₂. The first line is unconditional on a repeated block by [firstthree.md](firstthree.md). The second uses the three intrinsic increments of high68.md, which hold through all other high rows below 23. No price for rows 23 or higher is needed since they are not retained here. The third and fourth lines are proved below. In the fourth line one may choose a different set of up to seven rows among 16 through 22 with the corresponding tests. If X₂ rows 16 through 22 all vanish, X₃ row 9 vanishes identically and no fresh product is asserted in that row. See [tenhigh.py](tenhigh.py).

Under the weak lift or [damaged.md](damaged.md), instead use [outerbands.md](outerbands.md) for the first three lines. The fourth line uses its own weaker-lift proof below for any chosen set of at most three rows. This permits the displayed example without a repeated-block assumption, at total joint cost below 2⁻¹⁷⁴. The rank conditions themselves are not priced for arbitrary inputs.

## Two opening rows on repeated blocks

Add X₂ row 15 through rows 0 through 9 using [opening15.md](opening15.md). Next add row 14 using the openings of X₁ rows 78 through 88, hence offsets [448,800). On this interval row 15 uses only F readings. Thus the predecessor span of dimension at most eleven on either sign is fixed before the L1 point, even though earlier openings elsewhere need not be. The eleven chosen openings are again distinct phases. The convolution and high-point reconstruction proof of opening15.md applies verbatim to this interval, with at most q¹⁰ possibilities for the embedded residue weight vector after its coordinate sum is prescribed. The second step costs at most

    18 q¹⁰/Q⁴ + 24/Q² + 2⁻³⁷⁶ < 2⁻¹⁸⁷,   Q=q⁴.

Both intrinsic increments together cost less than 2⁻¹⁸⁶. Correcting actual setup changes on the high bands as in high68.md now gives the desired third line. Earlier X₃ rows use at most products of X₂ rows 0 through 9.

## The tests for raw rows

Choose the desired distinct X₂ rows among 16 through 22 in a fixed order. At each added row s choose one j among

    0,64,192,320,448,576,704,832,960.

The 64 cells [j,j+64) come from the first or second half of a single T₁ reading F[a] with

    a = floor((1024s+j−15808)/128).

The earlier selected row u uses F[a+8(u−s)] on those cells. Include u=15 in this list of peers only if j≥448. All tests are on the fixed multipliers before setup. Different lines and signs may be chosen for each added row.

* For a repeated block require F[a] to increase rank on one big sign over the peers and the common t and W of high68.md, using setup positions beyond 31. These are big-ring equations. For instance if a native entry beyond 1407 is nonzero, the last two maps can always be corrected beyond the F range, so the test reduces to that on F on [32,256).
* For the weak or damaged lift require just the rank increment on one big sign through the peers on [32,256). Up to three rows may be chosen. For rows 17 then 18 at j=0 this uses F[12] nonzero and F[20] independent through F[12] on a sign. A nonzero short multiplier at one position of this interval suffices for the first test.

## Pricing the increments

The 64 cells specify all 1024 field words of the corresponding half by unpacking and recomposition. One freely variable big sign projects bijectively to either half because its two coefficient halves differ by a fixed nonzero scalar. Do the following counts on earlier marginals before imposing any direction or rank success.

For a repeated block hold t,W, the first 32 big positions, the peers and the L1 point. The selected 64 cells in the opening part of row 15, if used, do not see the opening of X₁ row 109. All earlier X₂ multipliers on the cells are fixed for a prospective L1 tuple, except possibly for the root quotient in response row 6. The tested responses use at most two big slots touched by this quotient. List their entire 2048 radix-eight letters each. The array on a small sign in a span of dimension at most 22 has at most 22 determining cells each costing 512 bits. For that sign and one tuple the bound is thus

    2^(22·512+2·2048·3) / q^1024.

There is no need to condition the F increment on the upper quotient. The union over both signs, all seven steps and 4096 tuples costs below 2⁻⁹⁰⁰⁰. The actual high directions then give the intrinsic image through all X₂ rows below 16 and earlier selected rows. These contain every earlier X₃ input to be retained.

For the other lifts keep all root readings and the first 32 big positions on the good affine leaves of damaged.md. Apply the same fixed peer condition. Directions on [32,256) preserving formal D₀ lift through all these observations. The price of imposing that map is at most 511 scalar equations. Thus the half product has conditional scalar rank at least 1024−511=513. This time no quotient list is needed. The L1 selection depends only on data already retained.

On an actual high band use only the 64 selected ordinary setup positions and one pure small sign. Preserve formal D₀ directly on them and lift through the exterior. Each width-256 setup polynomial is divisible by the opposite degree-64 factor, so the formal changes cost at most 511−64=447 scalar equations. A nonzero functional on the target sign vanishing through the other products and these equations puts the projected array in a sum of the predecessor span over the sign field and a scalar space of dimension at most 447. Indeed invert multiplication paired with the nonzero functional. There are at most 18 predecessors. Choose at most 18 determining cells for their span. After fixing these, every remaining affine slice has scalar dimension at most 447 by injectivity of that projection on the span. Each determining prime-field coefficient has at most 31² choices, since packed coefficients have at most 31 values and project in pairs. This gives the sign test

    2^(18·512+10·447+2048) / q^513,

including all target functionals. The other sign is unaffected by the actual directions. Both signs, six bands, three additions and the exterior charge cost below 2⁻⁶⁷⁰. The prices use the projected rank of the F half before its value is seen, even though all X₂ is held for the actual T₂ variations.
