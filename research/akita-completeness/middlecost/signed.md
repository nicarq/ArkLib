# Thirteen blocks for the low and carried middle cells

Use [the middle comparison](middle.md) with one group and thirteen selected blocks per channel. The ordinary query is zero. Fix the 60 columns $c_r=43r+1$ for $0\le r<60$. In each of these columns put $\sigma_i=1$ at row i when $(i^3+i)\bmod1031<516$, and $-1$ otherwise. All other entries vanish. The nonzero entries are signed unit digits in separate radix-128 groups. The [four-shift example](openings.md) will keep these signs and change the active polynomials.

The following fees remove both low cells, both carried middle cells and any opening satisfying the realized projection test. An opening that fails the test stays in the price. On a column without an opening or with its opening removed, the reduced price is at most $0.6 W_j$ whenever the actual high pair is at most the stated guard.

| High guard | Credit share | Fee in ppb |
|---:|---:|---:|
| 600 | .8 | 39 |
| 800 | .8 | 1,243 |
| 900 | .8 | 9,117 |
| 1000 | .9 | 14,847 |
| 1100 | 1 | 32,559 |

Add each fee to the expectation of the corresponding remaining pooled price as in [the comparison](middle.md#original-credit-and-price). The high guard can fail. Each fee bounds only the cost of reducing that price.

## A single fiber for T1 rows 0 through 108

Every T0 image is $\sigma_i X$ for one uniform image X. Column 2538 repairs the first 256 setup entries as in [the constant-row case](middle.md#a-rank-one-input-with-twelve-selected-blocks-per-channel). On an L0 pass outside the zero-response exception, the early pivot argument uses starting positions $6+2r$. No row through 59 uses a column above 129. The zero query sees only active column 1 among positions 0 through 4. By [the partial evaluation](../moving/points.hpp) the E0 partial in each row is $128\sigma_i$ at scalar zero with all other scalars zero. The nonzero radix-eight digit is $2\sigma_i$ in plane two.

Take S1 rows 60 through 108 on columns 130 through 255. Vary the first 256 words of X. For each word take the common refinement of the two partitions for X and $-X$. At most $2(\lceil q_f/8\rceil+2)$ pieces suffice. Within one product of pieces the varying polynomial of degree below 256 has slopes $\sigma_i$ on slot zero of image i and zero elsewhere. The first five rows are constant E0 rows and the last 44 have these slopes. The E0 part of S1 row 65 ends before the chosen columns.

Form the 49-row matrix using the constant E0 entries and the slopes in rows 65 through 108. Partition the retained columns by residue modulo eleven. In each residue each nonzero E0 row consists of integers times a common monomial $Y^{256t}$ within that row and residue. Indeed $11i+2$ is the plane index before grouping by eight. Advancing the column by eleven advances i by eight without changing $t=(11i+2)\bmod 8$. The slopes are scalars. Each of the eleven restrictions, after omitting its zero rows and dividing by these nonzero monomials, has full row rank over the prime field. The ranks are $8,7,8,8,7,8,8,7,8,8,7$. [The minor calculation](full_layout.py) certifies integer determinants of absolute value 64, 128 or 192. [The second check](full_control.py) regenerates the slots by forward placement and uses modular elimination independently.

Every row occurs in at least one restriction, hence the whole slope matrix has full row rank in both CRT factors. A full minor gives a degree-44 determinant in the varying field element with nonzero leading coefficient. This uses only columns above 129, so the early triangular minor remains available. The raw exception for the lower 49 rows is at most
$$
 88\left(\frac{2(\lceil q_f/8\rceil+2)}{q_f}\right)^{256}.
$$
Together with the early exception and the first-pass factor this costs less than $2^{-100}$. We count the rank exception before fixing the image. The 109 uniform products then use the repair fiber with that image fixed.

On blocks 16 through 28 every selected input lies in T1 rows 0 through 108. At each target column the 52 selected low and middle channel cells read disjoint native halves. In fact the [layout check](full_layout.py) verifies 78 distinct triples of row, half and digit index when including the two high channels. For the low and middle calculation the halves themselves are disjoint, as the two planes have opposite parities in the half index. Thus take $h=1$ in [the moment calculation](middle.md#paying-a-mixed-fourier-term-on-the-reached-law), replacing the power twelve in the rotation estimate by thirteen. The common density bound allows 56 cells. [The charge calculation](full_bounds.py) evaluates this variant in exact arithmetic. Apply the binary cap 224 before averaging the shared point.
