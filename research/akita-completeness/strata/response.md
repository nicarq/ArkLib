# Using the original response price

Apply [the carried high-digit estimate](../carriedcost/README.md#required-comparisons) with the original general-support constants. Here we verify its inputs. The two versions use different sets of T1 rows from [the product comparison](products.md). The [39 image groups](images.md) and all the original cell prices stay the same.

## A projection for each moment

At physical column j use $v_d=171(j-d)\bmod512$, for $d=0,1,2$. Each chosen block b reads the two channels $c=v_d,v_d+512$. Their addresses obey
$$
              1024b+c-15808=128r+t,\qquad 0\le t<128 .
$$
They use half $2\lfloor t/16\rfloor+(t\bmod2)$ of T1 product r, a set of 128 native words. The full rule takes every b from 16 through 28. For split remove 23 and also remove 22 when any $v_d\ge448$. This omits every use of rows 60 through 65 in the new cells.

Count the pure rows from 66 through 108 by their residue modulo eleven even in the fresh suffix. This identifies at least all the actual repeated products. On one plane the r indices progress by four. The 43 possible pure row indices have span 42, so no two of the selected indices can differ by a positive multiple of both eleven and four. The other products used in this plane are all distinct too. Between low and middle planes the channel differences are odd. Their half indices have opposite parity. Thus all $4n$ low and middle cells use disjoint word sets in one comparison, and the $2n$ high cells do so in another. Here n counts the chosen blocks. [The placement calculation](layout.py) checks all thirteen blocks in all 512 columns. The [split count](../repeatcost/cover.py) has 192 columns with eleven blocks and 320 with twelve.

Take the stated projections on the raw fibers after X and the independent early coins. Every used product has the required joint uniform projection by [the rank argument](products.md#from-rank-to-products). Both comparisons use the original $201/200$ digit-grid factor including selection. The proof makes no independence assumption between these two comparisons or between either one and the discarded cells.

## The earlier low and middle cells

In one fixed column of $S_1$, the 44 entries of the T0 portion use each slot number $u=0,\ldots,10$ four times. Average the L1 signs and supports at fixed X first, dropping the pass on the nonnegative extended moment. Bound the other mask factors by one. Each remaining slot involves at most 512 distinct native words. Enlarge the union of the used pairs of prototype and native word to the centered 32-bit grid. Its cost including selection is at most
$$
                 (251/250)(2^{32}/q)^{44\cdot512}<201/200 .
$$

For each u distribute its four occurrences one per batch into four batches. Within one batch the **digit addresses** at different u are disjoint, even for the same prototype. Lower digits and top parity are independent on the enlarged grid. In the signed case each u has the same sign on all its occurrences, since their indices differ by 256. Use the [mixed-sign residue bijection](../repeatcost/response.md#using-signs-without-duplicating-a-word) for those signs. The top digit is used only for parity here.

For nonnegative mask factors $f_{i,u}$, after taking moduli and the same top-plane deletions as in [the earlier calculation](../earlierenergy/earlier.md#the-repeated-t0-image), Hölder gives
$$
       \mathbb E\prod_{i=1}^4\prod_u f_{i,u}
          \le\prod_{i=1}^4\left(\prod_u\mathbb E f_{i,u}^4\right)^{1/4}.
$$
Within a single u use the original read-count inequality for shifts that can share digits. The fourth power is precisely the multiplicity in [the equal-row calculation](../carriedcost/repeated.md#the-earlier-l1-low-and-middle-cells). Its bound on an occurrence depends on u and the tested character, independent of the prototype index. Taking the four fourth roots gives the same bound. In particular the carried-middle factor is at most $F_2(k)^{1180/(r_*m)}$ in that proof's notation. The low nonparity bound is $(3/5)^{98\cdot11/2}$ and the parity bound is $(2^{-91})^{11}$. This handles both exact repetition and overlaps between different batches.

Keep the 110-slot estimate for the old L1 high cells. Every row 65 through 109 has at least one complete T0 label. Use its own marginal for each dense E1 estimate before fixing the shared fresh point. A T1 cell from a discarded row through 108 has a fixed multiplier given X and the independent earlier coins. By tail repair a nonzero row gives a uniform product and a zero row contributes zero. The [other caps and new-set estimates](../fullcost/estimates.md#openings-t1-and-the-suffix) are unchanged.

## The three kinds of openings

For blocks 0 through 11 the [top-free test](../pointcost/projected_slots.md) applies since every root row is active. For blocks 12 and 13 use the [two early E1 witnesses](tables.md#the-first-two-e1-blocks). For block 14 subtract the same Boolean evaluation of row 64 from each row 66 through 76 at position zero. Row 64 is known from the input and query. The other eleven rows use all eleven slot numbers exactly once.

The resulting matrix has entries from digit addresses $2048u+16j+\ell$ with $0\le u<11$, $0\le\ell<16$ and $0\le j<128$, up to fixed offsets. At fixed j there are 176 distinct digit addresses and at most 176 underlying words. The native plane number modulo eleven is $(8u+\lfloor j/16\rfloor)\bmod11$. Thus just 16 entries use top digits. Enlarge all affected words of the target column to the grid with ten independent lower digits and one five-value top. The signed version uses [injectivity on the full mixed digit array](../repeatcost/response.md#the-openings). Fix all remaining digits, including any other digits of those same words. None of the 176 target digits occurs in a different column.

The span of the other 127 columns has codimension at least 49. At least 33 pivot constraints are on lower digits. The union bound on a failed rank is at most
$$
       128(5\cdot8^{10}/q)^{176}5^{-16}8^{-33}<2^{-72},
$$
within the [original opening allowance](../fullcost/inputs.md#opening-moments). On full rank use that same degree-twelve point bound. This calculation uses one common E1 point.

For blocks 15 through 29 use a whole T1 half of a certified nonzero row. One may take the first half of row 0 in block 15 and of row 66 in block 23. In the other blocks take the second half of row $8b-124$. In particular the final one uses row 108, whether fresh or a template. Apply [the affine half test](../shifts/argument.md).

These estimates fit the original selected allowances. The price already covers structural zero groups and the uniform half-zero omission as in [the image reserve](../repairclass/README.md#the-same-300-outputs). The [exception calculation](../fullcost/placements.py) and $427\cdot10^{-12}$ total allowance in [the carried calculation](../carriedcost/README.md) therefore apply without change. Using the two general lines of [the verified table](../carriedcost/verify.log) gives the [stated bounds](README.md), including the pass, pooled price, actual image multiplier and first-passing transfer.
