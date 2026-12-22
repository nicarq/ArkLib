# Sixteen classes of the logical response

Use one of the [extended comparisons](../residues/translation.md) of a response image at fixed admitted root M, ordinary query and setup-independent early data. For blocks 6–9 apply the [ordinary comparison](common.md) first. Fix any nonconstant character, and work on a first-list fiber as in [the grouped comparison](../grouped/rows.md#which-observations-matter). Let $\delta$ denote the rank deficit on just the 128 native products of this block. The first list fixes the linear parts of all subsequent measurements before any L1 masks are drawn.

The eight-class calculation of [the local shifts](../localsteps/rows.md) remains available with the [improved digit gain](digits.md). A separate calculation uses sixteen classes. This section specifies every change in that second calculation.

## Splitting a class in two

All the group and layer origins, the offsets between paired halves of a logical word, the suffix starts and the actual L1 mask strides are multiples of sixteen. The shortest-width ordinary output has 64 entries. In the [suffix layout](../residues/ledger.py) each high part still occupies a whole width with a zero final word. Thus each residue of the response modulo sixteen uses only the native words and second-list readings of that residue, besides the first list and fixed inputs. The 44 native rows, J complete slots, $h_i$ complete groups and second-list totals are unchanged. The costs are

| b | First list | Second list | d, both | a, first and one class of second |
|---|---:|---:|---:|---:|
| 6 | 0 | 2047 | 2047 | 128 |
| 7 | 0 | 255 | 255 | 16 |
| 8 | 256 | 382 | 638 | 280 |
| 9 | 512 | 126 | 638 | 520 |
| Other responses | 0 | 0 | 0 | 0 |

Here $a$ bounds the costs of preserving those entries. In block 8 the second list has widths 127,127,128. In block 9 it has two of 63.

For residue r let $V_r$ be the dual span of the observations of those positions on **all** 128 products. Keep the [last-coefficient conventions](../residues/shifts.md) for V, the 64-address target space Z and the packed source spaces $W_r$. Then $V_r=X^{-r}V_0$, $X^{16}V_0=V_0$ and $\dim V_0\le16384$. Put $z=\dim(V_0\cap Z)$. The sum of the sixteen intersections lands in Z and has kernel dimension at most the native deficiency $1024\delta$, by lifting each to disjoint input observations. The ten targets have disjoint supports. At target j, ordered by decreasing z and then by address,
$$
 z\le\min(8192+64\delta,\lfloor16384/j\rfloor).
$$

Use the filters $h_r=X^r(1+(r+1)X^{16})$ for $0\le r<4$ and $h_r=X^r$ otherwise. At width 128 the columns $h_{i\bmod16}P(e_i)$ of [the actual packing P](../../law/prefix.hpp#L32) have determinant 18475776 over F. After projecting to the two factors $X^{64}=\sigma$ the first 64 columns have determinants 1594826163 and 2700141034, and column $i+64$ is $\sigma$ times column i. [The filter calculation](lane_rates.py) checks both identities. Thus on a fixed residue the projected logical dimension per small entry is eight when both factors are active and four on a single factor.

As in [the big shifts](../residues/shifts.md#the-actual-big-shifts), combine the maps $w_r\mapsto h_rw_r$ on one big address. With both factors active use chunks of 128 and $Y=X^{128}$. With one active use the two copies separated by $X^{64}$, chunks of 64 and $Y=X^{64}$. In the latter case the common factor $1-\sigma Y$ is a unit and the even and odd chunks give the two copies. The resulting matrix is square. Only the first nineteen rows can contain Y, to degree at most one. The specialization at $Y=-1$ or $Y=\sigma$ respectively has nonzero determinant by the small calculation and the invertible active multiplier. Hence the polynomial determinant is nonzero of degree at most nineteen. The irreducible factors of $Y^{16}+1$ and $Y^{32}+1$ have degree eight and sixteen respectively. Each factor of degree k contributes at most k times its multiplicity in the determinant to the scalar kernel, by elimination over the localization at that factor. The combined loss is thus at most **sixteen** per address in either calculation.

Apply the map to the intersections $V_r\cap W_r$ in all 64 addresses. Each image lies in $V_0\cap Z$. With $\ell=1$ on both active components, $\ell=2$ on a single active one, the mean obstruction dimension is at most $(z+1024)/(16\ell)$. The [complete triple requirement](../residues/translation.md#translating-one-source-class) has ambient dimension $128J/\ell$ before preserving the lists and native observations. Use the lower bound on the mean rank of translations
$$
 g=128J/\ell-a-\lfloor(z+1024)/(16\ell)\rfloor .
$$
The floor here requires a divisibility check. The space $V_0\cap Z$ is invariant under $X^{16}$, so its actual z is a multiple of 64 since the two factors of $Y^{128}+1$ have degree 64. Indeed q has order 64 modulo 256. Thus $(z+1024)/(16\ell)$ for the actual z is integral. Substituting the displayed upper bound and flooring remains conservative. The same integrality applies to the eight-class obstruction used in [group_ranks.py](../grouped/group_ranks.py), by the factors of degree 128 there.

## Lifts and losses

Use the same paired masks before translating on r. On r the signed phase reads only the selected native rows by recomposition. On each other class it is affine on a fiber of that class's observations. There are now fifteen other classes. Choose eight possibilities with equal weights. Condition on all fifteen, or preserve groups of sizes $(j,15-j)$ for $1\le j\le7$, using a uniform partition in each case. Preserve each group twice in the four differences, with directions on r in the intersection of both projected images. This gives the same double cancellation for every other class as in [the four differences](../localsteps/rows.md).

With the [rank increments](../grouped/rows.md#directions-and-their-cost) $d_j$ the sum of the eight mean codimensions is at most
$$
 d_0+\sum_{j=1}^7(d_j+d_{15-j})
 \le\sum_{j=0}^{15}d_j\le1024\delta+d.
$$
This uses the random order of all sixteen classes and simply adds the two possible losses for each intersection. Use mean codimensions on each subset of rows and the same monotone selection cost. In the row estimate the full groups now cost $\kappa=16$ per group on both active components or $\kappa=10$ on one. In the single-component argument the shift by 64 can move only four offsets of the residue out of their original 256-chunk. Thus the [disjoint shift estimate](../residues/translation.md#counting-independent-adjacent-differences) gives $(16+4)/2=10$.

Keep the [full cost of pivot words](../localsteps/rows.md#the-powers-on-individual-rows) at ten equations per word. For the four-shift choice put $L_4=.540\min(1,n/16)$. Keep $L_2$ and $L_3$ unchanged. Use the same price selection separately at $(8,3),(8,4),(16,4)$ with shares $7/16,1/4,1/8$ respectively. Each selection is on a fixed first-list fiber before choosing either tuple of masks. Each bound is uniform on those fibers. No agreement of the selected mask subsets, good residue classes or shifts between comparisons is needed.

At $\delta=38$ in block 8 the sixteen-class calculation on both components gives $g=1680$ at the first target. With $\min h_i=14$ the prices use 1456 and exponent 29. Their sum is 49773 against cost at most $99387/2$. [SixteenLanes](../pool/modules/SixteenLanes.lean) checks the sum of codimensions and this selection after scaling. At the third target of block 9 the eight-class fourth differences instead give 71 bits. [The log](lane_rates.log) reports both.

## Combining different target orders

For each of the three comparisons give a target tier 201 for the direct test (at least 143 bits on both components and 14 on one). Otherwise give it its two-component exponent capped at 143 for a split. These labels encode which prices are available. For each physical target take the highest available tier. Sort these ten maxima from lowest to highest. The jth entry is at least the maximum of the three separate jth entries, since for every threshold the set below it is contained in each of the three separate sets below it. [The code](lane_rates.py) checks that the separate lists are nondecreasing. This comparison of sorted entries avoids assuming that the z orderings for eight and sixteen classes coincide. The order may be fixed from M alone, using just the three analytic guarantees with the actual ranks and z orderings.
