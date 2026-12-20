# Zero remaining rank is covered

For a fixed admitted input and ordinary query in the [shared-tape experiment](../reverse/README.md#tests-before-observing-the-target), consider the 36 test positions in blocks 23–28. Once the local T0 labels and active setup entries are held, the T1 product directions may all disappear. **No rank-zero profile needs an additional miss price** beyond the [comparison and exception charges](../interiors/price.md). This includes the cases with six to nine live products. An observation can have rank zero. The result gives a different comparison in that case, using the law *before* the last observation.

Let a be the larger of the two earlier interior ranks modulo the T0 observations. For each large sign s let $P_s$ be the span of those observations and the product rows. Let $W_s$ be its subspace supported on the target K. Let m be the greatest size of a set of interiors whose coordinates project fully from $W_s$ on both signs.

| Reduction | What a missed comparison would require |
|---|---|
| [Earlier ranks](../deficient/README.md) | Eight or nine live rows and at least three dependencies among the interiors on each sign |
| [Projected sets](groups.md) and [minimum projection](minimum.md) | Nine live rows, $2\le a\le4$ and $a\le m\le\min(5,a+2)$ |
| [Local pairs](strips.md) and [the opposite rank](equal.md) | $m>a$ |
| [Fixed rows](singleton.md), [exterior segments](larger.md) and [endpoint extensions](edge.md) | Neither $(2,4)$, $(3,5)$ nor $(2,3)$ |
| [The last five- and four-row projections](successor.md) | Neither $(3,4)$ nor $(4,5)$ |

The last step leaves 29 records before the comparison arguments. On all of them the [layout test](successor.log) excludes every relevant local duplicate in 885 pair checks. In nineteen records a common coloop is forced. In eight, at most one interior has the ordinary slot bound. The other two have three common coloops. The endpoint tests exclude all three groups.

From this directory run `bash check.sh` with Python 3 and C++17. The script also checks the [transfer matrices](graph_check.log), [reverse counts](reverse_controls.log), [support geometries](support_control.log) and [path widths](strips.log) independently. The [earlier tests](../deficient/README.md) and [path estimates](../lateone/sequential.md) have separate replays. The logical reductions are written proofs with finite checks. The 73,231-byte schedule is unchanged.
