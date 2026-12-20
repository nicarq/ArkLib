# At most fifteen independent slots on each row of a local pair

Fix the honest inputs and a block from 23 through 28. Use the [observation path](../lateone/paths.md#the-path) for two product rows i and j. Suppose
$$
                 B_{j,s}-\lambda B_{i,s}\in M_s=L_{ij,s}\cap X^*
$$
on a large sign s, for a nonzero scalar monomial $\lambda$, with $X^*$ the dual on the 256 columns. On the T0 sign being counted let r be the rank of all labels meeting these rows. Require $a=\dim M_s\le r$. In particular choose the same sign for the relation and the counted rank. If the relation holds on both signs the conclusion holds for either rank separately.

Outside the exceptions below, an independent set of T0 labels occupies at most **15 slots in each row**. If any internal vertex of the path is zero, variable slots can occur only in the first two and last two columns of either row, even among labels outside this independent set. An internal vertex excludes the two end vertices of the path.

The argument needs a single fixed monomial per trial. Known entries before the T0 region give zero observation vectors. The path tests hold on the original tape, without conditioning on a choice made from its values.

## A rank constraint on every interval

Each vertex is a label in one row. Adjacent vertices in opposite rows share an edge consisting of the columns where their slots overlap. For a connected vertex interval J, write $C(J)$ for the union of edges internal to J and $r(J)$ for the rank of its labels. Then
$$
       \dim(M_s|_{C(J)})\le r(J).
$$
Indeed, hold all opposite T0 components and the labels in J. The monomial difference is now known on $C(J)$. Restrict $M_s$ to these values, discarding the case if the affine restriction is empty. Walk to either end and then the other, exposing one vertex at a time. Each new rank must project onto the whole connecting edge by [one-sign projection](../deficient/one_sign.md). Otherwise an equation on that edge has a known right side and a nonzero linear combination of distinct slots of the new independent label. It costs at most $2^{-137}$. Thus the remaining dimension must be at least $r-r(J)$. The bound follows from $a\le r$. This is the [sequential argument](../lateone/sequential.md) with an initial interval.

Call an interval tight if the dimensions in the display agree. A single zero vertex is tight. Enlarging a tight interval by one vertex preserves tightness. If there is no rank gain, use monotonicity and the display. If there is a gain, the whole connecting edge must be covered in the remaining space. Its width must then be one.

A tight starting interval exists even if all internal vertices are nonzero. Use the internal edge of length $11-d$, where $d=\min(3(i-j)\bmod11,3(j-i)\bmod11)$. Such an edge exists away from the ends. The two labels are proportional on the counted sign by the [two-label start](../lateone/sequential.md), since its width exceeds two. Its restricted dimension is therefore at most one.

To exclude dimension zero, index the slots of a label from zero to ten. Slots 0, 3 and 7 have no top digit. The full long edge aligns slots $x=d,\ldots,10$ against $x-d$ in one orientation. For every d from one through five there is an aligned pair in which just one slot contains a top digit. The no-top slot uses eight planes in one native group. At most 256 field inputs realize any prescribed eight digits here. Indeed the translated interval embeds in an interval of length $2^{32}=4\cdot8^{10}$ containing four complete cycles of the lower ten digits. The top slot has at most $5\cdot8^7$ choices per scalar position by [the top-plane count](../lateone/topplane.md#the-conditional-probability). Its 256 positions thus admit at most $(5\cdot8^7)^{256}$ slot values. If the difference vanishes, each prescribes a unique projected no-top slot. Projection is injective on the short slots by the same two-digit bound. On the marginal of the active no-top label this costs
$$
                    (5\cdot8^7\cdot256/q)^{256}<2^{-173}.
$$
No independence between the two labels is used. This proves tightness. Choose an internal long edge whose two vertices are internal. The two rows have many such complete edges since their cuts are eleven apart.

## A gain can enter at most two slots from an end

Start at an internal zero if there is one, or at the tight internal edge otherwise. Extend outward. Consider a rank gain into an i label. The row j at the connecting edge is held. The edge has width one and the incoming slot is 0 in the forward direction or 10 in reverse. These indices follow from entry at a genuine cut. At the very last edge an entering fragment can have just one slot, which already suffices.

If there are at least two slots of the incoming label, its next slot faces a newly entered j label. We show that the latter must give **another rank gain**. This statement rules out three or more slots of the i label, since then this second edge would have width at least two.

Suppose the j label does not add rank. The candidate space on the initial interval enlarged by both vertices, relative to the values known before entering i, now has dimension one. Its projection onto the connecting column is onto. Consequently that one difference determines the next difference by an affine map. The map is fixed by the earlier observations. Hold the whole 256-word native group giving the first slot of i, so the next difference is known as well. No other part of i has yet been held, apart from the opposite component fixed at the start.

| Direction | First slot of i | Next slot of i | Five fresh digits in the next group | New slot of j |
|---|---:|---:|---|---:|
| Forward | 0 | 1 | 0 through 4 | 0 |
| Reverse | 10 | 9 | 6 through 10 | 10 |

The two adjacent native groups of i have independent raw scalar parameters, since opposite groups differ by four. The j slot uses a single group of 256 raw scalars. Its rank k conditional on the earlier observations and the first i group is a scalar linear rank. Use the affine law at this observation alone.

* If $k\ge194$, allow every possible assignment of the five fresh planes of i. Each fixes the projected j slot, hence its digits. A prescribed eight-digit value has at most $8^3$ field preimages. Pivoting on k coordinates gives probability at most $8^{5\cdot256}(8^3/q)^{194}<2^{-621}$.
* If $k\le193$, hold that whole j group. Its rank cost leaves at least $256-k$ independent coordinates in the next i group. Now the next projected i slot is prescribed, so its five fresh digits must hit specified values. The probability is at most $(8^6/q)^{63}<2^{-881}$.

Here and in the first step, determining a projected slot determines the original small digit pairs since differences have squared norm at most $2\cdot7^2<q$. Inverting a nonzero monomial on the projected sign is sufficient. In particular the argument permits a nonzero multiplier on the incoming row in either orientation. It also covers a newly entered j label with fixed data, for which $k=0$.

All rank gains after the starting interval are thus confined to the first two and last two columns. More precisely all labels whose fragments meet columns 2 through 253 have rank at most one together. To see this, visit the interior before either terminal strip, leaving vertices wholly in an end strip until last. Without an internal zero, an independent label set then has at most eleven slots from the common rank and at most four more slots from the ends. Starting with an internal zero instead, walk in each direction from that vertex first. No nonzero vertex can be encountered before its corresponding end strip.

## Short cuts in the nine-row case

Take two distinct interior rows i and j in blocks 24 through 28, with all nine rows live. Let $o<11$ be the exterior cap from [the projection count](minimum.md). A whole T0 label entirely outside K is inactive, by [the single-label projection](../residualrank/zero.md#one-earlier-image-forces-a-projection). Hence there are internal zeros in the path. In these blocks every live interior must contain an active label.

A row with a cut of length one or two at either end must start at residue 9 or 10 of its eleven-slot label. This uses $256\equiv3\bmod11$. The two cut lengths are respectively $(2,1)$ and $(1,2)$. Both rows need such a residue. [The physical enumeration](strips.log) gives only **block 26, interiors 1 and 5**. On either side if the two-slot label is active, the one-slot label is also active and adds rank, by the adjacent-slot test. Start walking toward this end first from an internal zero.

Suppose both interiors vary on the sign of the relation. If their labels occur at just one end, both labels there must be active, so the two connecting columns consume two dimensions. Use the same argument with $M_s$ restricted to vectors supported on just these two columns. This is a fixed space since the active label pattern is fixed by the request. It must contain the entire two-column coordinate space. Both rows would lie in $L_s$, a contradiction. Therefore both ends are active. Each one-slot fragment has a ten-slot complement in its neighboring row. At least one of these complements lies wholly outside K since K is a single band. The single-label test forces $o\ge10$. Thus $o=10$ in this case.

## Replay and price

[The replay](strips.py) reconstructs all 432 ordered paths from the addresses, checks the long-edge mismatch, both directions of a unit entry, every adjacent group in the table, the two end cuts and all probability bounds. An interval is specified by its two ends among at most 50 vertices. For each interval use a deterministic completion for the rank test and try both adjacent directions. A violating projection may always use the first deficient step, determined by the input ranks and the fixed space. Also allow the initial pair test, the zero-dimensional mismatch and the supported-space version for the cut case. Fewer than $2^{18}$ choices per oriented pair, block, sign pair and monomial suffice. Neither the band nor a live mask enters the choice of the space. The combined additional charge with the early factor is below $2^{-64}$. The earlier activation, local marginal, path and character prices remain separate.
