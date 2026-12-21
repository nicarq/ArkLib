# Independent readings of a physical opening

## Physical coordinates

Take one of the thirty S2 blocks just before
[tracePartials](../moving/points.hpp#L104) draws its common point. Its
1,024 vertices each have 128 physical coordinates. For residue
$a\in\{0,\ldots,15\}$ use the eight entries at $a+16i$, $0\le i<8$.
`extract` stores $i=2j$ on the first side and $i=2j+1$ on the second.
These are the actual entries **after** [packing](../law/prefix.hpp#L32).
Across blocks the point remains the same.

In these coordinates $Y=X^{16}$ acts by a signed shift with $Y^8=-1$.
Multiplication by $T=Y+Y^{-1}$ sends the odd side through `left` to the
even side and the even through `right` to the odd side. The four
directions `direction x k` are exactly
$1,T,T^2-2,T^3-3T$ applied to $x$. See the
[physical formula](../pointcost/projected_slots.md#compress-the-four-field-directions-without-losing-information).
The field is $F=\mathbb F_{4294967197}$, where two is nonsquare.
`Goal` allows any field with that property and every possible physical
slice. This includes every fixed request, reached prefix and block.

## Frequency test

`space` is the row span of the four directions applied to all
differences from vertex zero. A physical column is `Active` when it is
nonzero somewhere on that span. A fixed column keeps its exact scalar
value from vertex zero. `Free` asks whether the active columns in a
specified part have full column rank. Equivalently, every assignment
of values to those columns occurs in the projection of the row span.
This assignment is a test of linear algebra. The actual multilinear
opening need only pass the [Fourier test](../excess/argument.md).

## Equal parts

`Split W k` means a partition of all eight positions into at most $k$
equal parts, each free on its active positions. Constant positions count
towards part size. The baseline target is `Goal 4`. Smaller positive
integers give stronger guarantees. A split may depend on the vertices
and is chosen before the point is drawn.

This comparison affects the estimate of the original response cost
only. It leaves [the selected schedule](../refs/schedule-catalog.tsv#L94),
the point, the sampler and all retry caps intact.
