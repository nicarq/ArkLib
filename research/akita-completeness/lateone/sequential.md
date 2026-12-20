# Exposing the pair path one vertex at a time

Use the whole, untrimmed path of `paths.md`. Its vertices carry T0 observation vectors on the chosen rank sign. Its edge widths add to 256. Write $r=r_{ij}$ and $a=\dim M_s$ as there, with a fixed proposed nonzero scalar monomial on output sign s. In the local duplicate application take $M_s=L_{ij,s}\cap X^*$ and the rank sign attaining the greater T0 rank. In particular $a\le r$. If the pair relation holds on both output signs one may instead set the rank sign equal to the tested sign and again have $a\le r$.

## A walk bound

Begin at any one vertex. Expose all opposite T0 components and the chosen vertex label. Its rank, zero or one, is free. Extend the visited interval toward either end in any order, one vertex at a time. Whenever the incoming vertex adds one to the rank on the chosen sign, charge the entire width of the edge linking it to the visited interval. The sum of all charges is at most a.

Alternatively begin with any edge whose two endpoint vectors are independent. In this case expose the opposite T0 components, charge the full edge width, then hold both its labels and continue as above. All charges including this first one must sum to at most a.

Indeed, after the labels incident to charged edges have been read, all earlier difference values on those columns are known. Restrict $M_s$ to these values. At each charging step the new projection must be onto in the resulting affine space. If the affine space is empty, the relation is impossible. If the direction projects deficiently, use a single annihilating equation translated by the held coordinates. In the first charged pair of independent labels the slots are all distinct and the equation has nonzero coefficient on some slot. At a single new vertex the known neighbor only translates the condition and the new nonzero monomial coefficient or unit coefficient gives a nonzero equation. The new label is uniform on the rank sign given the earlier observations. Apply `deficient/one_sign.md` at this observation. The direction loses the full charged width on restricting to the new coordinates. This proves the bound by induction.

The same proof permits a family of edges with independent endpoints initially, followed by growth from any visited interval. More generally, charge any as yet uncharged edges from one new independent vertex to known vertices in its span test. Its slots in those edges are distinct. Every vertex in the span of already held labels on the rank sign is known since all opposite components have been held.

## Consequences at $a\le r$

* A start at a zero vertex forces every gain to cost exactly one, and $a=r$. A start at an active vertex leaves at most one unit of total excess above one per later gain. In particular $a\ge r-1$ whenever $r>0$.
* Every edge of width at least two has equal zero status at its endpoints. Otherwise start at the zero endpoint and take that edge first. Every edge of width at least three has proportional nonzero endpoints or two zero endpoints. Otherwise use the two-label start, paying at least three for two ranks and at least one per remaining rank.
* For $d\ge2$, all internal vertices have the same zero status since every internal edge has width at least two. A zero **internal** vertex forces every internal vertex to vanish. A zero only at a path end can be separated from a nonzero internal vertex by a width-one end edge. Even then the internal rank is at most one by the walk from that zero. This exception concerns only an end vertex, never a complete label.
* If $d\ge2$ and there is no zero vertex, the rank of the internal vertices is at most two. Start at one of them, traverse the interior before either end and count at least two units for every further independent internal vector. At $d\ge3$ this internal rank is at most one by the proportionality test. Thus the total rank is at most four at $d=2$ and at most three at $d\ge3$.
* More generally, for the trimmed path in `paths.md`, start inside it and expose its vertices before the b excluded endpoints. It follows that $r\le 1+\lfloor a/d\rfloor+b$. If a zero vertex is present in the trimmed path one may omit the initial one in this inequality.

All vector and width statements are on the chosen rank sign. A nonzero root row has a unit entry, so the structural zero pattern agrees on both rank signs. When $r=0$ only the statements about zero vectors are needed.

## Selecting the equation

Path widths and vector ranks are fixed by the request. If **any** allowed walk has total charge exceeding a, select a violating walk deterministically from this data. The first deficient projection of the direction is also fixed by the data, since the direction is the kernel in $M_s$ of earlier charged coordinates. There is no union over walks, vertices or steps. Charge its one equation at the smaller observation of that step. This uses fewer choices than the allowance in `paths.md`; one may also use the same deterministic selection across the two-stage and sequential families if desired. No conditioning on the event of the monomial relation is used.

Run `python3 -B sequential.py`. The independent checks enumerate 432 physical row pairs with their actual widths. They exercise 131,072 rank and path comparisons on five-vertex examples over the three-dimensional binary space, including 217 examples with a zero at a short end and nonzero internal vertices. The check includes both orientations of single-vertex starts. A left-first walk alone can miss a transition to the right that would have raised rank.

## Short conclusion for high bands

After the first high-band scan of `twosigns.md` the two surviving signs have a common set of at least three moving interiors, with a local monomial relation on every pair. Any three indices in $1,\dots,7$ contain a pair with $d\ge3$ by the residue check in `paths.py`. Use the local space $M_s=L_{ij,s}\cap X^*$ for that pair, and the T0 sign of greater rank on the pair. Then $a\le r_{ij}$. The internal vertices are all proportional or all zero, so $r_{ij}\le3$ counting both ends.

Take a T0 basis on the sign of global rank p, prioritizing the two chosen rows. The labels meeting either of them have rank at most three on this sign as well. After their labels are held, every other row has cap $p-7$ by the single-anchor exterior argument. The remaining labels contribute eleven slots apiece except for at most seventeen omitted at the two outer cuts. This gives
$$
                       11(p-3)\le7(p-7)+17,
$$
or $4p\le1$, impossible since $p\ge8$. This short conclusion does not use the count for nonmoving interiors, a bound on p from above, or the top-plane comparison.
