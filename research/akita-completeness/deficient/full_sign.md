# Full interior rank on either component suffices

Continue `interior_projection.md`. A missed comparison at zero remaining rank with eight or nine live rows must have **both** interior ranks below the number h of live interiors. The endpoint ranks are arbitrary. A complete sign of interior rows suffices even if the other has no interior rank at all.

Suppose the first sign has rank h. Each interior j can vary on this sign while all other interiors are held fixed. Consider a potential pullback equation on the interior coordinates of one big sign. The following arguments exclude all equations involving j, in the sense of the fixed-character comparison in `cube_forward.md`.

* If j also varies on the other sign, use any half of j on which the equation has a nonzero coefficient. Its sibling is one group and all other interiors the second. The half is free given either group.
* Suppose j does not vary on the other sign. After all other interiors are held, the two halves of j have the form $(x,\sigma x+b)$ with x uniform and $\sigma^2=-1$. Apply `monomial_graph.md` to the two sibling halves. They occupy disjoint slots and the proof only uses the indicated affine form, an independent uniform input and an offset uniform on one chosen slot under a smaller observation. Here b is a fixed nonzero scalar multiple of the globally held component of j. For an ordinary live row, that component is uniform when holding only the T0 images meeting j, outside the local surjectivity exception of `shifts/argument.md`. This is the required smaller observation. The sign, slot, and row choices cost at most $2\cdot8\cdot7$ in the offset calculation, within the slack of its earlier monomial union.
* A nonordinary live row has just one variable slot and no nonzero fixed entry. For such a row in the second case use only its first half. This half is free given all other interiors. The half contribution can be counted on a projection that omits its sibling.

Let s count the rows in this last case. On each big sign the projection of W onto both halves of the ordinary or two-sign rows and just the first half of each exceptional row must therefore be onto. A deficiency gives an equation with a nonzero coefficient on one of the retained positions, exactly as above. When $s=0$ use `interior_projection.md` directly.

For positive s this forces projection rank $8h-4s$ on each sign. The second sign's interior rank is at most $h-s$. As in `interior_projection.md` add the $4U$-dimensional endpoint subspace and the dimension off K, and subtract the rank increment bounded by $h-s+U$. This gives
$$
               p\ge 7h-3s+o .
$$
The independent T0 labels have at most one position in each of the s exceptional rows. The other rows still have cap $H=4(2n-e)+o$. Hence
$$
 11(7h-3s+o)\le(n-s)H+s+m .
$$

Run `python3 full_sign.py`. The script checks every eligible set of single-slot fragments using the exact slot positions. The last inequality alone excludes eight live rows. At nine rows it leaves 252 choices of window, marked rows, band and o. The same independent-label packing as in `interior_projection.md`, taking the single-slot rows first with cap one, excludes them all. No new rank test is needed. The first-half and sibling terms use the same two-group and monomial error estimates.
