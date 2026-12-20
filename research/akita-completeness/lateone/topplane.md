# A top digit test for local monomial pairs

Continue the high-band case of `twosigns.md`. Here the signs each have one surviving direction, moving at least three interiors, and the earlier interior ranks are one. Write p for the larger T0 rank and $Q_s=\dim(P_s|_{K^c})$ for the exterior dimension on sign s. The top digit test gives
$$
                   p\ge14,\qquad Q_s>p-12
$$
on each sign. Together with the earlier upper bound this leaves the following numerical possibilities, without any assertion that they occur.

| Exterior requirement on at least one sign | Number of common moving interiors | Remaining p |
|---|---:|---|
| $Q_s\le p-7$ | 3 | 14 through 23 |
| | 4 or 5 | 14 through 24 |
| | 6 | 14 through 34 |
| | 7 | 14 through 36 |
| $Q_s\le p-10$ | 6 | 21, 22, 24 |
| | 7 | 21 through 26, 32, 33, 35 |
| $Q_s\le p-11$ | 7 | 22, 23, 25, 26 |

The first condition always holds here. If either endpoint increment before K is positive then $U=1$ and $Q_s\le p-10$ on both signs. If the increments differ then one sign satisfies $Q_s\le p-11$. All comparisons remain on the original law before selection.

## Offset from fixed columns

Fix distinct moving interiors i,j in blocks 24 through 28. On a chosen sign s we have
$$
          B_{j,s}-cX^k B_{i,s}\in M_s=L_s\cap X^*,
$$
where $X^*$ is the dual supported on the 256 low columns. This follows from the whole monomial relation in `twosigns.md`. We can also use the opposite orientation with the inverse monomial. Since the target is high, $a=\dim M_s\le Q_s-1$.

Choose a set of a pivot columns determining every vector of $M_s$. The space and columns are fixed by the request. Hold the whole T0 labels of both rows meeting those columns. This is at most $2a$ observations. At a fixed monomial the proposed difference on the pivots determines the entire offset. In particular the offset on every other column is known, regardless of whether the proposed relation holds.

A slot here is one big ring polynomial consisting of eight consecutive planes of 256 scalar digits of a T0 image. Call a column usable from i to j if its j slot contains a digit plane of index ten and its i slot has no such plane. The index is within the eleven balanced base-eight planes of a native group. Outside the exception below, the T0 label of i at every such column belongs to the span of the held observations **on both T0 signs**.

## The conditional probability

Let $q=2^{32}-99$ be the scalar field order. The digits from `law/prefix.hpp` are obtained by writing the centered scalar plus $4(8^{11}-1)/7$ in ordinary base eight and subtracting four from every digit. The translated interval starts with top digit 2 and ends with top digit 6, so the top balanced digit has at most five values. Every lower digit has at most eight values.

Suppose the i label at a usable column gains a T0 rank on either sign after the pivots. Its selected T0 component is uniform there, even when its other component is held. Its 2,048 scalar inputs, arranged as 1,024 opposite pairs, have one independent uniform parameter in each pair. Either scalar is an affine bijection of the parameter. In plane order the opposite native groups have group indices differing by four and the same position within a group.

Project a slot to sign s. Its 1,024 coefficients are sums $x+\eta y$ of corresponding digits four planes apart, where $\eta^2=-1$. This pairing identifies the digit pair since differences have squared norm at most $2\cdot7^2<q$. On the j side the 256 projected positions involving the top plane each admit at most $5\cdot8=40$ values.

At the prescribed offset and monomial each of those 256 conditions leaves at most 40 possible **input** digit pairs from the i slot. Indeed multiplication by a scalar monomial on a big component permutes the 1,024 coefficient positions with nonzero weights. The selected preimages are 256 consecutive positions modulo 1,024, so their residues modulo 256 are all distinct. They use independent raw scalar parameters. Within a preimage pair the two lower digits come from one scalar at different digit indices or from two scalars in adjacent native groups. Adjacent groups do not form an opposite pair and hence in the second case the two scalars are independent.

The translated interval of q words is shorter than $4\cdot8^{10}$. With two specified lower digit indices of the same scalar, any fixed pair of digit values occurs at most $4\cdot8^8=2^{26}$ times, by periodicity. At adjacent native groups a specified digit pair has probability at most $(2^{29}/q)^2$. Because $q<2^{32}$, the latter bound covers both cases. Thus the probability of the necessary condition is at most
$$
                 \left(40(2^{29}/q)^2\right)^{256}.
$$
This uses only the i marginal. No independence of the j label is required. Structural zero slots on the j side still satisfy the support bound.

## Count the labels

Let $b_{ij}$ count physical labels meeting i with no usable column from i to j. It is at most two. The eleven slots have eight distinct positions containing a top plane. Translation to the slot indices of j shifts by a nonzero residue modulo eleven. A proper nonempty subset of these eleven positions cannot be invariant under that translation. Therefore every complete i label contains a usable column and only the two cut labels could fail.

Choose the T0 sign of rank p and use $r_i,r_{ij}$ as in `twosigns.md`. The same held labels work in both orientations. The conditional test gives
$$
            r_i\le 2a+b_{ij},\qquad
            r_{ij}\le 2a+b_{ij}+b_{ji}.
$$
Apply the whole-anchor lower bounds of `twosigns.md` and replace a by the allowed upper bound on $Q_s$ less one. Run `python3 -B topplane.py` for the four exterior limits. The test uses $p\le36$ from the preceding scan. The counts of remaining profiles are 3,053, 75, 10 and zero for losses of at least 7, 10, 11 and 12 respectively.

## Checks and price

`python3 -B topplane_controls.py` independently reconstructs the top planes and verifies all possible cyclic starts and 210 ordered row pairs across the five blocks. The scalar calculation and finite union are in `topplane.py`. For an ordered pair, projected sign, T0 sign and fixed pivot set, take the first usable column with a rank increment if one exists. It is determined by the request. The bound allows six blocks, six high bands, 512 masks, 42 ordered interior pairs, four sign pairs and $2048q$ monomials. Including the $251/250$ transfer costs less than $2^{-109}$. The new term is separate from the conditional rank projections in `twosigns.md`. Neither estimate conditions on the event of a missing comparison.
