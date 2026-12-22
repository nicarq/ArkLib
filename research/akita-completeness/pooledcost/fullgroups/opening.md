# Nine simultaneous targets from one missing large component

Use block 14 on the [same raw law](products.md). The source consists of the partial openings of S1 rows 64 through 95. It is fixed given $T_0$, the earlier independent data and the fresh [L1 point](../../moving/points.hpp#L87). Put $Q=q^4$ and write K for the size-Q field of each point coordinate. The first partial opening in this proof is row 65.

## Choosing one target before the draw

The native dual vectors supported below address 640 have large-field dimensions totaling at most two. If either large component is absent, omit target 0. Otherwise each dimension is one. Choose any target whose 64-address restriction is nonzero on the first one-dimensional component. Omitting it kills that component for any dual supported on the remaining nine targets, since a nonzero map out of a line has zero kernel. This choice depends only on M.

After observing $T_0$ a joint relation among the nine outputs must pull back to such a dual. Choose a target with nonconstant character. In its big entry at offset two, the two halves of the dual are in a fixed ratio $\pm\sqrt{-1}$ from the absent large component. In the big last-coefficient pairing this entry contains the sixteen small multipliers in reverse chunk order. Reversal replaces the ratio by its inverse, still a square root of minus one. The same ratio therefore holds between small multipliers eight chunks apart.

## A common list of four base-field values

The [assembly](../../moving/history.hpp#L175) puts row 65 at offsets two and three. Use the even chunks at offset two. Chunks $2\ell$ encode hexadecimal plane $\ell$ of the first extension component across 128 times. At two active small components undo multiplication by the common nonzero multiplier and the invertible packing. Corresponding digits four layers apart still have the stated ratio. Both are zero since $2\cdot8^2<q$.

For a single active small component the [projected logical pair](../../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) is $a_\ell+\sigma b_\ell$ where $\sigma^2=-1$ and the times are k and $64+k$. After undoing the common invertible map on that component,
$$
 a_{\ell+4}+\sigma b_{\ell+4}=\zeta\sigma(a_\ell+\sigma b_\ell),
 \qquad \zeta=\pm1,\quad 0\le\ell<4 .
$$
Both integer differences $a_{\ell+4}+\zeta b_\ell$ and $b_{\ell+4}-\zeta a_\ell$ have magnitude at most 16. The sum of their squares is divisible by q and less than q. Hence both vanish. The lower digits determine the upper digits once the sign is fixed. For any two different k in 0–15 there are at most
$$
                         2\cdot16^{16}
$$
possible tuples of the four recomposed base-field values. The zero tuple belongs to this list. The same list works for every target, both signs and every character.

## Slopes at four times

Take the low bit of the lane as a variable $x\in K$, leaving eleven other coordinates y. Each of the four requested scalar values is
$$
             A_j(y)+\pi(xP_j(y))
$$
where $\pi:K\to F$ is the first component and $P_j$ is multilinear over K of degree at most eleven. Evaluate the eight lane edges parallel to this bit at slot 128 of row 65. This is the first slot of native label 0, with all eight layers below the top digit. The slopes there are actual F differences of the digits on the edges, by the Boolean basis formula.

Pair the sixteen k as $(0,1),\ldots,(14,15)$. Each pair gives a $4\times8$ matrix of slopes at those Boolean inputs. If some matrix has rank four, choose the first passing pair using $T_0$. Then no nonzero F-linear combination of these four polynomials vanishes identically. To bound failure, retain the 256 digits at odd endpoints. They use layers zero and four of 128 distinct words in the first group. The even endpoints use different words and may be fixed. The 128 words are uniform independent under this single product's marginal law. The selected lower digits, including two different layers of a common word, have joint density at most $(2^{32}/q)^{256}$ versus the independent lower-digit grid, rounding the exponent up from 128. The eight matrices use disjoint sets of words. In one matrix of rank below four some three columns span the remaining five. An independent column with the fixed offsets belongs to that span with probability at most $1/8$ by taking at most three scalar pivots. Thus the raw probability all eight choices fail is at most
$$
 (2^{32}/q)^{256}\left[{8\choose3}8^{-5}\right]^8.
$$

On success fix the entire tape before sampling the point. For any fixed y write d for the F-rank of the four slopes in K. The four affine readings of x have rank d by nondegeneracy of the product pairing with $\pi$. The mass at any specified tuple is at most $q^{-d}$. Averaging gives
$$
 \mathbb E_y q^{-d}
 =q^{-4}\sum_{v\in F^4}\Pr_y[\textstyle\sum_j v_j P_j(y)=0]
 \le 1/Q+11/Q.
$$
The first equality counts the left kernel. The nonzero v terms use the polynomial zero bound on the eleven independent K coordinates. Equivalently use [OpenSlope.averaged](../pool/modules/OpenSlope.lean) with the linear combinations of the four differences from the specified tuple. For a nonzero slope combination the map in x is onto, giving the spread premise there.

Thus the total raw mass excluded by the rank test and the common list is at most
$$
 (2^{32}/q)^{256}\left[{8\choose3}8^{-5}\right]^8
           +2\cdot16^{16}\cdot12/Q<2^{-59}.
$$
On all remaining fibers the nine outputs are jointly uniform. Both the matrix test and the list membership depend only on $T_0$, the earlier fixed data and the fresh point. This is why dropping that exceptional set is compatible with translation on the affine setup fibers.
