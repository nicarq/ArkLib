# Partial openings in two adjacent blocks

We bound the absolute average of each nonconstant character of one extended T2 image, using one unselected setup-independent proposal at each preceding level and the original shared setup. Fix the setup-independent inputs through the passing L0 proposal, leaving the [L0 Stage 2 sumcheck point](../../independent/sources/akita-prover/src/protocol/prove/fold/sumcheck.rs#L597) fresh for the [L1 partial opening](../../independent/sources/akita-prover/src/protocol/prove/suffix.rs#L552). It has twelve independent coordinates in $K$ of order $Q=q^4$, $q=2^{32}-99$. Other L1 stops are discarded on nonnegative tests, as in [the price comparison](../bridge/comparison.md#comparison-on-the-original-output-law).

* Block 14 uses the 32 openings of rows 64–95. Under row deficit at most 55 for the 710 products with labels 0 through 709, the bias bound is $2^{-96}$. At deficit zero it is $2^{-107}$.
* Block 15 uses rows 96–109 and the first four and a half early T1 products. At full global row ranks use [the B0 comparison](projection.md) first and fix the fresh coordinates. The bias bound on this comparison law is $2^{-92}$. There is a separate raw failure allowance of $2^{-680}$ per image on the original law.

The deficit counts the missing rows summed over the two large factors. The bounds are per image. No independence between different targets or different blocks is used.

## The coordinates we keep

Use the [actual partial evaluation](../../moving/points.hpp#L87) and [the S2 placement](../../moving/history.hpp#L175). In a complete 256-slot S1 row r of native digits, number the 256-word layers starting at $a_r=8(256r-16768)$. Keep native groups g with
$$
 a_r\le11g,\qquad11g+11\le a_r+2048.
$$
Thus an entire group lies in this S1 row, even if some other group of that product is elsewhere. There are 185 or 186 eligible groups per row. For a fixed $k=0,\ldots,15$ group together the 16 words of offsets $16k+i$ for $i=0,\ldots,15$ in **each** eligible group of r. Call these words bundle $(r,k)$. Their only opening coordinates are the eight K entries at $16m+k$, $0\le m<8$, in row r. In fact digit l of such a word has slot h and within-slot layer m given by
$$
 8h+m=11g+l-a_r.
$$
Its K-weight is the product of the multilinear weights for h and i. These bundles are disjoint in both raw words and opening coordinates. Fixing all native words outside the chosen bundles leaves the other contributions to these coordinates as offsets. This is why a label crossing an S1 row boundary presents no difficulty.

Write $V$ for the retained opening coordinates, with $K^8$ per retained bundle. For a specified $v\in V$, the source is determined once the remaining coordinates and the indicated earlier data are fixed. The resulting image is linear in the shared setup. For a fixed nonconstant character $\chi$ its exponential has modulus one throughout.

## The list of observations

For block 14 use rows 66–95, with 480 possible bundles. Observe all relevant raw native words outside them. On the unobserved list this leaves codimension at most $1024\delta$, where $\delta$ is the deficit of the 710 labels. This follows by subtracting the dimension of the observed projection from the full rank. Apply [the two-pivot selection](pivots.md) with $k=235$ as the erasure quota when $\delta\le55$, since $235\cdot480>2\cdot1024\cdot55$. At zero deficit keep all bundles with no erasures. The quota k in this selection is separate from the offset index in $(r,k)$.

For block 15 use rows 96–108 excluding 98. Each has its eligible groups entirely in a single band among 5, 6 and 7 of the B0 products. The omitted row 98 intersects two bands. Observe the native words outside the candidates, A0, D0 and the four and a half early T1 values. These linear observations leave codimension at most $11774=2047+511+9216$ among the remaining words. The earlier independent digit counts used all native words, which have full rank here. The two binary chains require at most $h=2(255+127)=764$ further scalar observations, each linear with known multipliers after the preceding answers.

* With no special evaluation the B0 products are given in the comparison. Observe the two chains. The quota 140 suffices for 192 bundles.
* At the special evaluation zero or infinity omit also the bundles containing the first or last word, respectively, in every group. Then all native digits entering the inner sums of (1) in [the projection calculation](projection.md) are fixed. The eight remaining values are linear measurements of U. Observe them, then the chains. There are 180 available bundles and $140\cdot180>2(11774+8+764)$.
* At a finite nonzero special evaluation observe all 11,264 entries of $P_\theta$ too. Use the adaptive selection with 192 bundles, three bands, quota 264 and penalty 1,529 per active band. The initial maximum is positive since $264\cdot192-2\cdot23038-3\cdot1529=25$. Freeze all words outside the first set. Every inactive band's evaluation is now known. Write w for the evaluations of the active bands, at most three scalars. For each possible guess of w reconstruct the B0 values and observe the two binary chains on that hypothetical input. Complete the adaptive selection and freeze the discarded words. Every active band has a retained bundle for every guess.

All choices precede the L1 point. The last case uses Fourier expansion of the equality to the guessed w. In particular no conditional uniformity of w has been assumed. For every guess the affine fiber retains a uniform distribution before testing the guess. All the linear observations above are used to determine the source outside V and that equality, without holding the target tape fixed.

## Nonconstant opening frequencies

On one such fiber expand the equality of the actual V-coordinates to v in characters, sum over v, and in the last case expand the equality to the guessed w as well. The normalization is $1/|V|$ per v and one over the number of guesses per w. With v and the guess fixed, the image character is a linear tilt on U. It can be averaged along the fibers of the retained native-word map, giving either zero or an affine tilt on those words. The other factors are phases of individual native digits. The [two sets of pivots](pivots.md) and [the tilt inequality](../residues/translation.md#eliminating-the-affine-conditions) give a product of bounds for individual words, omitting at most the quota in each bundle.

First take the zero frequency of the w equality, including the cases without any guesses. As in [the complete-group argument](../../sharedtail/block14.md#pricing-the-nontrivial-characters), the sum of absolute bounds over nonzero opening frequencies is at most
$$
 \prod_j(1+\gamma_j)-1.
$$
The individual factors are for eight adjacent-difference types in each retained bundle. Let $G=\sum_j\gamma_j$. The [multiplier calculation](sums.md) shows that its mean over the L1 point is below $2^{-98}$ for block 14, $2^{-109}$ there at full local ranks, and $2^{-94}$ for block 15. The estimate is uniform for each choice of the earlier fiber, the erasures and the guessed values.

Restrict to $G\le1$ before the expansion, computed for the **true** w and the other answers. The omitted raw integral of the character costs at most the displayed mean bound. Indeed the true guess and all observations and choices are fixed before the independent point. During the expansion apply the restriction of the particular guess to its term. On this set $\prod_j(1+\gamma_j)\le\exp(G)\le1+2G$. Thus nonzero opening frequencies at zero w frequency cost at most twice the displayed mean. The sum over all w and v cancels their normalizations for these uniform bounds.

## Zero frequency in both equalities

Here the retained v is independent uniform on its whole grid, while U still has its original weight in the fiber. There is no need for the tape at the target to be free on that fiber. Use one retained bundle. Its 32 raw scalars are uniform and independent. For fixed other coordinates its contribution to the packed source is additive, since encoding is separate by scalar and packing is linear. Even where a packed cell contains terms from other coordinates, the ratio of the two output phases depends only on the change in this bundle and the target tape.

Let $F_j(U)$ be the average of that character contribution over a uniform bundle j at the given setup. For the **unconditioned** setup
$$
 \mathbb E_U|F_j(U)|\le
 (\mathbb E_U|F_j(U)|^2)^{1/2}=q^{-16}.
$$
Indeed distinct draws among the $q^{32}$ raw values have different digit strings by recomposition. After packing, a nonzero difference contains a nonzero short small entry, a unit by the [two-component shortness argument](../centered/rows.md#physical-rows). Orthogonality on its setup entry gives zero for all such pairs. The other raw values and the guessed coordinates need no distributional assumptions. Bound the absolute average over the bundle by $|F_j(U)|$, discard all restrictions and sum over at most 480 possible choices of j. The average over guesses is normalized, so this costs at most $480q^{-16}$, also when choices vary with earlier observations. This step uses the same U throughout.

## Nonzero frequencies of the guessed evaluations

Suppose the evaluation frequency $\tau$ is nonzero. Choose a retained bundle in one band where $\tau$ is nonzero. On the other bundles (1) adds fixed translations to the digit frequencies. Their summed absolute bounds including zero are still at most $\prod_j(1+\gamma_j)<3$ on the good set by the [nonnegative coefficient calculation](sums.md).

On the chosen bundle use [the weaker ten-factor estimate](../residues/translation.md#eliminating-the-affine-conditions) with $W(x)=1-(19/200)\sin^2(\pi x)$. Restore the factors at erased words at cost at most $(200/181)^{10\cdot264}$. For a fixed opening frequency in this bundle and a fixed point, the ten differences of each complete native group receive the following extra shifts at offset u, using the [projection order](projection.md):
$$
 \tau_i\theta^u(P_{j+1}-8P_j),\qquad
 j=88(s\bmod128)+11g'+l,\quad 0\le l<10.
$$
Here s is the native label, $g'$ its group within the label and $P=P_\theta(U)$. Exactly one band contributes on these words. For an unconditional U the P values are independent uniforms on F, since they are nonzero linear evaluations on disjoint chunks. The differences are independent across the ten positions and the distinct groups of the bundle. The sixteen offsets have nonzero scaling since $\theta\ne0$. Hölder on the sixteen factors for a single common difference gives the upper bound
$$
 B=\mathbb E_{t\in F} W(t/q)^{16}
   =\sum_{l=0}^{16}\binom{16}{l}(-19/800)^l\binom{2l}l<2^{-917/1000}.
$$
This uniform calculation is legitimate after removing the good-set indicator on the resulting nonnegative upper bound. For each choice of bundle and frequency the restored product uses only U and the independent point. To allow the choice of bundle to depend on the earlier answers, sum over all 192 possibilities. Similarly sum over all nonzero evaluation frequencies, extending by zero to the other bands among 5, 6 and 7. The bound for each choice is independent of the guessed values. The normalized sum over guesses therefore needs no extra factor even though the first set of active bands can vary with earlier data.

Including all $Q^8$ opening frequencies on this bundle and at least 185 native groups gives
$$
 3\cdot192\cdot q^3 Q^8(200/181)^{2640} B^{1850}<2^{-185}.
$$
The [exact checks](transfer.py) sum the costs above and give the claimed absolute character bounds. The B0 substitution failures are kept outside this Fourier estimate.
