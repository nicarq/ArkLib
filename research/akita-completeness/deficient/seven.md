# Seven live rows are impossible at zero remaining rank

Continue `six.md` with the same fixed request and shared tape. The two new ingredients are the separate-sign test in `halves.md` and the conditional T0 projection theorem in `one_sign.md`. Outside their small exceptions a miss at zero remaining rank requires eight or nine live rows, with at least one varying interior product.

Run `python3 seven_check.py`. The checker uses the layout functions in `check.py` and otherwise needs only the Python standard library. Its output is in `seven_check.log`. It tries the actual slot layouts and upper bounds on possible active sets. No sampled inputs enter the argument.

## Separate signs and support constraints

Retain all the notation of `six.md`, with $d_0=f+g+\max(u,v)$, and put $p=\max(x,y)$. A product varies on a sign when its row is nonzero modulo L on that sign, before fixing the target. A product fixed on both signs can still be live. By `halves.md` on the whole window and then after the interiors,
$$
 a\ge4d_0-f-u,\quad b\ge4d_0-g-v,\qquad
 A\ge4\max(u,v)-u,\quad B\ge4\max(u,v)-v.
$$
In `strong` take the lower bounds. These give the same H and I caps as before and the endpoint cap
$$
 J=\min\{H,\ x+f+u+1_{u>0}\,4(e-\max(u,v)),
               \ y+g+v+1_{v>0}\,4(e-\max(u,v))\}.
$$
The interior-fixed case was handled in `six.md`.

Here are the support constraints used repeatedly. Each fragment of an active image in a row is a set of positions. Suppose the row has to belong to a known space W on a sign, possibly after some whole T0 images are held. Let S be a superset of its still unknown positions. Differences lie in $W\cap F^S$. For any set of the newly touched images independent on one sign given the held images, projection of this difference space onto their fragments is onto, outside the `one_sign.md` exception. The sign of W may differ from the sign of independence. In particular the sum of fragment sizes cannot exceed the dimension of the difference space. For a single image before holding anything use its marginal as in `residualrank/zero.md`. This works for affine translates and after deleting a set of columns, using the images' remaining fragment positions. Supersets of actual supports can only raise these dimension bounds.

When $W\subseteq W'$ and $W'$ projects onto T, a row supported in S costs at most $\dim W'-|T\setminus S|$. The projection onto the missing coordinates is onto and the row differences vanish there. This inequality uses an upper bound on the dimension of the *known* space restricted to S. The larger $W'$ need not be known before the row is read.

For instance H bounds the fixed space $L+Z_K$ on its smaller sign. After deleting K its dimension is at most o. Every active fragment T outside K forces that space to project onto T. A fragment Q outside K in a row of allowed outside support S then needs
$$
                         |Q|+|T\setminus S|\le o.                          \tag{1}
$$
In `prune_H` try one proposed active image at a time. Its own fragments have to coexist. Each row after absolute row 65 needs some fragment. For each such row require a fragment compatible with the proposal and remove any of its fragments that violate (1) with the proposal. Recompute S and repeat. If the row loses every option or the proposal loses one of its own fragments, the proposal is impossible. The loop uses this only to remove impossible images from the superset. The other options remain available for later tests. For $o\ge11$ the early pass skips this refinement.

## Order the exposures

The first calculation of `six.md` still applies. For its rowwise refinement, the two whole-rank increments of the newly touched T0 images are each at most
$$
               \lfloor(c_i+m_i)/11\rfloor .                               \tag{2}
$$
This follows from `one_sign.md`: independent labels contributing R units would supply at least $11R-m_i$ positions in that row. Use either sign of the row test and telescope to bound p. The recursion `passes` asks whether there is an ordering giving a strict upper bound below the remaining budget, taking both feasible outcomes of the next row's dependence test. It returns that the ranks survive if no such ordering exists. Try both the interiors-first rule and unrestricted order on each sign.

In `classifications` enumerate the set C of products varying on both signs. Each such row j is jointly uniform on its own before exposure, so each $P_s\cap Z_K$ projects onto all its target positions $K_j$ by `halves.md`. With still unknown support S the loss is at least
$$
                    \ell(S)=\max_{j\in C}|K_j\setminus S|.
$$
On the first sign, a row dependent on k earlier directions has cap $\min(x+k,x+f+u-\ell(S))$. Use the other sign's analogue as well. A row outside C belongs to L on some sign. Its cap is at most $\min(p,\max(x+f+u,y+g+v)-\ell(S))$. A forced varying row must increment the chosen sign whenever the prior increment there is zero. Try forcing each row outside C on each sign. If neither sign permits it to vary, mark it fixed on both, forbidding both increments. Repeat to stability. Unmarked rows outside C may vary on one sign or neither.

## Restrict the fixed rows

Let V be K with the target positions of the marked fixed rows removed. For the forward test the removed values contribute a fixed pullback given z. Thus $\dim(P_s\cap Z_V)\ge4d_0$ on each sign by `halves.md`. It follows just by subtracting the dimension of $P_s/L_s$ that
$\dim(L_s\cap Z_V)\ge4d_0-j_s$ on each sign, where $j_s$ is its total increment. This does not require all variation to disappear on revealing $U_V$. In particular the smaller outside-V dimension of L is at most o.

Each marked row lies in both L spaces. In `filter_labels` its fragments must satisfy (1) with all columns retained and bound $\min(x,y)$, and also with V deleted and bound o, against any other marked row. A candidate fragment is rejected if it is incompatible with every possible fragment in a required marked row. The test also holds one proposed fragment in turn and removes incompatible possibilities on each such row to stability, as above.

For a row after absolute row 65 supplied only by complete images, its active support is a nonempty union of disjoint eleven-slot intervals. The leftmost position has residue $16768-256j\bmod11$ for absolute row j. These residues are distinct in the nine-row window. Such rows therefore have distinct supports. If the row belongs to $L_s$ and its T0 image set has rank k on one sign, projection onto the $11k$ slots of a chosen independent subfamily is onto in $L_s$ restricted to its support. When $11k=\dim L_s$, the entire space $L_s$ is supported there. Conversely the marginal projection test for each active image requires every active coordinate to occur in the support of $L_s$. Thus its support is precisely the support of $L_s$. At most one of these rows can attain equality on a given sign. This rules out three such rows outside C at $p\le11$.

## Choose a T0 basis jointly over all rows

Fix a candidate basis A of all T1 row directions modulo L on one sign, the first for example. Pick the T0 sign of rank p. On this sign first take an independent basis of the T0 images touching A. Extend it to a basis of all T0 images. Call the added labels the second set. A label crossing a row boundary is a single basis choice with two fragments.

1. Before any exposure, all p chosen labels are independent on the chosen T0 sign. In each row their fragment sizes sum to at most H. For rows outside C also impose the cap for such rows above. Their combined number of positions outside K is at most o per row. Use V in place of K on the marked fixed rows.
2. Expose all T0 images touching A. On the event A is a basis, its row space together with $L_+$ gives the whole $P_+$ on the first sign. This space is now known. The second set of T0 labels stays independent on the chosen T0 sign conditionally. In each row its fragments sum to at most $x+f+u-\ell(S)$, where S now only includes fragments of images avoiding A. Include in the loss the maximum of $|T\setminus S|$ for active fragments T of marked fixed rows. Each such projection is onto in $L_+$. For a required marked row, minimizing over its possible T is a relaxation.

In `packings` enumerate all subsets of the at most eight internally split images as potential basis members. For each choice the remaining restrictions separate by row. Try including or omitting its outer cut image if present. All other single-row images have width eleven. In decreasing the outside budget, choose those with the fewest positions outside first. This maximizes their count for these constraints. If the maximum basis size is less than p, A cannot be a T1 basis. Repeat on both T1 signs. Each must admit some basis, and every element of C must belong to some surviving basis on each sign by basis extension. Reapply the outside-K removal and this packing test.

## The two last layouts

The run leaves two cases with no live endpoints, $x=y=22$, $f=g=2$. Rows 3, 4 and 7 are marked fixed in one case. Rows 1, 4 and 5 are fixed in the other. The other four vary on both signs. Each fixed row uses only complete images. Its T0 rank on the first sign is at most two. By the distinct-support argument at most one of the three reaches two. Their total rank is at most four.

Choose a varying row touching at most six images and extend it to a first-sign T1 basis with one more row touching at most seven. All T0 labels on these two rows cost at most thirteen rank units. Expose their images and all images touching the fixed rows. The remaining labels fit in the two other varying rows and are uncut at the window edges. A conditional independent set on the first T0 sign must fit within 24 slots in each of these rows by the projection theorem in the known space $P_+$. It therefore has size at most $\lfloor48/11\rfloor=4$, including a label split between the two rows. This gives $22\le4+13+4=21$, a contradiction.

## Union of exceptions

All hypothetical lists of labels in the enumeration are used as upper bounds. At the fixed input the active T0 labels and their supports are fixed before z. To justify (2) choose a deterministic independent set of newly touched labels for each previous set, row and sign. To justify the joint basis count choose one deterministic extended T0 basis for each A and sign, using the input matrices alone. On each row choose one deficient projection equation when a required projection is not onto. The equation is determined by the held observations and the space. There is no union over unknown bases of the digit values, active-label subsets or orders.

For the one-sign estimates, allow six blocks, four bands, $2^9$ live masks, $2^9$ held sets, nine rows, two T0 signs, two T1 signs and 32 options for known spaces and independent-set choices. This covers the rowwise and joint bases, both before and after the exposure, and the last two layouts. The known spaces are L, L plus the target, L plus the held rows, and L plus all interiors and endpoint coordinates. A projection away from K or V is a consequence of projection of the same fragment onto the full set of its slots. The V restriction needs no further projection test. This is fewer than $2^{33}$ choices, so the extra error is below $2^{-104}$. The previous marginal fragment tests use the same spaces and cost less than $2^{-4095}$ each. The new projected-half errors allow a union over the $2^9$ fixed-row masks at each position. They are smaller still. The separate mean costs of `endpoint.md` and the early selection factor in `six.md` continue to apply.
