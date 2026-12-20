# Cancellation on a uniform affine space

Fix a target row and a nonzero additive character of its 128 output words supported on at most twelve positions. Use $F=\mathbb F_q$ with $q=2^{32}-99$. Work before first-success selection. The setup is a single uniform tape, split into consecutive short entries as in the [setup experiment](../historymass/README.md#experiment).

## A deterministic bound

Keep the target multipliers fixed. Suppose the remaining source is the [packed base-16 encoding](../law/prefix.hpp#L10) of $N$ field words uniform on an affine space of scalar dimension $D$. Everything else contributing to this output is fixed. Linearity of packing and multiplication makes the phase a constant of modulus one times
$$
 \prod_{j=1}^N h_j(y_j),\qquad
 h_j(s)=\psi(\langle a_j,\operatorname{digits}(s)\rangle).
$$
Here $\psi$ is a fixed nontrivial additive character of $F$, and $a_j\in F^8$ is the pullback on the eight logical digit positions. Define
$$
 M_j=\max_{c\in F}\left|q^{-1}\sum_{s\in F}h_j(s)\psi(cs)\right|.
$$
For any choice of $D$ pivot words, let $r$ be the rank of the affine slope matrix expressing the other $N-D$ words in those pivots. Choose $r$ pivot columns spanning its column space. Call the remaining $D-r$ pivots $J$.

**The absolute bias is at most $\prod_{j\in J}M_j$.** Indeed, write $x\in F^r$ for the chosen coordinates and $z\in F^J$ for the others. They are independent uniform on this fiber. The dependent words take the form $b+A(x+Lz)$ since $A$ spans all columns. Their product of phases is $g(x+Lz)$, and that of the chosen pivots is $f(x)$. Both functions have modulus one. Expanding $g$ on the additive group $F^r$ gives the average up to a constant phase as
$$
 \sum_{\chi}\widehat f(-\chi)\widehat g(\chi)
 \prod_{j\in J}\mathbb E_{s\in F}h_j(s)\chi(L_j s).
$$
The two coefficient vectors have squared norm one by normalized Parseval. Apply Cauchy–Schwarz and the definition of $M_j$. [`graph_bound`](Affine.lean) proves the displayed bound in finite sums, with weights $h_j(s)/q$ and shifts $L_j s$. It covers the trivial group. The [finite check](controls.log) includes a pair of opposite quadratic phases on $y=x$ where charging the chosen pivot too would fail.

In particular $2D-N\ge m$ suffices for $|J|\ge m$. One may omit constant words. One may also fix any prescribed complement of a set of words and run the test on the resulting affine fiber. Its direction depends on the original direction and the chosen set. Use a deterministic choice based on those data before observing the remaining words. The bound below is simultaneous over directions, offsets and choices of pivots.

## One exceptional event for all these spaces

For a fixed character, consider its pullback **on the original uniform tape**. Split each logical 128-coefficient group into positions 0–63 and 64–127. Within either side the coefficients are independent uniform field elements.

To see this, a uniform small multiplier and the nondegenerate field pairings give a uniform functional on the components where the character is nonzero. If both components occur, packing is invertible. If just one occurs, the projection of the packing onto that component is an isomorphism on either logical side separately. In the [three paired coordinates](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) it is
$$
 (I-\sigma J)a+(I+\sigma J)b,
 \quad \sigma^2=-1,\quad J^2=I ,
$$
with $J$ the reversal. The two matrices multiply to $2I$. The remaining coordinate is $a_0+\sigma b_0$. Taking duals proves the claim. Small multipliers in distinct positions are independent before any exposure. The widths 256 and 2048 keep all eight digits of each word on the same side, in disjoint positions. **The two sides may be dependent.**

For fixed $c$ expand the sixteenth power of the normalized sum defining $M_j$. Orthogonality in $a_j$ leaves only pairs of eight-tuples with the same sum in each digit. The differences are smaller than $q$ in absolute value. Discard the linear phases by the triangle inequality. The digit map is injective into an eight-dimensional grid of side 16. Reflecting the second tuple gives
$$
 c_k=[X^{15k}]\,(1+X+\cdots+X^{15})^{2k},\qquad
 \mathbb E M_j^{16}\le q\,c_8^8/q^{16}<2^{-12}.
$$
The factor $q$ pays for all choices of $c$. The eight digits representing one uniform word need no independence assumption.

On each side use the product
$$
 P=\prod_j(1+256 M_j^{16}).
$$
For a fixed full pool of $N_0$ words, including padding, $\mathbb E P\le(17/16)^{N_0/2}$ by within-side independence. On a local fiber use only the words whose target multipliers were exposed. This smaller product is measurable on the fiber and bounded pointwise by the full product, even for a mask chosen from earlier observations. Do not reveal additional entries to check the full product.

Test both local products against $2^{4m-8\cdot256}$. If both pass then for every eligible $J$ with at least $m$ words,
$$
 256^{|J|}(\prod_{j\in J}M_j)^{16}\le P_{\rm left}P_{\rm right}
 \le 2^{8m-16\cdot256}.
$$
Thus the bias is at most $2^{-256}$. No union over subspaces or sets of pivots enters the estimate. For $b$ fixed target positions, summing Markov bounds over the two sides and fewer than $2^{450}$ sparse characters costs at most
$$
 2b\cdot 2^{450}(17/16)^{N_0/2}\,2^{8\cdot256-4m}.
$$

| Pool | $b$ | $N_0$ | $m$ | Raw cost below |
|---|---:|---:|---:|---:|
| Six windows | 60 | 16,384 | 1,024 | $2^{-874}$ |
| Block 15 | 10 | 9,216 | 1,024 | $2^{-1190}$ |
| Block 29 | 10 | 3,328 | 768 | $2^{-424}$ |

[`peak_moment` through `tail`](Affine.lean) check the finite inequalities. [Exact arithmetic](bounds.py) checks the grid counts and the three budgets.

## Two dependent endpoints

In a T1 window fix the seven whole interior products in addition to the local observations and the active target entries. Suppose each large component has one remaining dimension on the two endpoint products. Put $n=1024$ and $p_\pm=X^n\pm i$ with $i^2=-1$ in $F$. These are the two [large field moduli](../frequency/argument.md#observations-and-ranks). Each endpoint contributes a different retained half. For a single varying sign the low and high coefficients of a lift are the representative scaled by nonzero constants, by adding and subtracting the two component evaluations. Absorb these constants into the line coordinates.

If a line lies on a coordinate axis, one endpoint has a free component with all other products fixed. Apply the [single-product bound](../reverse/moment.md#smaller-parts-of-the-window). Otherwise the direction of the retained pair is the sum of two graphs
$$
 W_\pm=\{(x,y):y=\lambda_\pm x\bmod p_\pm,\ \deg x,\deg y<n\}
$$
with both slopes nonzero. Each graph has dimension $n$ over $F$. Write $\dim(W_++W_-)=n+r$. If $r=n$ the scalar law is full, and the previous product test applies with $2n$ free words. Suppose $r<n$.

Their intersection has dimension $n-r$. Take any nonzero $(a,b)$ in it. For all $(x,y)$ in the intersection, $ay-bx$ is divisible by both coprime moduli and has degree below $2n$, hence vanishes. If $\deg a\ge\deg b$, impose that the $n-r-1$ coefficients of $x$ above degree $r$ vanish. A nonzero solution remains. Both coordinates are nonzero since each slope is nonzero. The identity gives $\deg y\le\deg x\le r$. If $\deg a<\deg b$, impose the conditions on $y$ instead. Consequently **one pair of degree at most $r$ specifies both slopes** by division in the two fields. [`cross_minor`, `short_pair` and `slope_unique`](Affine.lean) check the polynomial steps.

There are at most $q^{2(r+1)}$ such directions and $q^{n-r}$ cosets per direction. For each fixed coset use the [earlier digit collision bound](../reverse/moment.md#a-finite-moment-estimate) with $k=16$ and actual scalar dimension $n+r$. The 32nd moment of the bias over the original tape is at most $2^{-48(n+r)}$. The positions of the two endpoints are fixed and both are active. For each $r$ and target, the probability any of these cosets and any sparse character exceed $2^{-256}$ is at most
$$
 2^{32(n+r+2)+8192+450-48(n+r)}.
$$
The smallest saving is 7,678 bits. Summing over $r<n$ and 60 choices costs less than $2^{-7660}$. This exception only reads the target multipliers for the two endpoints. The coset union lets the interiors and earlier observations choose the offset, so averaging back over the interiors preserves the bound.
