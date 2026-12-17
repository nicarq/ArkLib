# How often can the response blocks lose output rank?

## Experiment

Fix any admitted root and ordinary query **before** setup, in the [one-group direct 30-variable fp32 experiment](../refs/schedule-catalog.tsv#L94). Work with the [uniform paged setup model](../fullrank/review.md#why-the-setup-comparison-is-exact-here), repeated addresses and independent ideal outputs at fresh labels. Start with one candidate per early level. Fix setup-independent early coins, including a passing L0 candidate and the relevant position points. Later we bound events jointly with reaching L3 under first-passing selection. The hypothetical repetitions below are a counting device.

Use $q=2^{32}-99$, $F=\mathbb F_q$ and $R_n=F[X]/(X^n+1)$. Retain the [two field factors, slot order and shared tape](../retained/argument.md#one-block-at-a-time). $T_0=MU$ is linear in the setup $U$ of big entries in $R_{2048}$. In $S_1$, positions before 16,768 are fixed, then each $T_0[i]$ supplies eleven slots. Its eight consecutive groups of 256 words each contribute eleven successive base-eight planes. There are eight such planes per big slot after concatenation. The nonlinear suffix starts at 28,032.

For one response block $b$ of $S_2$, let $s$ be its 1,024 packed entries in $R_{128}$. We target the ten images $T_2[b,a]$, using the same $s$ against the ten disjoint rows of 64 big setup entries, cut into sixteen small entries apiece. We obtain three outputs for each of blocks 0 and 3, and two for each of 1, 2, 4, 5, 10, 11. The selection depends on the root. Outside an exceptional set evaluated below, each selected tuple on its own local fiber is either uniform or zero. No union of the local observations is assumed to preserve that law.

## Which response digits are available?

The [L1 computation](../moving/history.hpp#L160) is
$$
 Z_j=\sum_{r=0}^{109} m_r(X^{16}) S_1[r,j].
$$
The [mask stream](../refs/stream.rs#L10) uses 31 signs and the first $2^{98}$ supports, independently across rows, with the same $m_r$ across all $j$. The absolute coefficient bound $110\cdot31\cdot4<q/2$ permits integer negacyclic arithmetic. The [digit map](../law/prefix.hpp#L11) takes three balanced radix-16 planes of width 2,048 per position. Each plane supplies sixteen small entries. A block consists of 64 consecutive planes.

Each of the eight blocks meets 22 consecutive $j$ positions, none touching the nonlinear suffix. For $b\bmod3=0$ all positions reveal at least the low plane. For residue 1 the first position has only the middle and high planes, and all others have at least the low two. For residue 2 the first position has only the high plane and the others are complete. Call a position **readable** if the low plane is present. We keep all positions for output rank, and use the readable ones for input recovery. It suffices to use residues modulo $16$ in the first case and modulo $256$ in the other two. Restrict to the local L1 response passing where needed. Drop other stopping conditions in joint upper bounds.

Each contributing T0 image touches only one S1 row in this window. Let $n_i$ count slots that intersect the window and $h_i$ those at readable positions. Each set of slots is a prefix or a suffix of its eleven slots. Ignore zero rows of $M$ and define $h=\max h_i$ over the others with default zero. A nonzero row gives a uniform T0 image since a nonzero short entry is a unit. These images can coincide.

## Lists of sources compatible with a rank failure

For each contributing nonzero row observe just the $g(n_i)=\lceil8n_i/11\rceil$ native groups of its T0 image that touch the block. Denote these linear observations by $z$, their scalar dual space by $L$, and $\dim L$ by $D$. For fixed $z$ and masks, $s$ is fixed. Conditional on them, the remaining setup is uniform on the affine solution set before other stops. If the image map there is not onto, some nonzero functional of the selected outputs pulls back into $L$ by the [row-space argument](../retained/argument.md#row-test).

Let $S$ be simultaneous negacyclic shift by 64 scalar positions in each big dual slot. Use $L^+=L+SL$ for pruning. Every observation interval is contiguous in a big T0 product. Its shifted version adds at most 64 coordinates, and adds none for a complete product, because multiplication commutes with negacyclic rotation. Hence
$$
 \dim L^+\le D+64t
$$
where $t$ counts the pieces with $n_i<11$. This remains valid with dependent observations.

Set $k=8$ in blocks 0 and 3 and $k=9$ otherwise. Let $v=\lfloor(D+64t)/k\rfloor$. On a set of output rows, restrict $L^+$ to functionals supported there. Delete a row whenever the projection to its addresses has dimension greater than $v$. By rank-nullity each removal spends at least $v+1$ dimensions. At most $k-1$ rows can disappear by [pruneRows](../shifts/Coverage.lean) and [remain](Response.lean). Keep the first $11-k$ survivors. All decisions so far can use the root alone. Numerical upper bounds on $t$ can replace its exact value throughout.

On one selected row let $W$ be the projection of the supported part of $L^+$. The projection of the original supported $L$ lies in $W$, and its 64-shift also lies there since the restriction is to whole big entries. Take a row on which the bad functional is nonzero. Its pullback applies the same small multiplier across all 1,024 entries of $s$. There are two cases.

* For a multiplier nonzero on both small field factors, recover the source from the pullback by multiplying by its inverse and undoing packing. This is bilinear in at most $v$ coordinates of $W$ and 128 coordinates of an arbitrary inverse.
* For a multiplier active on one small factor, the relevant pullbacks are in the intersection of the projection of the original supported $L$ with the paired subspace $P$ of that sign. This intersection and its shift both lie in $W$ and are disjoint except at zero by the [64-shift proof](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank). Thus its dimension is at most $\lfloor v/2\rfloor$. Undo the nonzero factor multiplier and use the invertible change of packed coordinates in that proof. The resulting coordinates are pairs $a+\sigma b$ for short logical digits $a,b$ and $\sigma^2=-1$. There are 256 choices per coordinate and one sign identifies both digits. This is a bilinear map with second dimension 64.

### Counting a bilinear image on a grid

For a bilinear map of dimensions $a,c>0$ and an output alphabet of size at most $B$ per coordinate, use
$$
 G(a,c,B)=\binom{a+c-2}{c-1} B^{a+c-1},\qquad G(0,c,B)=0
$$
for the number of **nonzero** output patterns. Over an algebraic closure the map factors through the rank-at-most-one tensor cone followed by a linear map. The cone has dimension $a+c-1$ and degree $\binom{a+c-2}{c-1}$. Indeed the degree-$j$ coordinate space has the products of all bidegree $(j,j)$ monomials as basis after parametrization, with dimension $\binom{j+a-1}{a-1}\binom{j+c-1}{c-1}$. Its Hilbert polynomial gives the asserted projective degree and coning preserves degree. See the [Segre construction](https://people.math.harvard.edu/~landesman/assets/harris-undergrad-algebraic-geometry-notes.pdf#page=32).

Slice the cone directly. On a component with constant output count at most one pattern. Otherwise choose a nonconstant output coordinate and intersect with each allowed value. Dimension drops, and at each value the sum of the component degrees is at most the previous degree by [Bézout’s inequality, Theorem 2.2](https://www.ias.edu/sites/default/files/math/csdm/08-09/zdvir_extractors_for_varieties.pdf#page=7). Induction gives the formula even if fibers of the map have positive dimension. This avoids a union over $q^{128}$ inverses.

Consequently all nonzero failing $s$ lie on a list fixed independently of masks and setup, of size at most
$$
 3\big(G(v,128,16)+2G(\lfloor v/2\rfloor,64,256)\big)\le 2^{\ell}.
$$
For $v>0$ take $\ell=4(v+127)+4+\operatorname{bitlength}\binom{v+126}{127}$. The two smaller terms each have no larger exponent or binomial factor. At $v=0$ the nonzero list is empty. We can use $\ell=0$ as an upper estimate. A zero source gives identically zero output.

### When no contributing image reaches a readable slot

At $h=0$ there are at most four nonzero T0 rows meeting this block, all in one unreadable boundary position. Use the [column complement argument](../shifts/argument.md#counting-eligible-t2-rows-by-local-rank) instead. One nonzero short column works in both factors to start bases for the column images. Extending these bases requires at most seven big columns in their union. Omit any output rows containing those columns. Then any change in the remaining rows can be canceled on the omitted or outside columns without changing the observed T0 products. At least three output rows remain, and one nonzero short entry of $s$ suffices for surjectivity. With all contributing rows zero, the source depends on the fixed coins and masks alone. In either case there is no exception.

## Repeated draws bound one proposal

For $h>0$ consider the event that the local L1 response passes and $s$ hits the fixed nonzero list. Choose a collection of S1 rows whose entries at readable positions we wish to recover. In one experiment vary the masks on these rows and hold every other mask fixed. On a readable position the unknown contribution of the frozen rows is an additive offset. Use one extra constant column if that offset depends on setup. If all variable rows at readable positions have been chosen, subtract the known offset instead.

Let $m$ be the number of chosen masks plus the optional constant column. We always have at least one mask and $m\le44$. Suppose every specified pattern of the chosen readable entries has setup probability at most $2^{-H}$. This is a marginal before observing $z$. Use $m$ independent copies of the chosen mask draws on the same setup with the same frozen masks. The $m$ rows of the resulting square matrix $A$ are the mask vectors with an optional final one.

### Why the low digits suffice

Work in the domain $\mathcal O=\mathbb Z[Y]/(Y^{128}+1)$ with $\pi=1+Y$. By [the prime and ramification argument](../mixed/argument.md#reading-a-mask-from-low-bits), $\pi$ is prime and $\pi^{128}$ is associated to 2. Each subvector on a stride of 16 coefficients of the big polynomial is a separate element of this domain with $Y=X^{16}$. Set $r=128$ for a readable residue modulo 16 and $r=640$ for a residue modulo 256. Then the respective moduli are associated to $\pi^{384+r}$.

For each draw index $i$ choose a vector $v_i$ orthogonal to all the other rows of $A$, using these other rows alone, with some entry indivisible by $\pi$. Solve over the fraction field, clear denominators and divide out common powers of $\pi$. This division terminates since a nonzero integer coefficient vector cannot be divisible by all powers of 2. In the affine case at least one **mask** coordinate of $v_i$ is indivisible by $\pi$, since every other row has last entry one and there is at least one other row. The homogeneous case includes $m=1$.

Call a matrix bad if some $A_i v_i$ vanishes modulo $\pi^r$. The conditional probability of this test for row $i$, given every other row, is at most
$$
 \alpha=\begin{cases}2^{-98}&r=128,\\ 2^{-129}&r=640.\end{cases}
$$
Fix the other coordinates of this row. Two values of the remaining mask meeting the test must coincide modulo $\pi^r$ by primality, as in [rowTest](Response.lean). Modulo 2 this fixes all support bits and hence one of $2^{98}$ equally likely supports. Modulo $2^5$ it also fixes every sign, hence one of $2^{129}$ masks.

On a good matrix, any specified list tuple determines the chosen readable S1 entries. If two compatible inputs differ at such an entry, take the difference vector on a lane where this happens, including any difference of offsets. The relevant S1 entries lie in $[-4,3]$. A nonzero difference there has a coefficient of magnitude at most seven, so the common $\pi$-valuation $a$ of the vector, meaning the minimum across coordinates, is below 384. Write the difference as $\pi^a z'$ with $z'_j$ indivisible by $\pi$. Matching digits force
$$
 A(\pi^a z')=0\bmod\pi^{384+r},\quad\text{hence }Az'=0\bmod\pi^r.
$$
Choose $w$ orthogonal to every column except $j$, normalized as above with some $w_i$ indivisible by $\pi$. Then $w^TA=t e_j^T$. Multiplying by $z'$ shows $\pi^r\mid t$. Next $w^T A v_i=w_i A_i v_i$ is divisible by $\pi^r$, implying the row test at $i$. This contradicts goodness. The [testCollision proof](Response.lean) treats both cancellations, including the case $t=0$. No matrix inverse modulo 2 is needed. One matrix works for all lanes and readable positions.

### Integrating the bad-matrix term

Given setup $U$ and the frozen masks, let $p(U)$ be the one-draw event probability and $g(U)$ the probability of $m$ hits with a good matrix. For each row $i$, condition on the other $m-1$ rows hitting. Their joint mass is $p(U)^{m-1}$. The row test costs at most $\alpha$ before any requirement on the remaining draw. Union gives
$$
 p(U)^m\le g(U)+m\alpha p(U)^{m-1}.
$$
For any fixed good matrix there are at most $2^{m\ell}$ hit tuples. Each determines one chosen input pattern of setup mass at most $2^{-H}$. Therefore $E_U g(U)\le 2^{m\ell-H}$. The previous inequality implies $(p(U)-m\alpha)_+^m\le g(U)$. Jensen gives
$$
 \boxed{E_U p(U)\le m\alpha+2^{\ell-H/m}.}
$$
See [repeatedMass](Response.lean). This placement of the row-test term keeps it outside the $m$-th root. The calculation holds for every fixed value of the frozen masks, so we can integrate them too. In particular no hypothetical repetitions are sent through Fiat–Shamir or added to the prover.

## Finding enough input entropy

There are three choices. The [finite checks](coverage.py) make the decision from $h,D$ and the fixed root geometry, before the mask experiment. Set $B=\ell+130$. We need $H\ge m B$.

### One image

Take a T0 row attaining $h$. Recover the single S1 row it touches, with an unknown offset, using $m=2$. Its $h$ readable slots specify $8h$ digit planes across $g(h)$ groups, all in this one uniform raw image. There are at most $8^{256(11g(h)-8h)}$ completions and $q^{256g(h)}$ raw strings. Thus we can take
$$
 H=C(h)-1,\qquad C(h)=256(24h-g(h)).
$$
The one bit pays for changing a power of $q$ to the corresponding power of $2^{32}$. Even $(2^{32}/q)^{190464}<2$ by Bernoulli’s inequality. We use the same allowance for the following counts.

### All readable rows

Vary all masks on rows with a live T0 contribution at a readable position. The offset is known, and $m$ is bounded by the number of such rows allowed by the geometry at the given $h$. The observations $z$ have $q^D$ equally likely values. For a specified recovered pattern, an intersecting piece with $n$ touched and $e$ readable slots leaves at most $2^{L(n,e)}$ completions, where
$$
 L(n,e)=256\min\{32g(n),\,3(11g(n)-8e)\}.
$$
This follows by either counting every raw word or filling the missing base-eight digits. Multiplying the counts over all pieces is an upper bound even with repeated images. Use the sum $L$ over every geometrically possible piece with $e\le h$, including unreadable ones. Then $H=32D-L-1$ suffices.

### Two images or a common factor

The previous choices leave a small interval for $h=10$ in blocks whose first position lacks the low plane. Examine the active pieces with at least eight readable slots.

* If two T0 row vectors are independent in **both** large field factors, the corresponding raw products are jointly uniform. Recover their one or two S1 rows with an unknown offset using $m\le3$. Keeping eight readable slots at the appropriate end of each gives $H=2C(8)-1$.
* Otherwise every pair of these nonzero vectors agrees in at least one of its two projective classes. They must all agree in a common factor by [commonFactor](Response.lean). A nonzero short entry ensures both components are nonzero. Use the all-readable-rows experiment. Choose the image attaining $h=10$ as an anchor. It has $g(n)=8$, so paying for its completion fixes all its raw words. This fixes a component throughout the common projective class via known ratios. A piece with eight or more readable slots gives at least five complete native groups. One complete half and one known factor determine the whole image, since the opposite component projects injectively onto either half. Every other rich piece can be reconstructed using a contiguous half of its complete groups, taking the prefix or suffix half as appropriate. At most the largest individual loss in this family has to be retained. Over all potential rich pieces this saves at least $S$ relative to the pessimistic budget $L$, where $S$ is their total potential loss minus the largest potential loss. Absent rows cost zero. This gives $H=32D-L+S-1$.

The check only invokes the common-factor route at $h=10$. There $L=607232$ and $S=147456$. The complete calculation in [checks.log](checks.log) uses the single-image choice through $D=58194$, the two-image or common-factor choice for $58195\le D\le62397$, and the all-rows choice from $D=62398$ onward. This is a sufficient rule. The numerical cases include rank combinations that may be unattainable.

For every $h$ the checker sums the maximum number of observed words, shifts, readable rows and losses over the permitted pieces. For each interval on which $v$ is constant it checks the smallest $D$, where the all-rows bounds are weakest. [The controls](controls.py) also scan each integer individually and reconstruct the placement starting from root indices. Increasing the requested number of rows by one leaves a gap for each layout under this method. That is a limit of these estimates.

## Integrating the eight blocks

For each block the list argument bounds the one-proposal mass of nonzero source, local passage and rank failure by $44\alpha+2^{-130}$. We never assume that the masks are uniform after passing. On local good fibers the tuple of selected images is uniform by translation, with zero source handled separately. To use that statement, keep only the observations and restrictions of the current block before integrating. The rank exceptions across the eight blocks have total one-proposal mass at most
$$
 u_Z=88\cdot2^{-98}+264\cdot2^{-129}+8\cdot2^{-130}.
$$
Use $u_0$ from the [earlier 108-image calculation](../frequency/argument.md#probabilities-after-first-passing-selection). Apply the [density comparison through L2](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) to events of selected values and fresh coins jointly with reaching L3. Stops outside these events can only decrease their mass. The coefficient-search multiplier is at most $1.009$ and the word law is exact in the ideal setup experiment. This gives $1.009(u_0+u_Z)<2^{-91}$ for the rank and activation exceptions.

### Energy and price tests

Let $J$ denote reaching L3. Use nine ten-image blocks, eight triples and six pairs selected as above and in the previous proof. For each group of $N$ images use the [balanced-digit tilt](../frequency/argument.md#energy) at $x=1+a/65536$. The [two exact checks](tails.py) include the factor $(2^{32}/q)^{128N}$ for passing from uniform words to independent balanced digits.

| $N$ | Groups | Energy cap | $a$ | Tail per group on local good fibers |
|---:|---:|---:|---:|---:|
| 10 | 9 | 427,000 | 207 | $2^{-95}$ |
| 3 | 8 | 139,000 | 378 | $2^{-98}$ |
| 2 | 6 | 96,000 | 453 | $2^{-95}$ |

For $E$ the sum of the 126 selected image energies,
$$
 \Pr[J\land E>5531000]
 \le1.009\left(u_0+u_Z+15\cdot2^{-95}+8\cdot2^{-98}\right)<2^{-90}.
$$
The 18 new images alone contribute at most 854,000 outside a joint event below $2^{-90}$. One may use the sum of the corresponding numbers of smallest energies per block for this statistic. The [previous $2^{-192}$ guarantee](../frequency/README.md) on its original 108 images and threshold remains separately available.

For [the two price plans](../retained/argument.md#charging-low-and-image-deviations-separately) keep the designated images, without sorting by energy. The full plan includes all 23 selected blocks. The mixed plan omits blocks 0 through 5, so it covers 17 selected blocks with 112 images. Use the common cutoff 7,616 for 1,008 cells and the existing plan-specific block allowances. The upper moment factors for omitted cells are at least one. For $p_0$ the balanced-digit cell tail above 7,616, the joint probability of reaching L3 and failing at least one of these image tests is at most
$$
 1.009\left(u_0+u_Z+\frac{q}{q-99\cdot1280}
        (1008p_0+40\cdot2^{-34})\right)<1.21\cdot10^{-8}.
$$
The combined [two-score calculation](../frequency/argument.md#image-price-tests) already charges the full proposed block counts. Adding the new rank exception to its unrounded total retains the bound
$$
 \Pr[J\land\text{exhaust L3 coefficient attempts}]
 \le\Pr[J\land V_{\rm mixed}>1080000000\land V_{\rm full}>150000000]
   +8.96324\cdot10^{-7}.
$$
This uses the original block allowances and zero deviations for omitted entries. As before, one can omit whole offers afterward. This argument increases the coverage available to the scores. It does not show that the scores pass for every honest history. The remaining 174 images in the full plan, the response and partial-opening costs, and the L4 distribution still need control.
