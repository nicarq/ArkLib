# Average over earlier products after fixing the reused row

Use the [window and comparison rules](README.md#tests-before-observing-the-target). The tape entries $U_K$ need not be fresh after observing $z$. The following argument pays for every possible conditional law under the **unconditional** uniform tape. This allows even a row completely determined by $z$.

## A finite moment estimate

First fix $K$ and a single possible affine law $C$ for the retained scalar words on a nonempty set of products. Other products can be held fixed. Let $D_C$ be the scalar dimension of $C$, with $D_C\ge1024d_C$ and $d_C\ge1$. For a nontrivial additive character of one small output define
$$
 b_C(u)=\mathbb E_{y\in C}\chi(\langle u,s(y)\rangle).
$$
Here $s$ packs the chosen products at their actual positions with zeros elsewhere. Fixed products outside the set contribute a phase of modulus one. Select $D_C$ pivot words for $C$. In this calculation they are independent uniform field words. The other words may depend arbitrarily on the pivots.

Take $k=16$ or $128$. Expand the $2k$-th power of the absolute value over two independent $k$-tuples of $C$. In the average over uniform $u$, the terms vanish unless the sums of their packed digits coincide. Indeed each packed coefficient has absolute value at most 16. In a difference of sums it is at most $32k$ and $2(32k)^2<q$. By [shortness](../carry/argument.md#local-linear-observations) a nonzero small entry in the difference is a unit. Varying its uniform multiplier then gives zero character average. This works for characters supported on just one field factor.

The [packing](../law/prefix.hpp#L10) is an invertible signed sum and difference map. Digit-sum differences have magnitude at most $15k<q$. Equality therefore forces equality as integers at every pivot digit. Shifting each digit by eight preserves equality. Let
$$
 c_k=[x^{15k}]\, (1+x+\dots+x^{15})^{2k}.
$$
This counts pairs of $k$-tuples of digits with equal sum, by reflecting the second tuple. The eight digits of a uniform scalar form an injection into the grid. Count on the full grid, retaining the exact $q^{2k}$ denominator per word. The result is
$$
 \mathbb E_u |b_C(u)|^{2k} \le
  (c_k^8/q^{2k})^{D_C}<2^{-m_kD_C},
 \qquad m_{16}=48,\quad m_{128}=60.
$$
[The integer computation](bounds.py) uses inclusion and exclusion. [The second computation](controls.py) uses direct convolution and a sum of squares. No independence of the eight digits of one word was used.

For a family of at most $2^A$ labels of a given shape, the probability of **any** bias above $2^{-256}$, over all those laws and all nonzero output characters, is at most
$$
 2^{A+4096+512k-m_k1024d_C}. \tag{1}
$$
Group by actual scalar dimension when applying [liftedTail](Reverse.lean). The common domain for a shape of dimension $D_C$ is $F^{D_C}$ in pivot order. The functions of this domain and their complete packed sums can vary with the label. The same injection into the grid works in all labels. A bad entry can choose its own label. [An exact field-seven example](controls.log) shows why a single fixed-label probability is unsafe.

## Short columns

Suppose the conditional slice law is the image of the nine-row matrix $B$ on free $X$. Write $x,y$ for the ranks of its two column spaces over the large component fields, $t_C=x+y$. The projected scalar dimension satisfies the [slice bounds](../frequency/argument.md#observations-and-ranks)
$$
 t_C\le 2d_C,\qquad t_C\le d_C+2.
$$
If $t_C=2d_C$, the interior rank is zero on both factors, so only the two endpoint rows are needed. Let $N=2$ in that case and $N=9$ otherwise.

We count column spaces. Choose actual columns successively that increase rank in **both** factors until none exists. If there are $l$ such columns they cost at most $6144Nl$ bits since a short entry has $8^{2048}$ possibilities. Each further column completing the first basis must lie in the original $l$-span on the second factor. Record it there using $l$ pivot entries determined by that span. One projected entry identifies its entire short preimage by shortness. The same argument completes the second basis. Coordinates of the columns in the original matrix are unnecessary. This gives
$$
 A=6144l(N+t_C-2l).
$$
These two spaces determine the image and its uniform law, including the retained endpoints. The underlying tape can pick the matrix. This count extends the [earlier short-column argument](../historymass/images.md#paying-for-the-choice-of-subspace).

For $k=16$, [homogeneousBudget](Reverse.lean) gives $48\cdot1024d_C-A\ge24\cdot1024$. Thus (1) is at most $2^{-12288}$ per shape.

## Affine images

After fixing $z,U_K$, the nine whole products are uniform on a product of two affine spaces over the large fields. Conditioning on any other whole products preserves this form. To count the law on a chosen subset, let $i$ be the number of interior rows and $e$ the number of endpoints in the subset. In one sign let $f$ be the rank of the interior projection and $u$ the additional rank on its kernel. The full rank in that sign is $x=f+u$. Write $g,v,y=g+v$ for the other sign. Always
$$
 D_C\ge1024(f+g+\max(u,v)).
$$
Indeed the interior gives $f+g$ whole units and either single sign embeds injectively into the retained halves of the endpoints. This also applies to a smaller subset of the nine rows.

An affine $f$-space in the interior is a graph on $f$ pivot coordinates. It takes $(i-f)(f+1)$ field elements to specify its slopes and offset. Among the endpoints choose $u$ more free coordinates. Each of the other $e-u$ coordinates is an affine function of the $f+u$ pivots. The cost for this sign is therefore
$$
 C(f,u)=(i-f)(f+1)+(e-u)(f+u+1).
$$
Counting both signs gives $A=32768[C(f,u)+C(g,v)]$, excluding pivot choices, which enter the final union. The offset cost includes arbitrary shifts induced by the past. No short generators are required.

For the full window with $x+y\ge15$, [fifteen](Reverse.lean) shows $60d_C-32[C(f,u)+C(g,v)]\ge72$. Apply (1) at $k=128$ to get at most $2^{-4096}$. The difficult ranks are seven and eight, with an additional rank of one at the endpoints on each side. Counting all nine coordinates without separating the interior would lose the margin in that case. With $x+y\ge16$ the coarser [affineBudget](Reverse.lean) already suffices at $k=16$.

## Smaller parts of the window

After choosing a nonempty subset from $J$ using $z$, condition on the whole products outside it as well as $z,U_K$. Use the subset if either of these holds, with $d_C=\lfloor D_C/1024\rfloor$,
$$
 48d_C-32[C(f,u)+C(g,v)]\ge16
 \quad\text{or}\quad
 60d_C-32[C(f,u)+C(g,v)]\ge72 .
$$
The bounds correspond to $k=16$ and $128$. The direction of the conditional law depends only on the linear maps, hence can be tested before observing the values. The chart count includes every offset, so the good-tape guarantee works for every value of those outside products. Their constant phase disappears from the norm by [splitOff](Reverse.lean).

In particular if a single product has a free direction on either sign keeping the others fixed, use that product alone. For a whole interior product with only one free sign the other sign costs one field element. For an endpoint with only one free sign, the retained half is already uniform. The first test suffices in both cases.

## Simultaneous bound

There are at most 60 block and row choices, $2^9$ live-row masks, $2^9$ subset masks, $2^{18}$ choices of the two sets of pivot coordinates, $10^2$ whole-rank pairs, $3^2$ endpoint-rank pairs, 10 values of $l$, 16,385 scalar dimensions and four test types. The product is below $2^{80}$. Choosing the layout also fixes which coordinates of $U$ are averaged. A uniform unconditional tape has the right marginal on each such set separately. Summing (1) gives a bad-tape probability below $2^{-4016}$, even if the actual laws and the selected layout depend on that tape. The [other direction](README.md#the-forward-test) has its own exceptional event.
