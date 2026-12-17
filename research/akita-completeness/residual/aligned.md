# Two early images from aligned response words

## What the test proves

Use the [original experiment and admission rules](../overlap/argument.md#statement-and-scope). Fix one admitted root and ordinary query independently of the ideal paged setup and honest draws. Write $J$ for reaching L3. On a root satisfying the two tests below,
$$
 \Pr[J\land E_{15}>427000]<2^{-94},\qquad
 \Pr[J\land E_{136}>5958000]<2^{-89}.
$$
The energies use the ten T2 images of block 15 and their union with the [older 126 images](../foldlaw/README.md). The proof uses the [same observation process](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block), [corrected radices](../reference/model.py), proposal counts and 73,231-byte transcript.

Let $R_d=\mathbb F_q[X]/(X^d+1)$ for $q=2^{32}-99$. Work separately in each of the [two field factors](../frequency/argument.md#observations-and-ranks) $K$ of $R_{2048}$, of degree 1,024. All index ranges include both endpoints. The root digit matrix $M$ has 1,024 rows and 2,560 columns. A scalar matrix has constant polynomials at every entry. The general case allows arbitrary admitted digit polynomials.

## Two tests before sampling

1. In **each factor**, require rank at least 75 on the 84 columns numbered $0,\ldots,41$ and $128,\ldots,169$. A more precise test using the local rows is given below.
2. For each $a=0,\ldots,9$ put
$$
 J_a=64a+\big(\{28,\ldots,35\}\cup\{52,\ldots,59\}\big),\qquad
 L=\{1408,\ldots,2559\}.
$$
Define $m_a$ by summing the rank increases $\operatorname{rank} M[:,L\cup J_a]-\operatorname{rank} M[:,L]$ over **both** factors and adding ten when $a<4$. Require these upper bounds.

| Root entries | Row 0 | Rows 1 through 9 |
|---|---:|---:|
| Scalar | 19 | 22 |
| General | 15 | 18 |

The extra ten allows all five early whole products in both factors. Those products use only columns below 256. The test needs neither a condition on the pattern of nonzero digits nor repeated root rows. Full rank in the first test alone does not imply the second.

## Why the first test gives independent early images

Start with one L0 proposal. The six balanced base-eight digits of each integer response $Z_k$ fill positions $6k,\ldots,6k+5$ on a passing proposal. The linear map
$$
 D(v)_k=\sum_{\ell=0}^5 8^\ell v_{6k+\ell},\qquad k=0,\ldots,41
$$
acts on the first 256 addresses of any whole-product multiplier. As $3\cdot256=6\cdot128$, this map sends $S_1[0]$ to $(Z_k)_{k<42}$ and $S_1[3]$ to $(Z_{128+k})_{k<42}$. See [align](Aligned.lean) and the [archived response assembly](../moving/history.hpp#L96) with its [radix correction](../reference/model.py).

To analyze row $a$, let
$$
 I_a=\{128b+\lfloor j/11\rfloor:0\le b<8,\ j\in J_a\}.
$$
These are precisely the candidate root images used to specify the local B0 multipliers. There are [16, 24 or 32 such rows](aligned.log). Apply $D$ to the first 256 entries of each row of $M[I_a,:]$. Let $H$ be their span, $r=\dim H\le32$, and $\pi:K^{42}\to K^{42}/H$ the quotient map. Write $d=42-r$. Since $D$ followed by $\pi$ kills these root rows, independence of the two projected responses implies independence of $S_1[0],S_1[3]$ modulo the original local rows.

For a *formal* mask vector $u\in K^{1024}$ consider the linear map
$$
 u\longmapsto \big(\pi((u^TM)_{{0:41}}),\ \pi((u^TM)_{{128:169}})\big).
$$
Its image $P$ has dimension at least $75-2r>d\ge10$. Quotienting each coordinate can remove at most $r$ dimensions. [residualDim](Aligned.lean) checks the numerical implication. The sharper input test can simply check $\dim P>d$ for each $a,K$. More generally one explicit formal input yielding independent entries suffices.

**Why a nonzero minor exists.** In any subspace $P\subseteq K^d\times K^d$ of dimension greater than $d\ge2$, each coordinate projection has a nontrivial kernel. Take $(p,0),(0,q')$ in $P$ with $p_i\ne0$ and $q'_j\ne0$. Suppose all pairs in $P$ had every two-by-two minor zero. For $(x,y)\in P$ with $x_j=y_i=0$, compare its minors with those of $(x+p,y)$ and $(x,y+q')$. The differences give $p_i y_k=0$ and $x_k q'_j=0$ for every $k$. Thus $(x,y)\mapsto(x_j,y_i)$ would be injective, an impossibility in dimension greater than two. See [pureVector and existsMinor](Aligned.lean).

Fix one such minor in advance. Its entries are linear in the same 1,024 masks, so the determinant is a nonzero polynomial of total degree at most two. The formal input proves nonvanishing and need not be an honest mask vector. In one field factor, a stride-32 embedded mask is injectively encoded. Indeed differences have coefficient magnitude at most four. In each pair separated by 1,024 a projected collision implies the sum of the squared differences vanishes modulo $q$, hence both differences vanish. By the [unfiltered L0 stream](../refs/stream.rs#L10) and [mask width](../mixed/argument.md#reading-a-mask-from-low-bits) each projected mask is uniform on an alphabet of size $2^{128}$. Different masks use independent bits. No independence between the factors is required.

[maskMinor](Aligned.lean) specializes Mathlib's Schwartz–Zippel inequality to the determinant of four linear forms, with a witness of nonvanishing over the ambient field. It bounds the probability of zero by $2/2^{128}$ for the entire proposal. On a pass the recombination identities hold, so the joint mass of a pass and any failure of independence is at most $40/2^{128}$ by a union over ten rows and two factors. This reasoning never samples new masks after conditioning on a pass.

## Counting on the shared tape

Fix proposed coins off that exception and retain a passing first proposal. Conditional on **only** $T_0[I_a]$, the pair $(T_1[0],T_1[3])$ is uniform in $R_{2048}^2$. In each field the two functionals map the kernel of the local root observation onto $K^2$ by the independence just proved. Recombine the two factors and use equal fiber sizes. The 16 addresses of $J_a$ multiply exactly the packed digits of these two images. Every raw pair has conditional mass $q^{-4096}$.

Use the [bad pullback test](../fifteen/argument.md#the-two-raw-readouts) for the actual ten-output map after *all* earlier observations. Select a nonzero output functional at row $a$. Restrict its equality to $J_a\cup L$. No other output acts there, and the left hand side vanishes on $L$. The binary products use only addresses below 32. The eight B0 and one D0 products use only addresses below 1,408. Thus their multipliers on the restriction are fixed by the selected local root images, the root and the coins. In particular they require no other image on $L$.

For the whole observation space $W$ on this restriction, its subspace supported on $J_a$ has dimension at most $1024m_a$. This is rank-nullity on the restriction to $L$, with the five early products added where applicable. It is stable under simultaneous negacyclic shift by 64, so its intersection with the paired space for one active small factor has dimension at most $512m_a$ by [shift separation](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank).

Enlarging $W$ by the ordinary products adds at most $c=9\cdot511=4599$ dimensions, plus 2,047 for the root response quotient in the general case. This remains an upper bound on the *increase* after restricting to functionals supported on $J_a$, then intersecting with a paired space if needed. Indeed the quotient of the new intersection by the old one injects into the quotient before intersection. This handles an ordinary root quotient whose contribution on $L$ cancels a nonzero whole-product contribution there. See [rowIncrement](../retained/RowSpace.lean). Neither component is separately assumed to vanish on $L$.

At $a=0$, addresses 28 through 31 can also see the first binary product. As in the [boundary calculation](../fifteen/argument.md#why-a-bad-pullback-forces-a-short-list), allow $b=8192$ unknown bits and $s=255$ ordinary coordinates. Use $b=s=0$ elsewhere. Take a union over *all* these bit patterns. No conditioning on their actual value is used.

The [packing and list count](../planes/projection.md#projecting-before-conditioning) now gives the following per-row bound for a bad pullback, before first-passing transfer,
$$
 2^b q^{-4096}\left(q^{128}16^{1024m_a+c+s}
                 +2q^{64}256^{512m_a+c+s}\right).
$$
The necessary event depends only on the two uniform images and the selected local root images. The calculation makes no claim about uniformity after conditioning on the other retained products. [Exact integer comparisons](aligned.py) give less than $2^{-2118}$ per row for the displayed caps. One extra unit at the row-zero cap pushes this particular estimate above $2^{-90}$. One extra unit at the regular cap gives a bound above one.

On good fully observed fibers the ten outputs are uniform by affine surjectivity. Apply the [ten-image moment, comparison for first-passing draws and previous 126-image bound](../fifteen/argument.md#cost-at-the-original-parameters). The total charge is at most
$$
 2^{-90}+1.009\left(2^{-95}+40\cdot2^{-128}+10\cdot2^{-2118}\right)<2^{-89}.
$$
The same expression without $2^{-90}$ is below $2^{-94}$. This is a joint tail bound. It does not bound the entire L3 rejection probability.

## Dense roots with distinct rows and columns

The [constructor](aligned.py) starts with the all-ones column $u$ of height 1,024. Its first 1,024 columns are $u+e_i$, so their matrix is invertible since $1025\ne0$ in the field. All 84 selected columns are independent. Choose a stride $s$ of four or eight. In the suffix from 1,408 include $u$ and $u+2e_i$ for every $i<640$ not divisible by $s$. Fill the remaining positions from 1,024 onwards with distinct $u+e_i+e_j$ using $640\le i<j<1024$. Every entry is nonzero and all rows and columns are distinct.

The columns from 640 onward span $u$ and exactly the indicated coordinate directions plus all directions 640 through 1,023. Their rank loss per factor is $640/s-1$. Thus the [earlier global test](../fifteen/argument.md#rank-test) cannot hold even with its largest right hand side of 80. For $J_a$ there are only $16/s$ positions whose columns are absent from the span of $L$. This gives $m_a\le18$ on the first four rows and $m_a\le8$ elsewhere at stride four. At stride eight these bounds are 14 and 4.

At stride eight one can multiply entry $(i,k)$ by $X^{i+k}$ in $R_{2048}$. These are invertible row and column scalings and preserve the ranks used in the two tests. Every resulting coefficient is bounded by three in magnitude, including when a monomial wraps. Each reconstructed word has magnitude bounded by $3\sum_{\ell=0}^4 128^\ell<q/2$, so the five digits are admitted. This produces a nonconstant polynomial family. The [C++ replay](history.log) exercises the **scalar** stride-eight fixture, including all 84 response identities and the 16 packed source groups. The nonconstant extension is an algebraic argument.
