# Two interiors and two retained endpoints at rank two

This covers the remaining difference-two case of the [minimizing contraction](quotients.md). Both interiors $I,J$ are active on both signs. The rank on each sign is one. Put $n=1024$. Each whole interior is uniform on $2n$ words and determines all other varying products. If an endpoint uses just one sign, fixing it leaves the [one-sign tests](quotients.md#nonmonomial-triples-on-one-sign). Here both endpoints $E,F$ use both signs. Constants in all maps are arbitrary. Work on the uniform affine law after the active multipliers are fixed.

Each retained endpoint is a sum of two nonzero field multiplication maps on the $n$-word components. Write
$$
 \dim\operatorname{im}(E,F)=n+r,\qquad 0\le r\le n .
$$
Thus the joint kernel $K$ on $I$ has dimension $n-r$. With $F$ fixed, the remaining directions on $E$ have dimension $r$, and conversely. Each of these latter two spaces has a prefix and suffix pivot set by [the common graph argument](theorem.md#common-pivot-positions). Indeed with $E=A x+B y$ and $F=L x+M y$ they are images of $A L^{-1}-B M^{-1}$ and $L A^{-1}-M B^{-1}$, respectively.

We use the [two-block inequality](ranks.md#the-last-average-for-two-targets). For one target, remove $d$ groups with shifts giving uniform marginals on each of its two coordinate blocks. Put all remaining nontarget factors in a last group, leaving directions $U$ on the target. After those $d$ differences, condition on the last group, take absolute values and apply Cauchy–Schwarz. This gives $|b|^{2^{d+1}}\le C_f(U)$ in the notation there. The two-block inequality bounds $|b|^{2^{d+2}}$ by the product of $M_{d+2}$ on any independent set of coordinates of $U$. With two targets on a union of product cosets the same power pays for the product of both estimates. In particular a shift need not set both blocks independently.

## At least 600 joint kernel pivots

Suppose $r\le424$. Write $I_+=C J_+$ and $I_-=D J_-$ for the two sign variations. First handle the case where $I$ is a scalar times a cyclic shift of $J$ modulo $X^{2n}+1$. The [aligned pair estimate](../jointline/README.md) applies with $E,F$ as the shared constraint. By the [three-interval lemma](ranks.md#three-cyclic-intervals-of-pivots), 600 pivot coordinates on $K$ can be chosen in at most three cyclic intervals.

Otherwise use $I$ as a single target. We split $J$ into two groups giving uniform shifts on each of two blocks of $I$. Put both endpoints together in the last group. Here are the two splits.

* Suppose $C=cX^a,D=dX^b$ with $0\le a,b<n$. Use the low and high halves for both $I,J$. Holding either half of $J$ fixed, the maps to the halves of $I$ are nonzero scalings of $C+D$ and $C-D$ as matrices on scalar coefficients. If $a=b$, singularity would require $c=\pm d$, precisely the aligned case since $X^n$ acts by opposite scalars. Otherwise put $g=\gcd(n,a-b)$. The permutation of $D^{-1}C$ has cycles of length $n/g$, an even integer. On each cycle the product of weights is
$$
 \pm(c/d)^{n/g}\sigma^{(a-b)/g},\qquad \sigma^2=-1 .
$$
Indeed the net number of wraps is $(a-b)/g$ and the two sign conventions differ only by a minus sign per wrap. This product is a nonsquare since $q\equiv5\bmod8$, $-1$ is a square and $\sigma$ is a nonsquare. It cannot be the even power of $1$ or $-1$. Thus both maps are invertible.
* Otherwise use the least of the two [dyadic levels](quotients.md#nonmonomial-triples-on-one-sign), denoted by $m<n$. Exchange signs if needed so $C\in G_m\setminus G_{2m}$. Split the target $I$ into two blocks according as the coefficient index modulo $2m$ lies below $m$ or not, with both siblings in each block. If $D$ also has exact level $m$, use the same split on $J$. On each sign the free class maps bijectively to either output class by the [two-coordinate formula](../residualrank/split.md#every-nonzero-endpoint-increment). A monomial prefactor permutes residues modulo $m$, interchanging the two classes on some residues. Each of the four entries of the two-coordinate formula is invertible, so this does not matter.

  If $D\in G_{2m}$ instead, use the two whole halves of $J$ as groups. After fixing either one, both component variations are nonzero scalar multiples of a common free vector. For a prescribed target block, $D$ uses exactly one of the two input classes at each residue modulo $m$ and maps them bijectively to the required minus coordinates. Use these inputs first. The complementary classes have no effect on those minus coordinates and set the required plus coordinates bijectively through $C$. This sets the two siblings simultaneously.

Use $d=2$ and 600 pivots on $K$. The order-four pointwise bound only reads the corresponding 600 octets.

## At least 425 endpoint pivots

Suppose $r\ge425$. If both interiors and both endpoints are monomial multiples of one another on each sign, the [list estimate](../monomial/README.md#a-list-of-affine-directions) applies with six halves and two large dimensions. Otherwise there is a sign and an endpoint, say $E$, for which the triple $I,J,E$ has a nonmonomial ratio. Use the largest $m$ for which all its ratios belong to $G_m$ on this sign. Partition by $G_{2m}$.

If the triple has two classes, the singleton is the target. Use two groups for the other class, with the monomial permutation included. These are the [merged input groups](quotients.md#nonmonomial-triples-on-one-sign).

* If the singleton is $E$, either shift sets either 512-word class of $E$ freely on the chosen sign. Use the single-target inequality with $d=2$ and $F$ as the last group. Keep 425 independent coordinates on $E$ with $F$ fixed.
* If it is an interior, use the [one-sibling selection](quotients.md#difference-one) on 512 positions for the kernel of $F$. This gives an ordinary four-group test, counting the unused interior words and $F$ separately.

It remains to treat three classes. In this case $I,J$ themselves have ratio of exact level $m$. Repeat the triple test with $F$ on the same sign. Two classes at its own level have just been covered. For three classes the level must also be $m$, since the $I,J$ ratio has that exact level. Consequently each endpoint has exact level $m$ relative to each interior.

Use both endpoints as targets. For each interior form two groups by the index classes modulo $2m$, keeping its siblings together. With any one group fixed, vary the remaining input class on the chosen sign alone. Its shift on either endpoint has a uniform marginal on each of the two output classes, by the same four nonzero entries used above. No common choice of monomial prefactor is needed for the two endpoints. After these four groups the joint endpoint law splits into uniform product cosets of the directions on $E$ fixing $F$ and those on $F$ fixing $E$. Keep 425 pivots in each target. This bounds $|b|^{64}$ by a product of 850 ordinary sixth moments.

## Prices

Use [matched-octet orthogonality](../faces/README.md#matched-setup-entries) after dropping the test indicator on the original tape. Truncate any prefix and suffix pivot set to its first 425 positions. Its two lengths cost at most $(n+1)^2$ choices. The powers on the right involve only the pivot octets, so the splits and preliminary contractions cost no further choices.

| Test | Order | Word factors | Choices at most | Mean below |
|---|---:|---:|---:|---:|
| Unaligned interior | 4 | 600 | $7\cdot2^{58}$ | $2^{-232}$ |
| One endpoint | 4 | 425 | $2(n+1)^2$ | $2^{-166}$ |
| Both endpoints | 6 | 850 | $(n+1)^4$ | $2^{-107}$ |

The aligned case costs $2^{-105}$, and the sibling and all-monomial cases use the previously priced families. [The finite controls](two.py) verify the prices, the two interior splits on small fields, the role of the opposite wraps and the simultaneous endpoint test. The [two-block controls](rank_tests.py) check the last averaging step.
