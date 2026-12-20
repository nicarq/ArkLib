# Every rank-eight direction has an honest comparison

Fix a residual position in one of the six windows, with the observations and rank conventions of ArkLib research revision bb6b6699e62c8eff258f879c5868e3b03209b3de, residualrank/README.md. This argument changes only the estimate. It leaves the honest prover and proof size unchanged.

## Statement

Use the two fields $F[X]/(X^n-\sigma)$ with $n=1024$, $\sigma=\pm i$, $i^2=-1$, and $F=\mathbb F_q$, $q=2^{32}-99$. On the uniform affine fiber after $z,U_K$, omit constant whole products. Each remaining interior has two retained halves and each endpoint one. Let $E$ index these products, $h(I)$ count retained halves of a subset $I$, and $\rho(I)$ sum its whole ranks on the two components. Write $t'=\rho(E)$.

**A positive-rank miss now requires**
$$
 2(t'-\rho(I))<h(E)-h(I)\qquad\text{whenever }\rho(I)<t'. \tag{1}
$$
In particular $t'\le7$. This statement holds outside the counted exceptions, with a new comparison fee below $2^{-40}$ in the L3 bound. It covers all inputs, including arbitrarily dependent earlier images. It makes no claim that ranks one through seven have small total cost.

The strict reverse inequality already qualifies by affine/bases.md. Equality with positive remaining rank is the new case. Fix all whole products in $I$. Continue to use the old tests if they apply, including a free component and the endpoint comparison in residualrank/split.md. After each exposure, products that become constant can be included in $I$. If this deletes any further slots at equality, the earlier strict reverse inequality applies. Otherwise the quotient satisfies $h(E)=2t$ where $t$ is now the remaining rank. If some proper nonempty subset has $2\rho(I)=h(I)$, contract it by the same operation. Iterate. This terminates with positive rank and
$$
 2\rho(I)>h(I)\quad\text{for every proper nonempty }I\subsetneq E. \tag{2}
$$
Indeed a strict violation gives the earlier comparison after conditioning on that subset. Every choice uses only linear directions and the earlier observations. When fixing additional products, all offsets below can vary arbitrarily.

Write $k$ for the number of remaining interiors and $e$ for the number of remaining endpoints. Necessarily $e=0$ or $2$, and $t=k+e/2$. No interiors leaves the previous endpoint result. A single product uses the previous free-component test. For all other cases every interior is active on both signs by (2). The projection onto that whole interior is onto its $2n$ scalar words, because the two signs vary independently.

## At least three interiors

Two interiors cannot be parallel on both signs by (2). At most two interiors have a common parallel row on both signs, since each endpoint covers at most one. Choose an interior without such a partner and target its first $n$ words. Give its other $n$ words their own group. Holding that group fixed leaves the target free.

Partition the remaining rows into at most four groups, two per sign. Each group must leave the chosen interior free on its assigned sign. For a set $J$ of other rows let $a,b$ be the ranks after quotienting the two sets of forms by the chosen interior on their respective signs. As in residualrank/split.md, replace any originally zero form by its own new independent coordinate on that sign. An independent set on that sign then leaves the target free by translation on that sign alone.

For $l=|J|>0$ we have $a+b\ge1$ by absence of a common parallel. If the set formed by adding the target row is proper, (2) gives $a+b\ge l-1$, since there are at most two endpoints. Thus $2a+2b\ge l$. For all other rows together, $a+b\ge t-2$ and $2(t-2)\ge k+e-1$ since $k\ge3$. The independent-choice argument in affine/bases.md with two copies of each quotient space gives the partition. The [five-group estimate](cubes.md) applies.

## The split used in the small cases

Suppose a varying input interior projects on one sign to a free element $x$, and the output on that sign is $\lambda x$ up to a constant with $\lambda$ nonmonomial. A retained output half is scaled by a nonzero scalar when only this sign varies. Use the two input groups from residualrank/split.md. Both halves of the input interior vary by scalar multiples of the same representative. Put matching positions from both halves in the same group, including the permutation from the common monomial removed in the split. For each of those two groups, translations of the selected sign alone can set the target while fixing that group. The target consists of 512 scalar words in a retained output half, with indices modulo $2m$ less than $m$ for one of ten fixed powers of two $m$.

Give the remaining output words a third group when the output itself is onto. Holding this group fixed may use both signs. This use of both signs is valid even though the first two translations use only one sign. Every group needs its own section and the sections do not have to agree. Affine translations do not change the Gowers norm. In the next two cases the outputs are onto by the stated rank conditions.

## Two interiors, no endpoints

Each sign has rank one and both products are free on both signs. Write the products as $x$ and $\lambda x+b$ in the product of the two fields. If either component of $\lambda$ is nonmonomial, apply the split to that component with the first 512 prescribed positions of the second row's low half, in the order specified by the split. This uses three groups. If both are monomials, the joint affine law has at most $(nq)^2 q^{2n}$ choices, including the offset. Use the collision moment below.

## Two interiors and two endpoints

If an interior has no common parallel on both signs, target its first half. Use its other half and each of the other three rows as separate groups. Otherwise each interior has its own distinct common-parallel endpoint. The interiors cannot be parallel on both signs by (2), and each endpoint must be nonzero on both. The ranks are $(2,1)$ in some order, since every endpoint is parallel to its interior.

Using component coordinates for the interiors, write their varying parts as $(x,z)$ and $(y,c z)$ with independent $x,y,z$ and $c\ne0$. Write the retained endpoints as $A x+B z$ and $C y+D c z$, up to offsets. The four multipliers are nonzero in the appropriate fields and include the scalar factors from retaining a half. If any is nonmonomial, use the split with the corresponding interior as input and its endpoint as output. Group the other interior and endpoint together as a fourth group. Holding them fixed leaves the target free by varying $x$ or $y$ alone. If all four are monomials, the slopes take at most $(nq)^4 q^n$ values. The affine offsets need only $3n$ words since the $6n$-word image has dimension $3n$. Use the collision moment.

## One interior and two endpoints

The remaining rank is two. The interior is an arbitrary full product. Let $x,y$ be its component representatives and $x+y,x-y$ its two halves up to nonzero scalar factors. Each endpoint has varying part $A x+B y$, where $A,B$ are the respective field multiplication matrices on degree-below-$n$ representatives. At least one is nonzero, so the endpoint is onto. For each endpoint put
$$
 p=\operatorname{rank}(A+B),\qquad r=\operatorname{rank}(A-B),\qquad
 \zeta=p+r-n\ge0 .
$$
The inequality follows since either $A$ or $B$ is invertible and their sum and difference determine both. Denote the two endpoint excesses by $\zeta_1,\zeta_2$.

### Common pivot positions

When one endpoint is fixed, the ranks of the directions projected to $x+y,x-y$ are $r,p$. For example, if both $A,B$ are invertible then write $x=A^{-1}v$, $y=-B^{-1}v$. The projection to $x+y$ is the difference $A^{-1}-B^{-1}$ of two field multiplication matrices. This has rank $r$ by multiplying on the left by $A$ and on the right by $B$. The other projection uses their sum. A zero multiplier gives both full ranks.

A difference $H$ of multiplication matrices of rank $s<n$ has a set of $s$ independent output coordinates consisting of a prefix and a suffix. Indeed the two slopes have a common rational representation $a/b$ on their respective moduli, with degrees at most $s$ and $b\ne0$, by affine/argument.md. To see the degree bound, the common graph has dimension $n-s$. For any two graph pairs their cross product vanishes modulo both degree-$n$ moduli and has degree below $2n$. All nonzero pairs thus have the same degree difference. Set the $n-s-1$ coefficients above degree $s$ of the higher-degree coordinate to zero. A nonzero pair remains and both degrees are at most $s$.

For $w=Hv$, the coefficients of $bw$ at degrees $s$ through $n-1$ vanish. Indeed multiplying either output by $b$ gives $av$ plus a multiple of its modulus with quotient of degree below $s$. Subtract and inspect those coefficients. If the first nonzero coefficient of $b$ is at index $j$, the vanished coefficients determine $w_{s-j},\ldots,w_{n-1-j}$ in increasing order. The first $s-j$ and last $j$ coordinates therefore determine $w$. There are $s$ of them, so they form a pivot set. A sum uses the negative of the second slope. For full rank take every position.

If $\zeta_1+\zeta_2\ge384$, one half has projection ranks summing to at least $n+192$ across the two kernels. The two pivot sets there share at least 192 positions. Choose their first 192 common positions for the target. Use the two endpoints separately and all other interior words as three groups. The first two sections follow from the pivot sets. The third uses the full interior. There are at most $14(n+1)^4$ possible targets across seven physical interiors and both halves, by giving two prefix and two suffix lengths.

### Counting both rational representations

If $\zeta_1+\zeta_2\le383$, count each endpoint as follows. When a rank is full, the other rank equals $\zeta$ and its rational representation costs at most $q^{2(\zeta+1)}$ choices. Both full ranks or a zero multiplier would have $\zeta=n$, which is impossible in this branch.

Otherwise choose nonzero $a,b,c,d$ of degrees bounded by $p,p,r,r$, respectively, so $a/b$ represents $(A,-B)$ and $c/d$ represents $(A,B)$ on the two moduli. Then
$$
 ad-bc=(X^n-i)T,\qquad ad+bc=(X^n+i)U
$$
for polynomials of degree at most $\zeta$ on the right after the displayed factors. These two quotients determine $ad$ and $bc$ since the characteristic is odd. Both products are nonzero and have degree at most $n+\zeta$. A fixed nonzero polynomial of degree $s$ has at most $(q-1)2^s$ ordered factorizations. For monic divisors each irreducible multiplicity $j$ gives $j+1\le2^j$ choices. A scalar specifies the leading coefficient of the first factor.

Thus an endpoint costs at most $q^{2\zeta+4}2^{2n+2\zeta}$ slope choices. Together the two endpoints cost fewer than $2^{29630}$ choices at fixed ranks. Their two offsets cost $q^{2n}$. This accounts for every slope and offset, even when they depend on the original tape.

## Fees and controls

For a fixed physical row and nonzero character, [the finite bounds](cubes.md) and [controls.py](controls.py) give the following mean absolute biases with the choice of target included. The 180 choices overcount all 9 physical products, both halves and ten splits. For three groups the short split can be restricted to its first 192 target positions, with the unused output positions added to the same output-complement group.

| Groups | Words | Target count | Mean below |
|---:|---:|---:|---:|
| 3 | 192 | $14(n+1)^4+180$ | $2^{-139}$ |
| 4 | 512 | $180$ | $2^{-147}$ |
| 5 | 1024 | $14$ | $2^{-165}$ |

For the three counted charts use reverse/moment.md with $k=16,16,32$ respectively. The moment decreases by at least $48,48,52$ bits per pivot word, by independent convolution in [controls.py](controls.py). Test against $2^{-144}$. Allow $2^{450}$ sparse characters and $2^{85}$ discrete choices covering 60 positions, two row masks, component order, four row labels and four ranks. The respective exceptional probabilities are below $2^{-27541},2^{-11073},2^{-1579}$. This is a union on the original tape. On a given fiber the tested coefficients only use the active physical rows and the charts include every offset.

All three group fees and the good chart fee total less than $2^{-138}$ per physical row and character. The polynomial Fourier norm is below $2^{94}$ and the weights sum to at most one by residualrank/README.md. With ten physical rows and the earlier selection factor, the new charge is below $2^{-40}$, including the chart exceptions. This estimates a new comparison on its own raw fibers after dropping unrelated stops. It does not condition the affine law on any other event. The previous endpoint, scalar, zero and activation exceptions remain in their earlier budgets.

Run python3 -B controls.py, python3 -B cube_bound.py and python3 -B smallfields.py from this directory. The latter checks the polynomial and pivot arguments on all degree-two nonzero slope pairs and a stated subset at degree four over the field of order five. The algebraic proof above is written mathematics.
