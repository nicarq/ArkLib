# Counting zeros when one image is the negative of another

## A count along one coordinate

Work in one big field $K$ with $X^{1024}=\sigma$, $\sigma^2=-1$ and $q=2^{32}-99$. All word arithmetic before digit extraction uses the unique centered representative in $[-(q-1)/2,(q-1)/2]$. In the [local row test](proof.md#two-tests-in-place-of-global-rank), representatives of the classes up to sign have independent uniform images in $R_{2048}$. Use a symbol for each of eleven projected slots of each actual row type. Repetitions share a symbol. For a signed class we may include symbols for both types even if the test needs just one of them.

Here is the counting principle. Suppose that in some invertible linear coordinates on the formal symbols, for each coordinate $x$ we can do the following.

* Fix everything outside a batch of 256 independent uniform raw words.
* Partition the $q^{256}$ possibilities into at most $B$ sets. Within any one set all other coordinates are fixed and $x$ distinguishes its elements.

For a nonzero polynomial $P$ of total degree at most $D$ the probability that $P$ vanishes is at most $DB/q^{256}$. Indeed choose a variable of positive degree $t$. Where its leading coefficient is nonzero there are at most $t$ roots per set. This contribution is at most $tB/q^{256}$, by [dependentSlice](LocalSpan.lean). Where the leading coefficient vanishes, use the induction hypothesis on that polynomial of the remaining variables, of total degree at most $D-t$. Take this probability under the **original law**. There is no conditioning on a particular set or on the first event. A nonzero constant has no roots. Invertible linear substitutions preserve nonvanishing and the degree bound. The partitions for different coordinates can be different and reuse the same raw words.

The [small control](controls.py) uses the three binary planes of two words in $\{0,\ldots,6\}$. One of the conditional sets has size one. Among all 19,608 projective polynomials of degree at most two in the first two plane values over $\mathbb F_7$, the largest counts for linear and quadratic polynomials are 16 and 28 of 49, against bounds 16 and 32. This illustrates the difference between counting all sets and assuming a uniform conditional law.

## Unsigned classes

Use the slot order in [digits](../law/prefix.hpp#L11). Each label has eight groups of 256 words, each split into eleven balanced radix-eight digits in $[-4,3]$. Slot $u$ holds layers $8u+t$ for $0\le t<8$. Divide a layer index by eleven for its group and digit. Layers from the same group need not be independent.

For any one slot choose one of its layers. Take the 256 raw words of that group. Partition by the other ten planes, at most $(8^{10})^{256}$ settings in all. With these fixed only the chosen slot can change. Its changes are polynomials of degree below 256 times $X^{256t}$. Projection to $K$ is injective on these differences. Recomposition now distinguishes every raw input in the set. The two minors of degrees at most 43 and 32, in each of two fields, cost together at most
$$
 2(43+32)(8^{10}/q)^{256}<2^{-504}.
$$

## Two directions for a signed class

Take the positive and negative images $Y,-Y$. Negation of a centered raw word is exact over the integers. Write $a_j,b_j$ for its two balanced digit strings. Negation acts by
$$
 -a_j+c_j=b_j+8c_{j+1},\qquad c_0=0,\qquad c_j\in\{0,1\}.
$$
Indeed $-a_j+c_j$ lies from $-3$ to $5$ and rebalancing either leaves it alone or subtracts eight. See [negationCarry](LocalSpan.lean).

Within **each** slot $u$ choose four successive layers $t,t+1,t+2,t+3$ in a single group with first digit $d\le6$. [The eleven windows](signed.log) give their group and first digit. They use only the low ten planes. Write $z=X^{256}$ in $K$. For any $j$ in these windows used below, increase a raw word by $8^j$, provided the endpoint is still centered. Two different moves suffice.

* For $j=d$, start at $a_j=0$ or $2$. This digit increases by one and $b_j$ decreases by one. Higher digits do not change. The pair of slot changes lies in direction $(1,-1)$.
* For $j=d$ or $d+2$, start at $a_j=3,\ a_{j+1}<3$. The positive changes are $-7,+1$. The negative digit $b_j=-3+c_j$ decreases by one with no change to a higher digit. The pair of slot changes lies in direction $(z-7,-1)$.

In both cases the omitted scalar is $X^{256(t+j-d)+h}$ for within-group word index $h$. No other projected slot changes. Since $z^4=\sigma$ and $8^4\ne\sigma$ for either sign, $z\ne8$. The two directions give a basis by [twoDirections](LocalSpan.lean). Write the pair of formal symbols in that basis. Each move changes just its own coordinate. This construction also works for any mixture of signed and unsigned classes.

[checkMoves](physical.cpp) runs the reference digit encoder on 11,264 word changes and their negatives. It checks both ordinary increments and both carry positions in all eleven slots. The [output](history.log) also includes direct projected ranks on the pinned tape.

## Enough disjoint pairs

For the ordinary move use the disjoint pairs $0\to1$ and $2\to3$ at digit $d$. This gives 1,024 lower endpoints among the $8^4=4096$ windows. For the carry move pair $(3,v)$ with $(-4,v+1)$ for $-4\le v<3$ in the first two digits. If the first pair of digits belongs to neither endpoint set, use the same rule on the last two digits. There are
$$
 7\cdot64+(64-14)\cdot7=798
$$
lower endpoints. Whether the first two digits exclude the second rule is unchanged on a second-rule pair. All endpoints are disjoint. [signed.py](signed.py) enumerates both moves on all windows for both incoming carries and checks the integer difference and outgoing carry.

On any $2^{32}$ consecutive integers all 4,096 windows occur equally often. The low $d+4$ balanced digits give a bijection with residues modulo $8^{d+4}$, which divides $2^{32}$. Removing 99 integers leaves the centered range. Discard at most another $8^8$ lower endpoints at the upper edge since $j\le8$. Thus each direction supplies at least
$$
 m=798\cdot2^{32}/4096-99-8^8=819986333
$$
pairs. A matching of $m$ pairs and the remaining singletons partitions the word alphabet into $q-m$ sets.

Take their product over the 256 raw words. Within a product set the changed coordinate distinguishes all endpoint choices. To see this, a difference is a sum of terms $\pm X^{256s+h}$ with at most one term per $h$ and $s$ determined by the pair at $h$. Reducing $X^{1024}=\sigma$ preserves distinct residues modulo 256 and multiplies each term by a nonzero scalar. No cancellation is possible in the basis $1,X,\ldots,X^{1023}$. The other coordinates are fixed. By [pairedGrid and pairBudget](LocalSpan.lean), the four minors together cost at most
$$
 150\left(\frac{q-m}{q}\right)^{256}<2^{-71}.
$$
This also covers the unsigned case because $8^{10}<q-m$. The pairings are counting devices on the original setup law. No extra proposal, random sign or transmitted digit enters the protocol.
