# Four whole images in each of blocks 23–28

In the [fixed-request experiment](../frequency/argument.md#setting) each of these six blocks admits **four** rows selected before observing its output. On the block's own good fibers the four outputs are jointly uniform, or all zero. This increases the previous 18 images to 24. The extra one-proposal exception costs less than $2^{-1899}$. Keep the earlier local activation and rank exceptions.

## Observations

Use [the same nine-row window](../frequency/argument.md#observations-and-ranks). Its input is fixed by $z$, the list of all intersecting $T_0$ entries. Its output slice $Y$ comprises half, seven whole and half of the nine $T_1$ products. The source $s$ of $T_2$ recovers $Y$. The first 256 big entries of the common tape supply rows 0–3, called low. Rows 4–9 are high. After fixing $z$, the nine products are linear in the low entries.

Write $L$ for the dual space of $z$. Use the two large field factors. Count dimensions in units of 1,024 scalars except for the slice's scalar rank $D$. Let $r\le422$ be the total dimension of $L$. On the two factors let $a,b$ count its directions supported entirely on low entries, $c=a+b$. Let $x\le y$ be the increments from the nine **whole** products modulo those spaces. Order the signs accordingly, carrying $a,b$ with them. Put $t=x+y$, $d=\lfloor D/1024\rfloor$, $\delta=t-d$. By [slicedRank](../frequency/Frequency.lean), $0\le d\le16$, $y\le d$, $0\le\delta\le2$. Given $z$, a prescribed slice costs at most $q^{-1024d}$ with $q=2^{32}-99$.

Retain the [interior classes and pattern bounds](../frequency/argument.md#counting-low-rank-observations) $(n,p)=(9,2),(4,1),(2,0)$. Outside their charged exception,
$$
16r\le64+3(249x+(n-x)(a+x)),\qquad
16r\le64+3(249y+(n-y)(b+y)).
$$
For a prescribed **nonzero** slice the earlier high-row argument gives a joint mass bound $q^{-1024e}$ on the event indexed by $e=\max(1,d,p+\delta)$. This last estimate integrates over $z$. It needs a list fixed before $z$.

## The list size saves one unit of rank

Use the [whole-product shift](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) and the [bilinear grid count](../foldlaw/argument.md#counting-a-bilinear-image-on-a-grid) together. In a shift-stable projected space of dimension $v=1024(8e-1)$ scalars, a nonzero pullback active on both small factors puts the source in the bilinear image with parameters $(v,128,16)$. The inverse multiplier varies over the second argument. With only one factor active the intersection with the paired subspace has dimension at most $v/2$. Undo that factor and the projected packing. Each pair of logical digits is identifiable, giving parameters $(v/2,64,256)$ for either sign. These are exactly the three lists bounded by `list_bits(v)`. This already includes all multipliers.

[The integer check](pairs.py) gives at least 2,134 bits of slack against $q^{1024e}$ for every $1\le e\le16$. For a row tested at $d>0$ conditionally on $z$, use $d$ in place of $e$. A zero source needs no rank test.

## Choosing the rows

Prune by restricting to the part supported on the remaining rows and removing a row whenever its projection exceeds the chosen limit. Projections count whole large-field dimensions in this step. Each removal therefore spends at least $8e$ units at limit $8e-1$. All spaces in this step use whole products, including when the probability calculation uses slices. See [pruning](../frequency/argument.md#choose-three-rows-before-seeing-the-images).

Use the first available rule.

1. If $r+t<56d$, prune the whole observation space of $z$ and the nine products on ten rows at limit $8d-1$. At least four remain. This list can depend on $z$.
2. If $r-c<24e$, project $L$ onto high entries and prune on six rows at limit $8e-1$. At least four remain. Prepare such lists for each integer $e$ before seeing $z$.
3. If $r-c<32e$ and $c+t<32d$, take three high rows by the preceding rule with the weaker count. Also take one low row by pruning the low-supported part of the whole observation space, of dimension $c+t$, on four rows at limit $8d-1$. In a bad joint functional, a nonzero high coordinate gives the high list because the low pullbacks and all nine product maps vanish after high projection. Otherwise the functional uses only the chosen low row. Use the conditional list at $d$ there. This proves a joint test without multiplying marginal probabilities.
4. Otherwise use the pair argument below. It raises the high-row exponent to $3+\delta$ at a cost of a factor 21 in point mass. This pays for four high rows.

Here and throughout, fix ties by index. Lists for a high row are fixed for each exponent independently of the observed products. The selected rule and the ranks may depend on $z$. A union over the fixed high lists takes care of that dependence. For the conditional low or whole lists, at each $z$ only one rule applies.

## Recovering three units from the interior

[AkitaPairs.fourImages](Pairs.lean) shows that the fourth rule can be needed only with $n=9$, $r-c<24(3+\delta)$ and
$$
 16r>51+2\cdot747+7\cdot3\cdot50,\qquad
 16r>51+3\cdot747+6\cdot3(b+1).
$$
In particular these are inequalities on the original prefix space. The [independent enumeration](pairs.log) finds 27 remaining tuples $(n,p,d,t,x,r,c)$, all with $(d,t)=(3,4)$ or $(4,6)$. It checks the largest possible $b$ at fixed $c$.

For each of the 21 pairs of interior rows, expose **only** the $T_0$ images meeting those two rows. This fixes their multipliers. In each sign quotient the low multiplier space by the low-supported part of that pair's observation space. This subspace is fixed by the root and has dimension at most 50, since each row meets at most 25 images. It is contained in the corresponding low-supported space of $L$. A pair of total quotient rank at least three has probability at most $q^{-3072}$ of giving prescribed values of its two products jointly with that rank event. This follows by conditioning on its own observations. Thus the mass of any prescribed interior with at least one such pair is at most $21q^{-3072}$ by [localPairs](Pairs.lean).

Suppose all 21 ranks are smaller. Count possible nine-row patterns in units of 2,048 bits. A whole row costs at most 747 units. A short entry costs at most three, and its projection to either sign identifies it. The layout check gives at most 17 missing slots in the two exterior pieces combined. Filling all missing slots costs at most 51 units and recovers the complete $T_0$ list. Its original mass per value is $q^{-1024r}$.

* If every interior row vanishes in at least one of its pair quotients on at least one sign, specify a partner and sign for each, at most $12^7$ choices. The vector at that sign lies in a fixed space of dimension at most 50. Pivot columns recover it, so all seven rows plus the two endpoints cost at most $7\cdot3\cdot50+2\cdot747$ units.
* Otherwise choose one of seven anchors that survives every incident pair quotient on both signs. For every partner both sign ranks are positive, hence exactly one each since their sum is below three. In the sign indexed by $b$ each partner lies in the span of the anchor and the common low-supported space of dimension $b$, by [anchor](Pairs.lean). Given the anchor, at most $b+1$ pivots suffice for each partner. Count the endpoints and anchor in full. This gives $3\cdot747+6\cdot3(b+1)$ units.

The count uses no independence among the rows. Although the ordering of the signs can depend on $z$, there are just two choices. For a fixed root their underlying spaces are fixed. A union over signs, blocks and even all 423 possible values of $b$ costs less than $2^{40}$ including the anchor choices and the factor below two for converting $q^{1024r}$ to $2^{32768r}$. Even one unit of slack gives an exception below $2^{-2008}$. The calculation has at least eight units.

Finally, at full $z$ let $f$ be the total increment of the seven interior products. The [endpoint calculation](../frequency/argument.md#choose-three-rows-before-seeing-the-images) gives $D-1024f\ge1024\delta$. For the specified interior, the conditional cost of its specified endpoints is at most $q^{-1024\delta}$. All pair tests are measurable from $z$. First take this endpoint bound, then drop unrelated restrictions and integrate the interior using the pair union. This gives $21q^{-1024(3+\delta)}$ for a specified slice on the remaining event. Conditioning the pair on the full list from the outset would invalidate the three-unit claim.

The new list exceptions cost at most $6(10+16\cdot6\cdot21)2^{-2134}<2^{-1900}$. Add the failed-pair exception once. On the remaining local fibers the restriction to the observation kernel is onto, so translation gives the joint uniform law. The [pricing step](README.md#the-price-of-140-images) drops unrelated restrictions before using this law.
