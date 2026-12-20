# Several remaining directions on one sign

Use the fixed admitted request, ideal tape and proposal law of [the reverse test](../reverse/README.md), with the original proof size. Suppose that after observing z and the target entries $U_K$ one sign has rank $s\ge2$ and the other has rank zero. Outside the priced comparisons and exceptional events **this case is excluded**. This is a local completeness result. It does not address the case of two surviving signs.

## Which signs supply the bounds

Keep the notation of [rankone.md](rankone.md) and [nearfull.md](nearfull.md). Use $+$ for the moving sign and $-$ for the frozen one. Before target exposure the two interior ranks modulo L are $f,g$ and the endpoint increments are $u,v$. Write $a=\max(f,g)$, $U=\max(u,v)$, $p=\max_\sigma\dim L_\sigma$ and $o=\dim(L_-|_{K^c})$. For h live interiors and e live endpoints the unconditional slot bounds are $H=8h+4e+o$ overall and o exterior. The frozen sign gives both bounds on any independent T0 label set on either sign.

The earlier endpoint inclusion gives $P\subseteq P_0+Z_E$ on each sign. Thus the interiors span after exposure and $f\ge s$. Use [starting.md](../interiors/starting.md) and [quotients.md](../interiors/quotients.md). Any line moving at most five retained halves has a comparison. In particular a post-exposure interior coloop is impossible. A direction killing all other interiors would move at most that interior and the two endpoints. At least $s+1$ interiors must move. The only starting ranks to check are two and three. At three all nine products move and their projective classes are three interior pairs and a triple consisting of one interior and both endpoints. No three interiors can then be parallel.

Suppose $W_\sigma=P_\sigma\cap Z_K$ has dimension at least r on both signs. The same inequalities hold if proved using smaller support after deleting fixed terms. The frozen exterior dimension of P is o. The moving exterior dimension is exactly $\dim(L_+|_{K^c})+s$. Rank-nullity gives
$$
       p-o\ge r-g-v,\qquad q_*=p+f+u-r\ge s,\qquad
       \dim(L_+|_{K^c})\le q_*-s.
$$
Only the frozen inequality subtracts o. Use the original K when computing exterior dimensions, even after the support of a projected lower bound shrinks.

Let A be any moving-sign interior basis before exposure. Its images span after exposure. Choose **any** post-exposure basis $S\subseteq A$. The exterior of P on the moving sign is the exterior of $L_++\operatorname{span}(B_{i,+}:i\in S)$. This space is known after revealing all T0 labels meeting S. For each fixed choice of S, perform [the one-sign test](../deficient/one_sign.md) under that observation, dropping the later events certifying the basis and rank. The test gives two bounds.

* Select the independent labels with those meeting S first. All selected labels avoiding S remain independent after that observation. Their exterior fragments in each row cost at most $q_*$. A crossing meeting either neighboring anchor is exempt in full from this particular charge.
* If row j is stationary after exposure, its exterior on the moving sign belongs to the fixed projection of $L_+$. All its exterior fragments cost at most $q_*-s$, including crossings with S. If it is inactive on this sign even before exposure, its entire row also has cap p.

In each packing the labels of S come first within the first group. Unconditional caps still charge all fragments of that group. The separate tests use the same deterministic basis for this order. In [multibasis.py](multibasis.py), `restricted` truncates the permitted cumulative exterior costs. In a nonanchor row it adds back the exterior costs of the selected left and right crossings meeting anchors. The unconditional caps remain in force. Each true pair $(A,S)$ must pass its own test. Every post-exposure interior basis extends to a pre-exposure interior basis by linear independence under the quotient. Thus the union of possible S contains all moving interiors and their intersection is empty.

## From the high bands through two dependencies

The high-band argument in [rankone.md](rankone.md) uses the frozen exterior alone. If $\min(f,g)\le1$, then $g\le1$ and the scan uses only its frozen branch. Its rank-one anchor, when needed, is an anchor for g before exposure. The weaker moving inequality $p+f+u-1\ge r$ holds. The first scan of [joint.md](joint.md) therefore applies as well. Every moving interior belongs to a basis of size f and at least three move. The seven-row survivors have exterior cap at most two, impossible by the distinct exterior runs there.

For full interior projection use [the full projection count](../deficient/interior_projection.md) through its 30 nine-row layouts. The frozen inequality gives $p-o\ge7h+3U$. The initial count excludes eight rows and forces $U=0$ at nine. Both endpoints have cap $p+7$ after the interiors. If $f=g=7$ the endpoint argument there uses the comparisons at z and only the unconditional H and o.

For any sign of rank $b<7$ read a basis A first and all remaining rows at $p+b$. On the frozen sign impose $p-o\ge56-b$. On the moving sign try every S with $q_*=p+b-56$. In `full_projection` two frozen records and thirteen at each moving rank admit bases. Requiring the union of S to have size at least $s+1$ leaves eleven at rank two and thirteen at rank three. Intersect the possible A on the tested sign. Each member is a coloop. At least four members individually fail the unconditional ordinary cap $p+1$ in every possible basis and anchor test. Each must occur in an endpoint by [two_lifts.md](../deficient/two_lifts.md). An endpoint using two of them adds four positions by splitting the interiors into two groups each omitting a different supported coloop. This requires $p-o\ge60-7=53$, whereas all records have $p-o<52$.

Choose a sign of rank a, breaking ties by larger endpoint increment w, then in favor of the frozen sign. Since increments are at most one, $g+v\le a+w$. The one-dependence proof and the first part of the two-dependence proof of [nearfull.md](nearfull.md) use only that inequality, the caps from the frozen sign and the earlier tests at z. This includes the ordering and circuit tests of [thin.md](../deficient/thin.md).

For the six equality layouts in that proof use its fixed two-row deletion unchanged. When the circuit union D has three members, all are inactive on the opposite sign. A frozen opposite sign needs total increment at least five by $p-o=43$. If the opposite sign is moving then $s=2$ since three interiors are inactive. For $f+u<5$ give D cap p, take A among the four others, put $D\cup A$ first, then the remaining interiors at $p+f$, then the endpoints at $p+5$. Use $q_*=p+f+u-48$ and stationary D. In `equality` the two trials with $q_*\ge2$ both fail the three-mover requirement. Total increment five gives four opposite coloops and one endpoint gain, excluded by the same endpoint relation as in the equality argument.

The additional projected set now follows as in [nearfull.md](nearfull.md). The eight-row count with two dependencies still uses $p-o\ge7a+8+3w$. At nine rows with two dependencies, six interiors project fully.

## Nine rows with six projected interiors at rank five

Use the inclusion, fixed-term deletion, endpoint and 56-position tests of [three_short.md](../deficient/three_short.md) as transferred in [nearfull.md](nearfull.md). They use the chosen sign at z and the frozen upper bound on the intersections. The endpoint increments vanish. Let $c=1$ if both intersection dimensions reach 52 after any deletion, and zero otherwise. Thus
$$
  r=48+4c,\qquad \delta=p-o-43-4c\ge0,\qquad
  g\ge5-\delta,\qquad q_*=p+f-r\ge2.
$$
The endpoint cap after the interiors is $p+1+4c$.

If k is fixed on both signs use `fixed_interior`. With its eight addresses deleted the frozen rank off the smaller support exceeds o by at most $g+\delta-5$. Use the frozen basis and subset orders of `nearfull.fixed`. In the moving basis order discard the extra exterior test entirely. Every moving basis still works in that relaxation. Among 7,344 initial profiles the same 62 fixed choices and 26 final choices arise. The assertions in `nearfull.fixed` check the required support, marks and ordinary caps, including the forced moving coloop 7 in the lone rank-four case. Its final comparisons use the two ranks before target exposure and apply unchanged.

Now assume there is no fixed interior. For $f\ge5-\delta$ both rank floors in [three_short.md](../deficient/three_short.md) hold. Its remaining packing uses H and o on all label sets and the indicated pre-exposure basis ranks for conditional caps. Its opposite-sign pair and coloop arguments are at z. For $f<5-\delta$ the chosen sign is frozen with $g=5$. Use [sixprojected.py](sixprojected.py) on these 2,771 profiles. With $s=3$ no pair can be inactive on the moving sign. The support classification below then contradicts the absence of three parallel interiors. We give the rank-two tests.

### Two inactive interiors

Let W consist of two interiors inactive on the moving sign before exposure. Give both cap p. Test a frozen basis together with W first, then the rest at $p+5$. For every moving basis A disjoint from W put $W\cup A$ first, then the rest at $p+f$, with S first within A and W stationary. Endpoints always come last.

Requiring three potential movers leaves ten choices with one possible A and thirteen with two, all at $c=0,f=4$. Their intersections have at least three members. Each is a moving-sign coloop before exposure. For each such row separately, using $p+1$ in the first group rules out every candidate $(A,S)$. Yet [the endpoint bound](../deficient/three_short.md) at $c=0$ permits at most two such coloops without the ordinary cap. This excludes W.

### The circuit union

Use the classification of [seven varying interiors](../deficient/three_short.md#the-possible-supports-on-seven-varying-interiors). There is no fixed interior, local duplicate pair varying on both signs or pair inactive on the opposite sign. The frozen circuit union D has size d three or four and moving rank one before exposure. If $s=3$ all members would still move, giving three parallel interiors, impossible.

For $s=2$ first test every moving basis A and pair S with $p+f$ on the remaining interiors. Requiring at least three possible movers and no compelled post coloop leaves 115 profiles. Use $R=I\setminus D$ and the marks of [the last count](../deficient/three_short.md#last-count-and-common-coloops). Mark the frozen coloops in R active on both signs and used by a frozen endpoint. At $f=8-d$ they are also moving coloops, so retain a mark only if used by a moving endpoint as well. Take `low` to consist of unmarked R and members of D inactive on at least one sign. Give these ordinary cap $p+1$.

Use the original bounds on the number of marks and on the members of D in `low`. When there are $2+c$ marks test each at $p+8$ after the other interiors. Require four possible frozen two-row deletions from D at $d=4$, and three at $d=3$ or two if one member is inactive. In each deletion test take the frozen basis and `low` together first, then other interiors at $p+5$. At $c=0,f=8-d$ the common-coloop comparison excludes a mark. The replay also checks the case of no marks.

Set $J=D\setminus\mathrm{low}$. Choose $f-1$ members A of R independent modulo the moving image of D. For **every** $j\in J$ the set $A\cup\{j\}$ is a moving basis before exposure. Take that basis both alone first and together with `low` first, then the other interiors at $p+f$. Use each required anchor pair in both orders of groups, with the anchors first inside their group.

* If the image of D vanishes on exposure, some two members of A remain independent. That same pair must work for all j with J stationary. No such pair survives.
* Otherwise every i in R whose post-exposure image is independent of D extends to some such A containing i. Indeed i is already independent modulo the image of D before exposure. For each such A, count i as possible only when $\{i,j\}$ works for every j in J. Take the union over A for fixed layout, ranks, D and `low`. It must have at least two members. With just one, a direction killing D moves at most one interior and the two endpoints.

Five records have a single possible partner. The other two have block 27, bands 0 and 3, $o=17,p=64,f=4,c=1,D=\{2,3,5,6\}$ and three marks $1,4,7$. Since $f=8-d$, these three rows are coloops on both signs and each is used by an endpoint on each sign. The last comparison of [three_short.md](../deficient/three_short.md) applies. The endpoint supports on the marks split two and one on each sign. On the chosen sign test the endpoint using two marks with the projected set split to separate them and its partner held separately. The endpoint using one mark i is tested by separating i if independent of it on either sign, or with the two-group pair comparison if parallel on both. The latter local duplicate alternative is excluded at $c=1$. This forces 56 positions, already impossible. The use of all three common marks is essential to this particular split.

## Smaller pre-exposure ranks

We now have eight or nine live rows and $2\le f,g\le h-3$. Let m be the largest number of interiors on which both intersections project fully. Every maximal projected set spans both ranks by the sibling argument. The following transfers from [transfer.md](transfer.md) use this fact, the frozen exterior and the pre-exposure comparisons.

* For $m>a$ the smaller-rank sweep of `transfer.py` checks all ranks from two up to $a-1$ in the eight-row cases, the larger nine-row projections and $(a,m)=(2,3),(2,4),(3,5)$. None survives. The equal-rank exclusions use the frozen sign for both segment lengths whenever exterior support is needed.
* At $m=a$ the frozen fixed-row argument of [transfer.md](transfer.md) and the minimum and equal counts apply. The rank-three terminal argument and the common-coloop rank-four case in [basis.md](basis.md) concern the directions at z. In its last rank-four case the chosen sign is frozen, $p-o=32$, $f=2$ and both increments vanish. Here $q_*=p+2-36=o-2\ge2$, so $o\ge4$. The original frozen tests in `basis.frozen_four` leave ten triples X. Put each candidate pair $A\subset X$ and $I\setminus X$ first at H and p respectively. Give every other row, including the endpoints, $p+2$. All thirty trials fail even without the moving exterior bound.
* At $(a,m)=(3,4),(4,5)$ use the modes of [successor.md](../projections/successor.md) and put $d_0=8m+4c-U-p+o$. We have $g\ge d_0$. Within its old range the transfer in [gap.md](gap.md) applies, including the two mode-one records. Only the frozen T0 rank is forced to equal p there. All three required nonordinary common coloops come from the surviving pre-exposure bases.

For a smaller rank below $d_0$ necessarily $2\le f<d_0\le g=a$. [lower.cpp](lower.cpp) runs the same `Test` and `Probe` of [shapes.hpp](../projections/shapes.hpp) with no preliminary basis filter and no exterior shapes. The variable g inside `Probe` denotes the smaller rank f in this branch. The preliminary inequality is $p\ge8m+4c-a-U+o$ using the frozen sign. For every eligible f and every ordinary mask passing `Test.fits`, use `Probe.init` with that exact smaller rank. Its intersections subtract the actual smaller rank or use the specified rank-a sign. The extra mode-one endpoint test needs deficiency on just one sign, supplied by $\dim W_-\le p+a-o$ there. The exchange, ordinary and local pair tests use directions at z. No step of the iteration needs the old lower bound on f. The enumeration ends before any equal-rank conclusion is invoked.

| a | m | Profiles | Choices below the floor | Ordinary masks | After iteration |
|---|---|---|---|---|---|
| 3 | 4 | 45,008 | 5,412 | 191,709 | 0 |
| 4 | 5 | 14,560 | 8,684 | 138,368 | 0 |

## Verification and price

Run the source replays in `projections/check.sh` and `lateone/check.sh`. For the added tests run `bash check_many.sh` in this directory. The reference files are `multibasis.log`, `sixprojected.log`, `multibasis_control.log` and `lower.log`. The control enumerates the actual crossing and outer-cut subsets independently on 288 trials and the thirty rank-four cases. It checks one-anchor agreement separately. Discarding the stationary bound changes 77 trial maxima. At the excluded $o=3$ the relaxed rank-four test permits fifteen passes.

All tests refer to the original proposal before early selection. The added multi-anchor tests have nine live rows. For their exterior bounds allow six blocks, four bands, $6^9$ priority assignments, nine rows, four sign pairs, 128 choices each for A and S and four space types. This gives fewer than $2^{50}$ one-sign tests at $2^{-137}$ each, hence less than $2^{-86}$ after the $251/250$ selection factor. A stationary row uses the fixed projection of L, so its index suffices. The other orders and conditional spaces use the existing families of [nearfull.md](nearfull.md), [transfer.md](transfer.md) and [successor.md](../projections/successor.md). Enlarging the numerical rank loop adds no space or priority choices. The earlier fixed-character, local, marginal, offset, strip and line comparison prices continue to apply. No probability is assigned to the trial profiles.
