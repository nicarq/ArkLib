# Six projected interiors

Assume the two post ranks of `twolive/minimum.md`, each moving at least three interiors. Write m for the greatest size of a jointly fully projected set of live interiors. Here **m equals six, and both earlier interior ranks are smaller than six**. Use the rank-one result in [the rank-one pair count](../doubles.md) first. The conclusions of this test are the following.

* Both earlier ranks are at least three.
* No local two-sign monomial pair of interiors or of one interior and one endpoint is possible. This refers to the equations of `projections/strips.md`.
* If either endpoint increment is positive, both endpoint halves have the full eight-dimensional supported intersection on both signs. Each earlier rank is then at least four.
* If both increments vanish and both W dimensions reach 56, both earlier ranks must be five.

The argument refers to the original proposal law. As in `seven.md` permit all physical rows and use the exterior of the full low band for counting, retaining the original K for every structural condition. In particular if just six interiors are live, the seventh row receives only a relaxed numerical cap. Give this unused row a zero vector for the basis conditions.

## Counting with one tested sign

Use either sign as the tested sign. Write a for its earlier interior rank, M for its moving interiors, $p=\max_s\dim L_s$ and U for the larger endpoint increment. Use the modes of `projections/groups.md`. For zero gain split mode 1 further, calling it mode 4 when both supported intersections have dimension at least 56. The recorded mode 1 test also covers all mode 4 profiles as a relaxation.

| Mode | U | c | Endpoint cap J |
|---|---:|---:|---|
| 0 | 0 | 0 | $p+1$ at $a\ge4$, otherwise $p+a$ |
| 1 | 0 | 1 | $p+a$ |
| 2 | 1 | 1 | $p+a+5$ |
| 3 | 1 | 2 | $p+a+1$ |
| 4 | 0 | 2 | $p+a$ |

Use $Q=p+a+U-48-4c$, a positive upper bound for the exterior rank of P on this sign. As in `seven.md` start independently with each pair S of moving interiors. Bound its whole rank by `twolive/projective.md` with budget Q. Every row then has exterior cap Q on labels avoiding S, decreased by one on stationary interiors. Count the T0 labels of a sign of rank p. A partial count bounding the larger T0 rank in a subset uses the same inequalities on either T0 sign.

Let T be any maximum projected set of size six. It spans both earlier interior signs. Choose a genuine basis A of the tested sign inside T. Outside T there is at most one other live interior j. Its cap after T is $p+a$, improved to $p+1$ at $a=5$. Indeed a missing equation on $T+j$ involves j. When j varies on both signs, it has a common parallel partner in T by `projections/successor.md`. Otherwise it has an unconditional cap p on an inactive sign.

In mode 0 at $a\ge4$ give **every** outside row, endpoints included, cap $p+1$ after T. To see this, a missing equation exists on T plus any one retained half. If that outside row varies on the tested sign and is parallel to no member of T there, its basis expansion uses two or more terms. Split A into two groups, each omitting a supported term. Give each of the at most two extra members of T its own group. These groups all leave the half free on this sign, a comparison by `deficient/interior_projection.md`. This proves the parallel assertion even for a row varying just on this sign.

For the local test write r for an upper bound on either T0 rank touching T. Take $x=r+6$, improved in mode 0 at $a\ge4$ to $r+7-a$. Use
$$
       x+\lfloor(x+b_j(T))/10\rfloor
$$
as an additional first-touch cap on any omitted interior j after T, and also on each endpoint in mode 0. Here the cut loss $b_j(T)$ counts the missing slots of boundary fragments avoiding T, including any outer cut. As in `projections/groups.md` the projected interior equation is known from T, since endpoint increments use only endpoint addresses modulo the span already known. A uniform whole product would violate this equation at the smaller local observation. Thus j belongs on some sign to the local L plus the rows of T. In mode 0 the equation with a single half gives this inclusion on both signs. On the tested sign intersect with L or L and the specific parallel partner above, losing at least $a-1$ dimensions. The arithmetic of `seven.md` now yields the displayed cap.

After S take A, then $T\setminus A$, and finally all other rows together. On $T\setminus A$ impose $p+a$ on slots first touched there. Obtain r by giving zero first-touch cap outside T. When S includes a row outside T, this bounds the rank touching $S\cup T$, which still bounds r. Take the minimum over pairs. Then use the local cap and the earlier caps together. Every member of $M\cap T$ occurs in a genuine basis inside T. Require the union of the passing bases there to include it.

## Local relations

In mode 2 first give both endpoints priority immediately after S and allow them at most five additional ranks, by the homogeneous local relation argument in `seven.md`. Count all labels avoiding those four rows with the exterior caps. This excludes the whole mode.

For the other profiles consider a hypothetical local pair P active on both signs, either two interiors or an endpoint and an interior. The relation lies in the local L on both signs. Give width 15 to both members, with all interiors before endpoints. The count charges this cap on first-touch slots, which relaxes the unconditional cap. If both members are interiors they must have matching motion on the tested sign. The same holds with an endpoint, whose motion had otherwise been left arbitrary.

Their joint T0 rank on the counted sign is at most five by `projections/strips.md`. If a member moves, use P itself as the initial pair and charge five. The exterior caps on all labels avoiding P are valid from a moving member. Otherwise start with S and allow P at most five further ranks. Count only remaining labels avoiding both. Neither calculation relies on knowing the local monomial in advance.

## Replay

~~~sh
c++ -std=c++17 -O3 six.cpp -o six
c++ -std=c++17 -O3 six_control.cpp -o six_control
./six details > six.all
./six_control details > six_control.all
grep '^count' six.all > six.new
cmp six.new six.log
sort six.all > six.sorted
sort six_control.all > six_control.sorted
cmp six.sorted six_control.sorted
~~~

The primary calculation uses `six.hpp`, `limits.hpp` and `../cohort_geometry.hpp`. The reverse control uses `cross.hpp`, reconstructing slots from the actual scalar addresses and computing cut costs in the opposite direction. The checked lines beginning with `case` contain a, mode, block, band, p, M and the mask of possible positions omitted from T. Lines beginning with `count` contain a, mode, profiles examined, profiles after the basic pair pass, accepted choices of T, remaining profiles and tested local pairs.

Both calculations match on 7,702,992 profiles. Before testing local relations there are 47,704 remaining profiles with 127,963 possible maximum sets. No assignment survives any of the 1,111,632 local-pair tests. Other profiles remain open in this calculation. The union over initial pairs, orders and local subsets uses the prices of `seven.md` with another 128 interior-set and 36 possible partner-pair choices. This is below $2^{52}$ one-sign tests at $2^{-137}$ each and fewer local half tests at $2^{-3645}$ each, before the original selection factor. The other activation, slot and comparison prices are unchanged.
