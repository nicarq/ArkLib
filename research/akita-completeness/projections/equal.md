# Nine rows need a projection larger than a basis

In the [rank-zero experiment](minimum.md) fix all nine live rows. Let a be the larger interior rank before revealing $U_K$, g the opposite rank and m the maximum number of interiors whose addresses project fully on both signs. Then **a miss requires $m>a$**. By the [earlier bounds](minimum.md) we have only $2\le a\le4$ to check. Here a miss excludes the priced comparison alternatives on the ideal honest law at the same proof size.

## Fixed rows with a locally known equation

Suppose $m=a$. Use the chosen sign of rank a and any interior basis T there. As in [the basic count](minimum.md), T spans both interior spaces. For any interior j fixed on both signs, some $W_s=P_s\cap Z_K$ has deficient projection onto $K_j$ **alone**. Indeed both $P_s\cap Z_{K\setminus K_j}$ already project fully onto T by the fixed-row argument. If each $W_s$ projected fully onto j we could first prescribe j and then correct T, contradicting maximality.

Its projection onto j is known from T alone, by [the endpoint inclusion](groups.md#a-simultaneous-cap-after-a-projected-set) on the original K. At the earlier observation of just the T0 labels touching $T\cup\{j\}$ choose a missing equation on j from these candidate spaces. If the product row $B_j$ were outside the span of these labels on both signs, its product would be uniform on the whole ring at this observation. A hit then costs at most $2^{-3645}$ by [the projected-half estimate](../deficient/halves.md). In particular we have not held the *products* of T, or conditioned on the assertion that j is fixed globally.

Otherwise on some sign $B_j$ belongs to the local label span, a space fixed by the honest request and the index choices. With $r_T$ an upper bound on either T0 rank of T and d the larger additional label rank of j after T,
$$
     11d-b_j(T)\le r_T+d.
$$
Here $b_j(T)$ counts missing slots of new labels at cuts as in [the basic count](minimum.md). Thus the **whole** row has cap
$$
        \min\left(p,\ r_T+\left\lfloor\frac{r_T+b_j(T)}{10}\right\rfloor\right).
$$
This includes slots crossing into T. Use the [smaller fixed-row cap](minimum.md#fixed-rows-still-impose-a-constraint) as well when its dimension test succeeds.

## Simultaneous limits

Use the sets C of nonduplicate extra rows and D of duplicate extra rows from [the circuit argument](minimum.md#every-choice-of-basis-must-pass). Represent each duplicate class by its unique member of T and write R for these representatives. Give $R\cup D$ the [fifteen-slot cap](strips.md) on either label sign. Every row of C is inactive on the opposite sign and has whole-row cap p. Here $p\ge o+7a\ge14$.

Outside these classes mark the chosen-sign coloops that do not have any of the following certificates for whole-row cap $p+1$.

* The row is inactive on one sign, or can move alone on one sign among all products.
* On either sign the row has [three interchangeable single companions](../deficient/two_lifts.md#when-a-row-has-many-interchangeable-companions) in an independent set, with each lift moving only that companion in addition to the row.
* The row has a local monomial relation on both signs with any other product. Use [the strip bound](strips.md), including for an endpoint partner.

These certificates and the mark set X do not depend on the chosen basis. All marks are active on both signs. All noncoloops outside the duplicate classes are inactive on the opposite sign. Use whole-row cap $p+1$ for every unmarked member of $T\setminus R$. Test the following six possibilities for the endpoints on the chosen sign. Here u is the endpoint rank gain, c counts extra projected halves beyond T, and a local pair uses the duplicate cap after its partner. The supports in the first four lines refer to the expansions in T.

| Mode | Endpoints | u | c | Maximum marks | First endpoint cap after the interiors | Second cap |
|---:|---|---:|---:|---:|---:|---:|
| 0 | Supports of size at most one | 0 | 0 | 2 | $p+1$ | $p+1$ |
| 1 | Exactly one larger support | 0 | 1 | 3 | $p+a$ | $p+a$ |
| 2 | Larger proportional supports, local pair | 0 | 1 | 3 | $p+a$ | duplicate |
| 3 | Two larger supports, full extra projection | 0 | 2 | 4 | $p+a$ | $p+a$ |
| 4 | Positive gain, local pair | 1 | 1 | 1 | $p+a+5$ | duplicate |
| 5 | Positive gain, full extra projection | 1 | 2 | 1 | $p+a+1$ | $p+a+1$ |

These are the [endpoint restrictions](../deficient/thin.md#endpoint-restrictions) and [increment alternatives](../deficient/three_short.md#first-remove-any-endpoint-increment). A local pair works in either order, so use endpoint 0 last. The gain-one full projection gives intersection of dimension at least seven with the eight endpoint addresses before adding the endpoint rows. The endpoint inclusion then gives $p+a+1$. If the number of marks reaches the maximum in mode 0 or 1, each mark occurs in precisely one endpoint and admits the [single-endpoint cap](../deficient/thin.md#two-conditional-caps) $p+a+3$ when read after the other interiors. For this order drop the caps on new slots requiring T to have been read in full. All whole-row caps remain valid because they are bounds on any independent choice.

The [replay](equal.cpp) extends [the earlier transfer](minimum.md#deterministic-elimination). It enumerates $(T,R,D,X)$, testing the table and the caps with no fixed rows required at first. Bounds on $r_T$ use only the whole-row caps available at this step. Use the simultaneous conditional limits of [the basic count](minimum.md#slot-bounds) on C and D. At each step retain every possible mode.

* Every member of D needs a possible partner in R, and conversely. Swapping them exchanges membership in all of T, R and D, keeping X.
* For a nonfixed $j\in C$ an exchange with some $i\in T\setminus(R\cup X)$ must be possible, preserving R, D and X. Any supported i in its expansion works by the circuit argument. Declare j fixed if there is no such exchange.
* Apply both fixed-row bounds and repeat to stability. Every true assignment retains each exchange it needs by induction. The tests for membership of an exchanged assignment require only some surviving mode.

Put $v=p-o-7a$ and $\delta=v+u-4c$. We need $\delta\ge0$ and, on the chosen sign, $\delta\ge1$ whenever an interior is fixed on both signs. This last implication also holds on the opposite sign with slack $p-o+g+u'-8a-4c$ if its endpoint increment is $u'$. Indeed the projection onto T and the c extra halves is valid on both signs after deleting fixed positions. Zero slack forces $W_s$ to vanish there, which is excluded by the fixed-row marginal. We only use the opposite bound below in mode 0, where $c=0$.

## The last three patterns

[The exact count](equal.log) leaves no assignment at $a=2$. Every surviving assignment has $D=\varnothing$.

| a | Mode | v | Marks | Assignments |
|---:|---:|---:|---:|---:|
| 3 | 0 | 0 | 2 | 300 |
| 3 | 0 | 1 | 2 | 10 |
| 4 | 1 | 4 | 3 | 132 |

**At rank three**, the chosen $W_s$ has dimension at most 25. An opposite endpoint gain would supply at least four positions in the kernel over the 24 positions of T, so both gains are zero. The opposite dimension implies $g\ge3-v$. If $g=3$, T is independent there. Since C is inactive on that sign, the two marks are opposite coloops. If $g=2$, then $v=1$ and opposite slack is zero. No interior can be fixed on both signs. Hence some member of T must be inactive on the opposite sign to allow an exchange with a member of C. Only the two marks remain active on the opposite sign, and their rank is two. Again both are opposite coloops.

Take a mark i and the unique endpoint it supports on the chosen sign. They are parallel there. If the endpoint is independent of i on the opposite sign, use the groups $\{i\}$ and $T\setminus\{i\}$ to supply four more positions. If zero on the opposite sign, use the two siblings of i separately and the remaining group, as in [the common-coloop test](../deficient/three_short.md#first-remove-any-endpoint-increment). Otherwise they are parallel on both signs. The [pair comparison](../deficient/three_short.md) with the other members of T held then supplies the four positions or a local monomial relation on both signs. The former exceeds 25 dimensions. The latter removes the mark.

**At rank four**, the 36 projected positions give $g+u'\ge4$. The chosen slack is zero, so no interior is fixed on both signs. Hence some member of T is inactive on the opposite sign. Only the three marks can be active there. This forces $g=3$, $u'=1$ and all three marks are opposite coloops. The increment restriction permits at most one such coloop to occur in the relation between the endpoints. Each other one can vary alone on the opposite sign and cannot be marked. This excludes the last pattern.

## Costs and controls

The only added local equations use T and j, already allowed in [the fixed-row union](minimum.md#cost). Whole-row tests have spaces fixed before the prioritized basis, and require no union over X, rank patterns or the number of passes. The conditional tests use the previously counted orders and endpoint choices. The monomial trial charge is in [the strip calculation](strips.md). The direction and offset comparisons use the same families as [the earlier tests](../deficient/three_short.md#costs).

[The independent transfer control](graph_check.cpp) constructs labels from physical addresses, minimizes the exterior price for each number of whole labels, and runs backward on all 240 layouts and exterior budgets 0 through 258. It tests the original priority count, the simultaneous whole and new slot bounds and the count touching a chosen set. The last two tests allow nominal caps exceeding 256. Run `bash check.sh` here to reproduce [the control counts](graph_check.log), [the strip tests](strips.log) and the three projection counts. The reductions to these finite checks are written proofs.
