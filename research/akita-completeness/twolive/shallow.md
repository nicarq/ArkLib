# At most two marked coloops and moving duplicates

Use [minimum.md](minimum.md) and [positive.md](positive.md) at m equal to a. Choose a sign of maximum earlier interior rank a, taking a positive endpoint gain first in a tie. The gain on this sign must now be zero, and a is at least two. The existence of a projected endpoint extension from [minimum.md](minimum.md) gives both W spaces dimension at least $8a+4$. Thus the common exterior bound is $Q=p-7a-4$ with p the greater T0 rank. In particular $Q\ge1$ and both endpoint caps after all interiors are p+a.

Use the sets C, D and N of [positive.md](positive.md). A member of C is marked if it appears in some endpoint expansion in a basis on the chosen sign. A coloop coefficient is independent of the choice of basis. Write E for the set of these marked coloops. A nonmarked member of C moves by itself and so has unconditional cap p+1 and is stationary on the chosen sign. Keep every genuine mark until the three-companion reduction below. A member i removed by that rule must also satisfy $B_i\in L+Z_{K_i}$ on this sign, which implies stationarity when just its own addresses are exposed. We show that **at least three marked coloops are necessary**. In that case both endpoints are live, since a single endpoint can be moved with any one marked coloop and would have three disjoint lifts.

Run the same transfer as [positive.md](positive.md) with the new common Q, the endpoint cap p+a and every E of size at most two. Try all masks with at least one endpoint. A moving anchor outside E exists. The coarse count uses
$$
 11p\le (h-2)(p+1)+2H+20+2(p+a)+20+17,\qquad H=8h+4e+Q.
$$
We permit two endpoint caps even when only one endpoint is present. There are at most two neighbors of the anchor that can lose a crossing from the H test. Since H is at least p+1, allowing two H positions also covers smaller marked sets. Use the same union of possible anchors as in [positive.md](positive.md). With one endpoint each sign must have at least three anchors. The two counts in [anchors.cpp](anchors.cpp) and [verify_anchors.py](verify_anchors.py) leave 21,427 assignments, all with nine live rows, no duplicate and two marked members of C.

| Chosen rank a | Members of C | Rank on N | Assignments |
|---:|---:|---:|---:|
| 3 | 2 | 1 | 3,694 |
| 3 | 3 | 0 | 13,951 |
| 4 | 2 | 2 | 271 |
| 4 | 3 | 1 | 1,457 |
| 4 | 4 | 0 | 2,054 |

With two or three members of C, use [cohort.md](cohort.md) when the opposite sign has three movers. With two opposite movers use [the smaller count](twoedge.md#two-or-three-common-interiors). With four members of C [test the chosen sign](twoedge.md#switching-the-tested-sign) instead.

```sh
bash check.sh
```

Only the transfer of [positive.md](positive.md) is used here. Its equation prices include the possible ordinary spaces and anchors. E is a finite relaxation of the coverage of earlier tests and does not specify a new observed equation.

As a result, m equal to a implies $a\ge4$. Indeed at a equal to three there would be three marked coloops, so all other interiors must be fixed on both signs. Use [cohort.md](cohort.md) or the same two-mover count again.

## A duplicate cannot move after K

The final pass of the same replay treats any moving member of D. Use it as first anchor on the sign where it moves and choose any one other member of its class. Their joint central rank is at most one and their separate widths are at most 15. In the presence of this pair $4\le a\le6$.

At most four marked members need the higher cap. A marked member removed by this rule is subject to the same stationary and width bounds used for an unmarked one. If the reduced E has size at most two, use the preceding transfer with that E. For this apply [deficient/two_short.md](../deficient/two_short.md) to the two endpoint coefficients of each marked member of C. Each member of a projective class of size at least four has three alternative single companions, so the smaller cap and stationarity apply by [deficient/two_lifts.md](../deficient/two_lifts.md). If all classes have size at most three, five marked columns already give three disjoint lifts of one endpoint. Remove one member of a largest class among five columns. The four others can be paired across classes. The removed member alone can move the target endpoint, possibly moving the other endpoint too. Each pair can move the target while fixing the other. A comparison follows. There are at most five members of C in this pass.

Enlarge the layout to all nine rows and the target to the whole band in the exterior bounds. Every true membership still holds after restriction to the smaller exterior. No surviving rank on the enlarged target is needed. The extra interior rows have no variable labels and may be counted with cap p+1. Use $H=64+Q$ and
$$
       11p\le4H+3(p+1)+2(p+a)+57.
$$
Here the possible two neighbors of the anchor, the two endpoint crossings and the outer losses cost at most 20, 20 and 17. Try three or four exceptional rows, at most $a-1$ since the class of the pair contributes another rank. Give every interior outside this set and the pair width p+1. Apply the conditional H and Q bounds just on labels avoiding the anchor. The two replays agree on 1,753,920 tests, none passing. Thus every member of D is stationary after K on **both** signs. This pass uses only the original anchor and pair tests.
