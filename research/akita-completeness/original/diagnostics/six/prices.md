# Column prices for the unrestricted measure

This comparison uses the same six cells and preserves their common signs.
It retains the entire energy of each low cell and averages sites only in
the two middle and two high cells. For a column with both low sources
and both middle sources [covered](donors.md), use any applicable row
below. No coverage assumption is made on either high. Let d bound
nonresponse energy and V bound .246 times the sum of squares of all
3840 entries in **each** high source. The largest possible V is below
106000 by the packing norm bound.

| d | V | Fresh price | After L2 first passage |
| ---: | ---: | ---: | ---: |
| 24000 | 31000 | .837295329 | .841265942 |
| 25000 | 31000 | .954758405 | .959286050 |
| 24500 | 40000 | .942978904 | .947450688 |
| 21000 | 106000 | .893726758 | .897964979 |

These are ceilings on each term **before** dividing by 512. A single
column is never clipped to one when summing upper bounds. An untreated
column can always be charged 512, or priced directly. The entire charge
may be clipped at one. The [selected transfer](integration.md) applies
to both the exhaustion and downstream bill. Untreated histories and
the earlier exceptional set retain their probability mass.

## Derivation

Use F from [the convex comparison](integration.md). For any realized
passing L2 mask apply Jensen by taking one of the two whole lows L
uniformly, one middle raw site Y with its packing weight divided by 448,
and one high site Z with the same weighting. These choices just express
a weighted sum. They do not redraw the mask. With G defined on L in
[the donor proof](donors.md), the column price is bounded by the average of

    F(d + 448(22+G + m(Y)² + H(Z)²)),

where m(y)=(floor((y+136)/16) mod 16)−8 and
H(z)=min(8,floor((|z|+136)/256)). These extend to all draws and
dominate the required squares on passage. Drop the indicator by
nonnegativity. Simultaneous sign reversal preserves G, H and the law.
Thus we may replace F by its average at Y and −Y. Denote this last
expression, in billionths, by J(G,Y,H).

For each row the [checker](prices.py) verifies the following inequality
with [integer coefficients](weights.txt) and an intercept I recomputed
from scratch.

    J(g,y,h) ≤ I + a g² + z g + ∑ᵢ bᵢ (Dᵢ₊₁(y) − Dᵢ(y))
                  + ∑ₜ₌₁ʰ cₜ + ∑ₖ₌₅⁴⁸ vₖ Dₖ(y).

The first sum uses i=1,…,4 and takes D₅=0 **only in this sum**.
Elsewhere Dₖ(y)=cos(πky/128). The coefficients a,b,c are nonnegative.
Test y=0,…,128 by evenness and periodicity, h=0,…,8, and g on the
quarter grid from −22 to 42. Round F upward and each signed cosine
sum downward. Between grid points J is convex in g. The interpolated
quadratic exceeds the quadratic by at most a/64, included in I.
The [proposal script](propose.py) fits weights on a coarser integer
grid. Its floating point output never establishes an inequality.

Take expectations. The first cosine sum is nonpositive in mean since
for each support the characteristic function factors into cosines with
angles in [−π/2,π/2] through frequency four. They are nonnegative and
decrease with frequency. The remaining charge is at most

    I + 3.7 a + .0084 |z| + ∑ₜ cₜ Pr[H≥t]
      + .045 |v₅| + .018 ∑ₖ₌₆⁴⁸ |vₖ|.

Use the [fourth moment](03.md) and [exponential bound](../direct_baseline.md)
at 256t−136 under the original colex distribution. Divide by 10⁹ for
fresh probability units and by .9952801939 for selection. No factor
assumes independence between G, Y or H. The outstanding work is to
control which columns are covered, their offsets, the cost of uncovered
columns and above all the [bill on the same realized output](floor.md).
