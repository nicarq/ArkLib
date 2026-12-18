# Two-level bounds before the first L3 attempt

Fix the full history immediately before the L3 proposal search under the [ideal experiment](../overlap/argument.md#statement-and-scope). The twelve physical rows have 512 columns each, with 272 live cells in the final row. The setup, images and partials may depend on everything already sampled. Write $H$ for L3 exhaustion or reaching L4 and exhausting it. This calculation covers nonce failures only. On a passing L3 proposal we bound the energy of **every** possible successor. Consequently the bound survives selection of the first success and any further stop before L4.

## A deterministic budget

Let $m$ count nonzero rows and $s$ count columns containing a nonzero polynomial. A zero input row has eight zero inner images and a zero [evaluation-trace partial, equation (66)](../refs/akita.txt#L2600). Each nonzero row contributes at most nine seven-digit polynomials. Their top balanced radix-32 digits have magnitude at most two because $(q-1)/2+16(32^6-1)/31<3\cdot32^6$. Plane placement and [packing](../law/prefix.hpp#L32) leave weight 224 per polynomial. Thus each of those nine costs at most $224(6\cdot256+4)=344960$. A zero column gives a zero response there. Each remaining response costs at most $224\cdot512=114688$, since its [admitted digits](../law/response.hpp#L109) are in $[-16,15]$. The last 192 binary slots cost at most 43,008. This proves
$$
 E\le3104640m+114688s+43008.
$$
The bound is simultaneous over all openings and compression products. No bit is assumed fresh.

## L3 coefficient rejection

Before packing, all L3 coordinates lie in $[-8,7]$ or in the binary subset. See the [response packing](../law/rank.hpp#L20), [auxiliary layout](../law/response.hpp#L48) and [base-16 comparison](../extension/notes.md#why-a-row-suffices). At a single output coefficient use the same convex hinge argument as for [L4](orbit.md#the-encoding-charge), with logical endpoints $\pm8$. After absorbing signed shifts into the fair signs, a vertex row in units of eight has 48 magnitudes two, 32 magnitudes one and 48 zeros.

Here a [candidate](../refs/stream.rs#L10) uses the **first** $2^{98}$ colex supports, with 31 independent signs. Its law distinguishes different placements. The following exchange restores a worst-case calculation.

* Fix a pair of indices $i<j$, holding all other support choices and signs fixed. If both are present, exchanging magnitudes leaves the signed sum distribution unchanged. The same is true if both are absent.
* If only $j$ occurs, exchanging it for $i$ strictly reduces the colex rank. The new support is therefore allowed as well. Match those terms. Their total after averaging the one selected sign is invariant under swapping magnitudes.
* An unpaired support can contain only $i$ of this pair. Its average hinge increases weakly with the chosen magnitude by convexity and sign symmetry. Thus sorting the larger magnitude to $i$ cannot decrease the upper bound. See [hingeMonotone and exchange](AdmissionLaw.lean#L291).

Apply this sorting separately to each row for each scalar. The maximizing arrangement need not be attainable at every scalar at once. We use a union bound. For sorted $a=(2^{[48]},1^{[32]},0^{[48]})$ the integer polynomial
$$
 Q(z)=\sum_{\mathrm{rank}(B)<2^{98}}\ \prod_{j\in B}(z^{a_j}+z^{-a_j})
$$
has mass $2^{129}$. The [30-layer decomposition](../residue/argument.md#sampling-without-replacement) takes the largest complete prefix of free positions at each step, then forces the next position and continues with smaller subsets. [prefix.py](prefix.py) evaluates these layers by dynamic programming. A [second count](checks.py) scans the bits of the first excluded support from high to low and checks all coefficients using carry-free integer arithmetic. A small exhaustive test also enumerates every prefix and placement for seven sites of weights $2,2,1,1,0,0,0$.

For $j\le4$ occupied rows in a column, use the coefficients $p_v$ of $(Q(z)/2^{129})^j$. The probability of any coefficient failure there is at most
$$
 L_j=128\sum_{U\in\{496,529\}}\ \min_{h\in8\mathbb Z,\,392\le h<U}
 \sum_v p_v\,(8v-h)_+/(U-h).
$$
These are the first excluded magnitudes for $[-528,495]$. The code checks monotonicity of these four ceilings. Summing over columns needs no assumption about the masks reused across columns.

## Covered supports

For the following table require at most four nonzero entries in any one column. This is automatic through row count four. Read each limit as an upper bound. The last column means $\Pr(H)<2^{-b}$, conditional on the fixed history. The [integer checks](prefix.log) evaluate the sum of the L3 ceiling raised to 4,096 and the [worst L4 exhaustion ceiling](orbit.md#retrying-and-integrating) at the indicated energy.

| Rows | Columns | Successor energy | One L3 failure at most, ppm | $b$ |
|---:|---:|---:|---:|---:|
| 1 | 184 | 24,250,240 | 1 | 185 |
| 2 | 157 | 24,258,304 | 22 | 183 |
| 3 | 130 | 24,266,368 | 24,354 | 181 |
| 4 | 103 | 24,274,432 | 556,293 | 179 |
| 5 | 76 | 24,282,496 | 410,469 | 177 |
| 6 | 49 | 24,290,560 | 264,644 | 175 |
| 7 | 22 | 24,298,624 | 118,820 | 173 |

Four by 103 permits 412 occupied polynomials in a rectangle. The [earlier 26-entry result](../extension/notes.md#sparse-and-fixed-row-families) allows arbitrary placement. Neither support condition implies the other.

## Keep all the binary slots

The 192 compression slots of the **L3 input** lie in row 11, columns 80 through 271. A column containing only this row has response magnitude at most $31\cdot2=62$. Every such value passes L3 and has squared digit cost at most 260, checked by enumeration. Allow arbitrary contents in all those slots. In $s$ of these same columns allow up to $m-1$ other nonzero rows drawn from a fixed set of that size, with no other occupied positions. The ceiling becomes
$$
 E\le3104640m+43008+224(192\cdot260+s(512-260)).
$$
For $m=2,3,4$ respectively, $s\le121,66,11$ gives $\Pr(H)<2^{-182}$ in all three cases. The L3 failure price is at most $sL_m$ per proposal. Nothing about the distribution of the binary slots is used.

## Many occupied columns

Let $l_j$ be the sum of absolute physical coefficients across all rows in column $j$. If $l_j\le15$ then every coefficient of the response there has magnitude at most 15. Its high digit vanishes. Each monomial multiplies a challenge by a signed shift with norm $\sqrt{31}$. By the triangle inequality followed by packing, the cost of the response is at most $62\sum_j l_j^2$. L3 always passes. Use $3104640m+43008+62\sum_j l_j^2$ for $E$.

| At most this many nonzero rows | Maximum $l_j$ for every column | $E$ at most | $\Pr(H)$ below |
|---:|---:|---:|---:|
| 5 | 15 | 22,708,608 | $2^{-570}$ |
| 6 | 13 | 24,035,584 | $2^{-237}$ |
| 7 | 8 | 23,807,104 | $2^{-293}$ |

All 512 columns may be occupied and the rows may depend arbitrarily on the setup. For all twelve rows see [the separate simultaneous estimate](adaptive.md). None of these tables bounds the probability of satisfying the input test.
