# Counting missing labels once

Use the [fixed honest law](../../historymass/README.md#experiment). The root digit matrix M and ordinary query are fixed before drawing setup. Count a row as live if it is nonzero in M. Here the sole input test is a lower bound on this count. In particular rows may agree and there is no test on their rank. The table gives upper bounds on the reached expectation of [the original response charge](../law.md), retaining the mass of stops. All calculations use the same 73,231-byte plan.

| Minimum live rows | Upper bound on $\mathbb E[1_{R_2}D]$ |
|---:|---:|
| 1,005 | 1.470208735 |
| 1,001 | 1.509682813 |
| 997 | 2.045650566 |
| 985 | 2.157895201 |
| 977 | 3.034094472 |
| 965 | 3.380214731 |
| 957 | 4.494805624 |
| 941 | 5.623770566 |
| 929 | 6.510877984 |
| 913 | 9.085066322 |
| 905 | 9.817088255 |

At 897, 885, 873, 865 and 849 live rows the same test costs more than the [unrestricted estimate](../carried/README.md). These are bounds on a charge that can exceed one.

## Which observations remain

Assume at most d missing root labels. The following enumeration in [activity.py](activity.py) applies separately to each of the 1,024 sides w, including those used for the high correction.

* Each late block b = 24 through 28 gives a T1 row $r=\lfloor(1024b+w-15808)/128\rfloor$ between 68 and 108. The 256 entries of row r touch at least 24 labels of length eleven. The five label sets are disjoint on this side. A row touching a live label has the [one-half comparison](../../shifts/argument.md) on the appropriate local observations. Let a be the number of rows without any live label, so $24a\le d$.
* The four low L1 blocks among 0 through 11 give columns $\lfloor (1024b+w)/48\rfloor$ spaced by 64. Each meets 44 distinct root labels in distinct S1 rows. Their union J has size 176. A late row touches at least 19 labels outside J. All five together touch at least 96 outside J. To verify the assertion, put label i in each column and row touched by $16768+11i+v$ for $0\le v<11$. Sort the five outside counts and add the smallest a. The resulting lower bounds are $o_a=(0,19,38,57,76,96)$.
* At most $d-o_a$ labels of J are missing. For a threshold h among 17, 19, 21 and 25 we can keep
$$
 k=\max(0,4-\lfloor (d-o_a)/(45-h)\rfloor)
$$
low blocks with at least h live slots. Use the largest k, breaking ties in favor of the largest h. Their [fixed-test bias](../dependent/powers.md) costs $\delta=2^{-b(h)}$ with $b=(26,36,46,61)$ respectively. Selection of blocks uses only the fixed labels.

In particular if a = 5 the same count supplies one low block with at least $44-\lfloor(d-96)/4\rfloor$ live slots. This is at least eight over the stated range. The applicable bounds may use different observations on different sides. All physical shifts still use the original common masks.

## Powered middle terms

Keep the [paired shift comparison](../sixth/paired.md) through degree four for the centered carried energy of a single side. Keep no early factors. Each retained block contributes a nonnegative factor at most one to the character estimate. Write $l=5-a$ and denote the late and low factors by L and G, respectively. For moment exponent s use
$$
  \prod_{i=1}^l L_i^s \le l^{-1}\sum_{i=1}^l L_i^{ls},
  \qquad
  \prod_{i=1}^k G_i^s \le k^{-1}\sum_{i=1}^k G_i^{ks}.
$$
An empty product costs one and needs no average. Multiply these bounds. At fixed setup the late window is independent of the L1 masks before selection. In each summand first apply the fixed-test bias to $f=G_i^{ks}$, a function chosen before reading the setup. Its error in the setup mean costs at most $\delta\sqrt{\mathbb E_* f}$ since $0\le f\le1$. Drop the other factor on this error. On the grid main term use the marginal late projection alone. This uses the local good set for that projection, discarding other restrictions on nonnegative terms. The selection and late grid costs fit $\tau=201/200$ since $(251/250)(2^{32}/q)^{1024}<\tau$.

In a term at m distinct sites let $u_j,v_j$ be the upper factors of [the grid calculation](../sixth/paired.md#grouping-shifts-on-the-independent-grid) using l and k copies at read loads multiplied by l and k, respectively. Thus the late grid mean is at most $\prod u_j^s$ and the low grid mean at most $\prod v_j^s$. This follows by taking the s-th root of the one-block estimate at exponent ls or ks, including the outer power l or k on each factor. For $k>0$, the resulting powered estimate divided by $\tau$ is bounded by
$$
 \prod_j (u_j v_j)^s+\delta\prod_j v_j^{s/2}
 \ \le\ \prod_j\left((u_jv_j)^{ms}+\delta v_j^{ms/2}\right)^{1/m}.
$$
[MarginalProducts.correction](../pool/modules/MarginalProducts.lean) proves the inequality for nonnegative inputs and any positive majorants whose m-th powers dominate the two weighted powers. The weight is common to all labels. [shifts.py](../sixth/shifts.py) rounds up each resulting s-th root, with no individual truncation of the sum. If $k=0$ use the late estimate alone. The signed deletions apply only to the same deterministic nonpositive terms as before.

For a prefix event of mass p, apply Hölder with the original $(\tau/p)^{1/s}$ and minimize over the allowed s separately at each m. Take the maximum over feasible a for each moment. The bound for one side is uniform over fixed inputs meeting the live count. This step does not select a different event or a different law for each a.

## The low pair and the high resources

For a single centered low channel X, let $M_r$ denote its independent-grid moment and $B_r=$ `unit(r, 1)` from [low_projection.py](../../middlepartial/low_projection.py). The [one-channel calculation](../../lowcost/low_charge.md#the-actual-l2-mask-average) with one live T1 half bounds the event mean of the conditional moment by
$$
 M_r+\sqrt{\tau/p}\,B_r.
$$
At $r=1$ use the nonnegative bound on the absolute conditional mean. For $d\ge120$ allow a channel with no late row. Use the low block guaranteed above, adding $\sqrt{\epsilon_h}$ times the absolute mass of the nonconstant terms to $B_r$, with the raw bias from [singlelow.py](../../lowcost/singlelow.py). Indeed the squared modulus on this block is bounded in mean by the grid collision plus $\epsilon_h$, giving this extra term by subadditivity of the square root. The same enlarged bound can cover channels using a late half.

Use twice the r-th root of this event bound for the low pair, then add the corresponding root for twice a single carried side. At orders two and four this is Minkowski on the mask norm, then Jensen on the event. At order one use the separate nonnegative bounds for the positive mean. Average the two choices of carried side. Repeat for the plane used in the high correction. This avoids any assertion about joint uniformity of low and carried windows.

For the height and spectral resource on the high pair use the [local layout](events.md#opening-and-high-resources) with all eight carried L1 cells and all dense E1 entries charged at the cap. The eight low L1 cells see 352 distinct labels, checked by their spacing of 32. At least $\max(0,8-\lfloor d/(45-h)\rfloor)$ cells have h live slots. Minimize separately over h among 15, 17, 19, 21 and 25 for each resource. At 15 slots take 13 bits. For either resource Z, let $U_r\ge\tau\mathbb E_*Z^r$ be the grid bound in [high.py](../../highcost/high.py). Apply the same fixed-test estimate to $Z^r$. Its reached integral is bounded by
$$
 U_r+2^{-b(h)}\sqrt{\tau U_{2r}} .
$$
Here $\tau$ covers the entire selection factor even on the error term. When the higher order is absent use $\operatorname{cap}^r U_r$ for $U_{2r}$. All unqualified low resources use the cap. The other T1 entries each use their own live-half projection or are zero.

## Prices and verification

Use the high correction, moment caps and sorting from [the event calculation](events.md), the four-word comparison for every opening and the same one designated T2 cell per column as in [the price calculation](README.md). The local loss $2^{-32}$ there covers the T2 comparison and at most $218\cdot 2^{-289}$ for T1 before selection, with no extra joint projection. The four-word comparison retains its own $204\cdot10^{-12}$ allowance. The analytic multiplier stays at most five.

The [event log](activity.log) gives every case and its mass-one means. The [dual calculation](dual.log) uses [integer coefficients](active_prices.json) and [the independent price check](check_dual.log) reconstructs the sum by sorting. Case numbers of at least 800 in these logs are minimum live counts. These checks bound the response under the stated sampling assumptions. The two further image costs in [the L3 test](../../residualrank/response.md#integrating-the-test) remain separate.
