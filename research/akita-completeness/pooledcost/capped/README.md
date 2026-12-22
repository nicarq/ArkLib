# An all-input charge using both low components

For every fixed admitted request and ordinary query in the [original experiment](../../historymass/README.md#experiment), the unnormalized reached response charge satisfies

$$
\mathbb E[1_{R_2}D]\le \mathbf{11.392924065}.
$$

This improves [11.554208067](../carried/README.md). The estimate uses no rank or support restriction. It assumes the same local comparisons, shared setup, selection, stops, masks, point and all 4,096 retries. The proof stays at **73,231 bytes**. D is the charge in [the original law](../law.md), which can exceed one. The [sufficient aggregate budget](../../residualrank/response.md#integrating-the-test) is .000100309. The .004 probability target remains open.

The [joint comparison example](comparison.md) explains part of the difficulty. The scalar inequalities specified there permit an expected fee of at least .001770984 even with three independent groups of middle channels. The example leaves out the equations coupling the components on the physical draw. It supplies no lower bound on the actual fee.

## Estimating a second low component

Use the [earlier layout and comparison](../carried/pricing.md) at a fixed passing setup-independent L0 draw. Keep all 497 pairs of activity and slice status. The zero case is [separate](../../zerorow/README.md). Fix the marked F0 side and a group of 16 channels y opposite it. In one corresponding column let B be the prospective low energy on y. Even on the extension, $0\le B\le A=14336$. Let x be the sum of the first low, middle and high energies and the fixed binary and image allowances. For the increasing convex guide K after handling the point, and a nonnegative rate r, set
$$
 Q(x)=\max(K(x),K(x+A)-rA).
$$
The endpoint chord gives $K(x+B)\le Q(x)+rB$. Q is increasing and convex with at most the previous maximum slope. Its polygon is a constant plus hinges with nonnegative weights given by the successive increases in slope. Apply the existing marked comparison to Q, including the earlier marked error. No independence between the two sides enters the chord. [CappedEnergy.endpoint and price](../pool/modules/CappedEnergy.lean) check these steps under their endpoint and comparison hypotheses.

Choose one r for the whole group, before setup. The map $j\mapsto3j\bmod512$ sends its 16 indices to their physical columns. The integrated addition is at most $16r(A-G)$ by the [earlier gains](../lowmarks/proof.md) and [consistency argument](../lowmarks/consistency.md), removing restrictions only on nonnegative costs. Use the following G with the [split-group convention](../lowmarks/assembly.md).

| Channels | G |
|---|---:|
| 0–3, 22–23, 27–46, 48–51, 53–63 | 4236 |
| 12–13 | 6042 |
| 52, using the gain of 3624 on just eight channels | 1812 |
| Others | Keep earlier offers |

## Using more of the low and high information

The [low calculation](low.md) refines the earlier odd count using the span of the packed bits. In the first class it prices the number of two-modulo-four entries jointly with the odd count. The [high calculation](high.md) uses two endpoints for each physical placement and pays a small error for the cap. Both keep the original rates, layout and exceptions available where used as alternatives.

At slope $c=39/8$ the [activity scan](activity_price.log) finds a maximum upper sum of 148067920243, including 4854 of common error. The maximizing comparison has residues 1 and 5 with representative row 103. The calculation puts no probability on this choice. Use the [same selection](../carried/pricing.md) with the L1 factor and selected exception mass. The floor remains valid since $c<8$. The excess is bounded by
$$
 \frac{5000000001}{5000000000}(148067920243+62000000000)
 + (512000000000+62000000000)\frac{220}{10^{12}}
 \le 210067920412.
$$
[QuarterSign.bound](../pool/modules/QuarterSign.lean) applies [OppositePrice.price](../pool/modules/OppositePrice.lean) to `OppositePrice.priced d (39/8) 148067920243`. The physical verification of this hypothesis uses the written argument and computation.

## Replay

Run `bash pooledcost/check.sh --kernel` from the [research directory](../../README.md). The replay uses the regenerated count, middle and opposite-pair tables. It builds the three C++ programs and computes the new coefficients in a temporary directory. [The candidate solver](candidate.cpp) only proposes coefficients. [capped_menu.py](capped_menu.py) and [anglescan.py](anglescan.py) recompute the required intercepts exactly on all 129 counts and use rational upper bounds for the moments. [activity_price.py](activity_price.py) minimizes the valid offers before setup. The other rates on high input energy and the marked fraction remain nonnegative as in [the tensor alternative](../carried/pricing.md).

[verify_prices.py](verify_prices.py) checks the placement ceilings on 130,560 choices and 24 tariff maxima directly. [auditspan.py](auditspan.py) checks the readout inventory through order three and samples 4,000 projection counts. [verify_angles.py](verify_angles.py) checks 1,304 angular samples, all scalar upper comparisons on the four-step grid and 24 further tariff maxima. The samples test the calculations. The bounds use full recurrences and exact maxima.
