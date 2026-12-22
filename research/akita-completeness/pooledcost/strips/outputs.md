# Marginal comparisons for the 300 physical images

Use the [same hypotheses and experiment](README.md). The setup for output a is $Z_a=[64a,64a+64)$. The local coordinates $H_a=[0,256)\cup Z_a$ contain all the T1 addresses and the target. After observing $T_0$ this entire set is uniform by the two rank equalities on deleting $H_a$. In fact every change there can be lifted linearly by solving for the complement, independently in each sign. This first lift depends on M alone.

Use the notation and the two forms of [the B0 comparison](repair.md#two-uses-of-the-same-calculation). The final law is compared on one output of one block at a time. A singular map with identically zero source will be treated as a zero image when specified.

## Blocks without nonlinear suffix data

Use [the fixed-source and linear observation argument](../../exterior/argument.md#which-images-are-covered) for blocks 0–5, 10–14 and 16–28. At fixed $T_0$ and independent coins the response and opening windows in this set are fixed. Require the local response to fit when using those digits. All T1 multipliers for these blocks are also fixed, since they use rows through 108 only, and the raw readouts are linear observations of the first 256 entries. For a nonzero fixed source a short entry is a unit. When the raw map has positive scalar rank d, it has $d\ge1024$. This includes a half-polynomial readout by the endpoint projection.

In the latter case use the same pivot list on just one target, which is free before the raw measurements even where its addresses meet the first 256. The exceptional cost is at most $20q^{64}(33^2/q)^d<2^{-19450}$ per target. At rank zero a raw product source is zero. This accounts for 240 comparisons including any structural zeros.

## Blocks 6 through 9

Consider an L1 proposal and require the local response digits to fit. The window for b uses the positions j for which some $3j+d$, $d=0,1,2$, belongs to $[64b,64b+64)$. In row 109 the suffix starts at 128. The [ordinary product layout](../../reference/profiles.cpp#L57) and [binary chain](../../moving/history.hpp#L74) give the following sufficient observations including $T_0$ and fixed independent data. [The offset check](repair.py) scans every intersecting big position.

| Block | Data besides B0 | Protected set for B0 |
|---|---|---|
| 6 | A0 | $Z_a$ |
| 7 | D0 | $Z_a\cup[0,32)$ |
| 8, 9 | D0 and $U_{[0,32)}$ | $Z_a\cup[0,32)$ |

For each output use the second B0 comparison. It preserves precisely the data needed to form both the relevant source and its product with the target. In the comparison law fix the independent B0 vector. The linear parts of the remaining observations A0 or D0 are independent of $T_0$. The binary products used in these windows are determined by B0, D0 and the first 32 entries.

Now vary $64a+[32,64)$ inside $H_a$, holding all other entries of $H_a$ fixed. Use the first lift to preserve $T_0$. The additional scalar constraints have dimension at most $d=2558$, allowing the whole A0 and D0 cost. If the output map on the remaining fiber is singular then its packed source on the strip belongs to a list of size at most
$$
 N(d)=q^{128}16^d+2q^{64}256^d.
$$
This is [the packed source list](../../response/response.md#a-list-and-two-masks) charging the full d even for a single active small factor, since no shift identity is imposed on the lift. The list uses only the restricted observation maps, the independent B0 vector and fixed earlier data. It does not depend on $T_0$ or the L1 masks. For the actual rank comparison, after those observations, the source is fixed and surjectivity gives a uniform $R_{128}$ output.

Choose a label i whose eleven slots starting at $16768+11i$ include eight positions j in one row below 109 with $32\le3j-64b\le62$. There are respectively 24, 28, 24, 24 candidate labels. At most $\lfloor\Delta/2\rfloor\le23$ rows of M vanish. Select a nonzero row among the candidates using M alone. By shortness a nonzero entry is a unit, so the single $T_0[i]$ is uniform without any conditioning on other labels.

Apply [the two-mask argument](../../response/response.md#a-list-and-two-masks) on that row at a fixed tape, keeping all other masks and the substituted B0 vector fixed. The low and middle response planes on the eight slots are visible. Two distinct masks giving list hits determine those slots by the divisibility argument even with an unknown common offset. Averaging on the original tape, the pair costs at most
$$
 N(d)^2\,8^{256(88-8\cdot8)}q^{-2048}<2^{-2050}.
$$
For conditional hit probability p the equal-mask term is $2^{-129}p$. Jensen gives mean hit probability at most $2^{-129}+2^{-130}$. This prices even zero patterns. Only local response passage is used, so the full L1 stop can be dropped on both the loss and the remaining nonnegative test.

## Block 15

If some one of the first five rows of $S_1$ is nonzero, use the first B0 comparison on $H_a$. Apply [the nonzero early row proof](../../repairclass/opening.md#a-nonzero-early-row) for that target. Conditional on $T_0$ on success and on B0 the first 256 entries are free. Thus the raw readout atom estimate with $e=f+\lceil(t-f)/2\rceil$ holds here, with f and t the summed ranks on the first four and first five rows. The longer and shorter strips retain the same costs 2813 and 2558. In restricting to either strip the lift preserving $T_0$ and B0 leaves the other first 256 coordinates fixed, so the T1 rows are rotation-stable on the strip. No rotation credit is used for A0 or D0. The remaining binary maps only use the first 32 entries. The bound for the ten choices together is $2^{-2050}$ in addition to the B0 failures.

When a column below 213 is nonzero, the joint raw mass of passing L0 and all five early rows vanishing is at most $2^{-128}$ by [the one-mask test](../../fifteen/argument.md#root-conditions-that-suffice). Charge that event directly. Otherwise, on this all-zero branch use the second B0 comparison protecting $Z_a\cup[0,32)$ and preserving A0 and D0. For $\Lambda\le1900$ use (1) in [the dimension calculation](repair.md#counting-actual-digit-solutions). Otherwise $\Delta\le2$ by hypothesis, so use [the early zeros calculation](repair.md#early-zero-columns). The block source is determined by the first five zero products and the eleven opening rows 98–108 together with 96, 97 and 109. The full opening array uses only the preserved data and the independent point. This includes the nonlinear row.

In the comparison law fix B0. Vary $64a+[4,26)$, preserving $T_0$ by the first lift. Observe A0, D0 and the binary stages in order. Beyond A0 and D0 only the first product on B0 bits meets this strip, with fixed multiplier given B0. The other products read below address four. The list of possible patterns therefore has size at most $N(2813)<2^{24554}$ and can be made before any $T_0$ values are fixed. Crucially, this list uses no B0 lift depending on $T_0$.

The strip determines the raw openings 98–108. Apply [the opening atom proof](../../repairclass/opening.md#when-all-five-rows-vanish), holding the other $T_0$ labels fixed. All 246 complete labels are now available. The conditional codimension is at most $1024\Delta$ as before. The same 592-bundle Hölder argument gives a moment factor B below $2^{-45}$. Thus the atom bound is
$$
  2^{8\cdot11\cdot16} 2^{-45(246-47)2048/592}<2^{-29571}
$$
off the single bad-point event in (3) there. Use $2^{-1588}$ for the ten lists together and the exact bad-point payment in [the check](repair.py).

## Block 29

Use [the whole-output quotient argument](../../repairclass/comparison.md#block-29). The two digit tests there depend on the original $T_0$ distribution only. They give a common row deletion and rank at least 21 on the extra columns except on mass below $2^{-4596}+2^{-14290}$ for the entire block. For each target use the first B0 comparison. After $T_0$ on success and B0, the first 256 entries remain uniform. The 26 retained T1 images are uniform even after $T_1[0,82)$ by that deletion.

For the subsequent rank test the only required lift is from a subset of $[0,256)$ keeping $64a+[0,53)$ fixed. It exists since both sets lie in $H_a$. It is fixed given $T_0$ before revealing the retained images. The changes outside $H_a$ affect only A0 and D0 among the remaining restrictions, and their full scalar costs are included in the [6,904-dimensional allowance](../../quotientmix/rank.md#observations-on-the-restricted-space). In particular no other T2 output need be held fixed. Thus the minimum gap of 25 and maximum retained Hankel rank 37 after the exception of $2^{-347}$ for ten choices are unchanged.

The [adaptive quotient estimate](../../quotientmix/mixing.md#averaging-after-the-leakage-is-chosen) averages on the original marginal of $U_{64a+25}$. Its nonnegative squared Fourier sum over the common possible frequencies allows us to drop all previous success indicators before using that marginal. The [overlap construction](../../quotientmix/mixing.md#charging-a-distance-without-changing-a-price) on the remaining affine fibers charges at most $2^{-256}$ per output. For the count $q^{2r}$ here we use the finite Hankel count of the cited quotient argument. The looser count in (1) was used only for B0.

## Retaining all tests on the same reached measure

Each failure test defines a deletion on the earlier raw tape and coins. With a B0 substitution the success event is tested on the actual $T_0$. All subsequent conditions use only the data preserved in the substitution, including the observed B0 itself. Hence they pull back to real events, and the comparison on the success event applies to both their masses and the retained tests. In block 29 overlap can instead retain a fraction in $[0,1]$. None of these weights uses a new honest draw.

Use one factor for each shared failure, including one for the common bad point, and set the individual factors to one outside their applicable branches. Given the retention factors $f_i$ at a selected history, retain the fraction $\max(0,1-\sum_i(1-f_i))$. The total discarded mass is at most the sum of the individual losses. See [marginal and recover](../pool/modules/MarginalRepair.lean). Each remaining nonnegative integral is at most its value with just its own factor. To bound each of these and each lost mass use [first passing through L1](../../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once, with factor at most $251/250$. The [sum](repair.log) includes 60 regular B0 tests, ten additional early-zero tests, all comparisons above and the common point charge. The selected loss is below $2^{-59}$.

For the statistic $Z_u$ of [the image fee](../separate/images.md) use a positive hinge at any nonnegative threshold. A structural zero gives the minimum possible statistic since each price is increasing. Thus a zero branch is also bounded by the same comparison hinge mean, weighted by its own branch probability. At a uniform output the full eight-plane digit law is dominated by the independent digit grid with density $(2^{32}/q)^{128}$ by the balanced digit injection. Together with selection this costs less than $201/200$.

Equivalently one may directly test each strict upper tail of $Z_u$. In that case cap the enlarged tail probability at one using the retained mass. With stops and deletions padded by zero this proves the requested upper-integral comparison on the common submeasure. Return all lost mass at cost one per unit for the clipped Y. No independence of any two physical outputs is asserted.
