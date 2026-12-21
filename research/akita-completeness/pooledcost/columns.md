# Supporting lines for the occupied part of each column

Under the fixed-request ideal law and the existing local comparisons in [pooledcost/support.md](support.md), the original reached expectation is at most **12.328955858**. Every admitted root and ordinary query is allowed. The proof keeps the original D, cap, no-merge centered prices and 73,231-byte schedule. This charge can exceed one. The L3 diagnostic remains open.

The argument uses [pooledcost/centered.md](centered.md) for notation, prices and the separate half correction. It uses the original placement rules and short-unit comparisons from [pooledcost/activation.md](activation.md) and [pooledcost/support.md](support.md). Count how many selected cells share each physical column. The active blocks need separate uniform comparisons only.

## An affine lower bound for several cells at once

Choose physical output rows by the rules below, without using their values. In one column of band i with m image cells, write k for the selected count, T for their total energy and U for the whole column energy. A selected split cell counts once with its full energy. Keep the old lower charges ψ on the pieces of every unselected cell. If k is positive put
$$
 n=\lfloor4816k/m\rfloor,\quad s=p_i(n+1)-p_i(n),\quad
 h=m\max_{0\le t\le14336}(st-p_i(t)+p_i(0))+(m-1)s .
$$
All slopes used here are positive. Charge $sT-h$ on the selected cells together.

For the sum of individual prices this works since each selected price above its floor is at least $st-(h-(m-1)s)/m$, and $k\le m$. For the pooled price, $sU-h\le m[p_i(\lfloor U/m\rfloor)-p_i(0)]$ by the definition of h, including the floor remainder. For U positive multiply this by T/U and use $sT-h\le(T/U)(sU-h)$. Each other piece of energy t uses at most the fraction t/U of the same pooled increment by the definition of ψ. The zero case is immediate. Thus the selected lines and remaining ψ charges together still sum to at most V minus its floor F.

Use $r=2808871581174123365179/11092971200000000000$ from the second comparison of [centered.md](centered.md). On a selected cell of energy t use the nonnegative payment
$$
 L_i(t)=\max(0,p_i(t)-a_i,\pi_i(t)-c_i-B_i).
$$
In a block admitting a split add, on **every** selected cell with half energies u and v,
$$
 J_i(u,v)=\tfrac12\big[(p_i(2u)-b_i+1)_++(p_i(2v)-b_i+1)_+\big].
$$
Set J to zero elsewhere. These payments cover every possible designation and every zero convention. Retain B on the residual positions and the old H on all split positions. Extra nonnegative payments do no harm.

Let C be the sum over occupied columns of $6200ks-h$. For a layout containing block 19 pad C up to 28,000,000,000. Define R as the padding plus the sum over selected cells of
$$
 s(6200-t)_+ + (L_i(t)+J_i(u,v))/r .
$$
Then $C-R$ is at most the total selected line value minus the payments divided by r. This saving may be negative. The original centered sum obeys
$$
 x_D\le(\alpha/g)[B+r(V-F-C+R)+H].
$$
Apply [PooledCost.PhysicalCap.scaled](pool/modules/PhysicalCap.lean) with its k equal to the old knee $v_*$ plus C, slope $\alpha r/g$, and error $R+H/r$. The hypotheses on the endpoint and slope hold for each C by exact calculation. Hence
$$
 D\le(5\gamma/g)[S-d(v_*+C)+d(R+H/r)].
$$

## Choice of blocks

For an active root row i write $h_i=\lfloor(16768+11i)/256\rfloor$. Write W(h) for the blocks meeting the two halves of T1[h] with block 29 dropped. A response block is available for i exactly by the full-triple criterion on $(16768+11i+u)\bmod256$ in [support.md](support.md). Choose the first possible witness, window or index whenever there is a tie. All full blocks contribute all 80 cells. All partial choices include the eight cells of each chosen row.

Drop the zero root using [zerorow/README.md](../zerorow/README.md). Let K be the first occupied root digit column. On a raw passing L0 draw the six response slots at K include a nonzero slot except on the original cancellation event. Let c be the S1 row of the first such slot. For any designated occupied column z at least 256, choose a block in the intersection
$$
 W(\lfloor6z/256\rfloor)\cap W(\lfloor(6z+5)/256\rfloor).
$$
The checker verifies this intersection is nonempty and inside 16 through 22. Each whole half of the corresponding T1 product has 1,024 field entries and stays in one block. On the selected column use the first nonzero response slot, and take the half present for its realized row. The block choice itself precedes the mask draw.

* If c is below 32 take block 12. If any occupied z is at least 256, also take its designated T1 block as above, with the mask cancellation test on z. If all occupied columns are below 256, choose any active root row i. For $h_i\le108$, take rows 4 through 9 in one block of $W(h_i)$. For $h_i=109$ take those rows of an available response block, which always exists here.
* Otherwise K is at least 1365. Take block 13 and the common T1 block for K. The additional choices below use the same local tests as [support.md](support.md).

When some active i has $h_i\le95$, take block 14 and all of $W(h_i)$ for one such i. Otherwise let W be the union over all active rows. This is a subset of {27,28}. If W has two elements, take both. If W has one element, take it and one available response block if any. If none is available, take the free rows of block 15 from [support.md](support.md) for that singleton. These are 4,6,7,8,9 for 27 and 4,5,8,9 for 28.

For W equal to {27} with no available response in the original eight blocks, include four additional rows. All 28 eligible indices i have B0 strips disjoint from big addresses 384 through 639. Their D0 addresses start at or above 640. All root columns are at least 1365 and both binary chains end below 32. Therefore varying entries 384 through 639 fixes S1, including its nonlinear suffix. For the first eligible active row, choose a full response triple with $j=(16768+11i+u)\bmod256$ and $3j\bmod64\le61$. The [support checker](cover.py) places this triple in blocks 6 through 9. Its T0 slot is nonzero outside the usual exception. With the other L1 masks fixed, vanishing of the response at j then determines at most one mask at the slot's row. This argument permits other contributions from the suffix since S1 is already fixed before the L1 masks. On a local pass, the full response triple gives a nonzero packed multiplier. The block source is fixed when the four strips vary. Therefore the four T2 rows 6 through 9 are uniform. The slot and L1 cancellation use the same fixed exception counts below.

If W is empty, every active row belongs to 1013 through 1023. Take rows 4 through 9 of block 15 by [support.md](support.md). If row 1013 or 1014 is active, also take response block 0. Otherwise also take rows 4 through 9 of block 29.

All layout choices are fixed by support except at K = 1365, when c can be 31 or 32. Both cases then include block 19 and use the identical padded C. In the c = 31 case use z = K. Thus each fixed request has a single C. The actual deficits are compared at fixed raw L0 masks, then maximized over the compatible layouts before averaging. No lower bound on reach is used.

## The additional comparisons

For the case with all root columns below 256 the first 256 big setup entries determine the needed T0 values and all suffix-free S1 rows. Consequently they determine a window source through T1[108], or a suffix-free response source at the fixed early coins. In the response case use the prescribed T0 slot and the mask argument of [support.md](support.md). For a window the selected T0 slot gives S1 activity. By [carry/argument.md](../carry/argument.md), section “From T0 to T1 for every fixed root”, any 128 chosen field words of the required T1 half are jointly uniform outside the single-row rank loss below $2^{-338}$, including its boundary case. Test those 128 words **before** fixing the first 256 entries for the output comparison. On the nonzero-source branch, each of outputs 4 through 9 uses a disjoint 64-entry strip above the first 256. Varying one unit tap per strip makes these outputs jointly uniform.

For the new block 29 case fix i at least 1015 with $h_i=109$. The slot at u = 10 is in column $j=(16768+11i+10)\bmod256$ between 32 and 127, and is nonzero outside the same slot exception. Varying the single big entry $U_j$ leaves S1 fixed. Indeed all root columns are at least 1365, all B0 addresses for these rows are at least 1287, all D0 addresses start at or above 640, and both binary chains read below 32, by [fifteen/sparse.md](../fifteen/sparse.md). Thus T1[109] is marginally uniform, and its all-zero cost is $q^{-2048}$. This calculation precedes any fixing of T1.

Block 29 contains the entire T1[109] at big offsets 4 through 11, by [signedcopies/tail29.md](../signedcopies/tail29.md) and the placement at $15808+128\cdot109=29\cdot1024+64$. For this support, changing big entries 256 through 639 preserves the whole block source. The L0 reads miss these entries as above. The L1 T1 and response products use at most 256 entries, the four B1 products at most 224, and D1 at most 220. The binary chains are shorter. These bounds follow from [moving/history.hpp](../moving/history.hpp) and the cuts in [law/prefix.hpp](../law/prefix.hpp). Thus one nonzero short multiplier in the T1[109] part gives a free pivot at each of the six outputs. The block 15 comparison uses its own fibers.

When a window meets two halves in different blocks, each selected block uses only its own half and the local comparison of [carry/next.md](../carry/next.md). Take a union bound on vanishing of the indicated halves before any output comparison. The deficit is additive, including at shared physical columns. We never require simultaneous conditional independence of these blocks.

## Arithmetic and reach

The old $2^{-76}$ reserve covers the original output comparisons. With $q=2^{32}-99$ and selection factor 1.003291 an additional upper allowance is
$$
 1.003291(2\cdot2^{-128}+2^{-338}+q^{-128}+24q^{-4}
 +4q^{-1024}+3\cdot2^{-767}+2^{-129}+2\cdot2^{-19450})<2^{-90}.
$$
This covers two L0 column tests, one general T1 test, two E1 partials, up to four half activations or the whole last product, three specified T0 slots, one L1 cancellation and two extra rank comparisons. On exceptions charge the old deterministic bound. On the good reached mass, compare each nonnegative deficit at density $1.003291(2^{32}/q)^{1280}$ on the independent digit grid. Use full or marginal half means as appropriate. The padding may also be charged at that density.

Among 151 layouts the minimum C minus the rounded expected deficit is 2,292,322,706. It occurs on block 12 with rows 4 through 9 of block 0, 1 or 2. The cap is 3,422,150,448 and the deficit ceiling is 1,129,827,742. The positive constant in the pointwise bound uses reached mass at most one. Add the original split correction and the deterministic exception charges. The result rounded upward to billionths is 12,328,955,858.

## Replay

Run `bash check.sh --kernel` from this directory. [The primary calculation](slope.py) assigns each column a slope, checks every integer total against its pooled price and bounds the expected deficits. [The schedule calculation](layout.py) recovers the transition at column 1365, the address exclusions, the bound on the number of tests and the free output strips from the scheduled digit counts. [An independent calculation](check_slope.py) enumerates the physical output rows separately, recomputes the digit histograms as generating functions and checks that [all 151 row sets agree](check_slope.log). It uses 13 for the exception ceiling.

The second calculation also reports a simpler bound of 12.332896656 on 138 layouts. In that comparison keep only block 12 when $c<32$, adding block 19 only at the transition $K=1365$. Skip the extra response rows for $W=\{27\}$. When $W$ is empty, pair the six free outputs of block 15 with any available response block. The resulting comparison uses just the earlier support tests and the common-window rule. In both calculations the sampler correspondence and the local probability estimates remain written arguments.
