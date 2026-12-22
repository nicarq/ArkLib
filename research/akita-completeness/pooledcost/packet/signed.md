# Count information before the L2 masks

Use the fixed experiment and the chosen F0 addresses of pooledcost/coupled/side/digits.md in the locked source. The condition throughout is a fixed admitted nonzero request and ordinary query with fixed setup-independent earlier choices through a passing L0 draw. Earlier selection is restored outside the calculation. On the full raw extension define the L1 balanced low digit modulo 16 even if a decomposition would fail. At an actual non-stopped prefix this agrees with the physical S2 input. Let $x_i$ be the 128 packed entries of the designated cell. Write
$$
 N=\#\{i:x_i\text{ odd}\},\qquad J=\#\{i:x_i\equiv2\pmod4\},\qquad
 T=\frac{64-N}{64},\qquad
 \omega=\frac{128-N-2J}{128}=\frac{1}{128}\sum_{i<128}\cos(\pi x_i/2).
$$
Thus $T$ and $\omega$ may be negative. Only the total nonnegative polynomial price can have unrelated restrictions discarded before averaging.

For each active slice use the one-slice bit projection of pooledcost/coupled/side/digits.md. It compares one chunk to a $16\times16$ grid of fair bits, at density
$\rho=(2^{32}/4294967197)^{256}$ with bad mass at most $\delta=2^{-44000}$. We retain this as a marginal comparison and never assume independence of chunks. The physical slot c and channel index k obey $p=48c+k\pmod{512}$, $0\le k<16$. Slice b contributes its bit plane in chunk $a=(6+b)\bmod8$. The relevant L1 support origin is $s=8k-16a\pmod{128}$. Away from the edge $c=153,\ldots,183$, all chunks are either zero or such bit planes. At the edge with all eight slices active, choose c=184, whose first six chunks are usable. With fewer than eight slices on that edge the response tariff retains the previous parity price. For the separate sum of means the final section improves it.

## Taps and complete layers

The packing on logical coordinates in the locked law/prefix.hpp has 32 single readouts and 48 pairs of two readouts. For each $k'=0,\ldots,15$ the two singletons have logical indices $4k',4k'+64$. For $j=1,2,3$ the other two labels on a pair have coefficients $(\pm1,1)$ at $4k'+j,4k'+64+4-j$. For a logical index $16t+l$, the tap time is t and lane is l. To charge $\omega^2$, use
$$
 2\cos(\pi x/2)\cos(\pi y/2)
 =\cos(\pi(x+y)/2)+\cos(\pi(x-y)/2).
$$
[QuarterSquare.cosine and second](../pool/modules/QuarterSquare.lean) check this identity and the transfer from two-coordinate estimates using integer phases. There are 128 one-coordinate labels and 32768 two-coordinate labels with multiplicity. Combine common logical positions modulo four. Only the times and coefficients within each lane matter on the fair-bit grid, so we may sort the lanes. [quartic.py](billing/quartic.py) gets 1185 distinct words over both families.

Freeze the setup and every L1 mask except row 109. Every label has an arbitrary offset and a row-109 linear response modulo four. A shift $s-g\pmod{128}$ reads
$$
 y_g=\sum_{t,l} c_{t,l} b_{g+t,l},
$$
with the actual wrap signs. In an isolated active chunk take bits outside times 0 through 15 as zero. The only relevant starts are $-7\le g\le15$. On these starts all the nonzero taps from this chunk have the same wrap sign, since the represented unwrapped interval is contained in one copy of the chunk. There is no change to $v_g=\cos(\pi y_g/2)$ from that common sign. The same reasoning applies on a boundary window where the neighboring chunk read by the window is inactive. For fixed support the average over fair L1 signs is the product of these cosines times the cosine of the offset. This precedes any conditioning on success.

## One active slice away from the edge

In a colex layer choose k′ free sites among the first n positions, with the other support sites forced. Write the unnormalized free cosine sum as
$$
 F=[z^{k'}]\prod_{u<n}(1+zv_u).
$$
On an isolated slice at most 23 factors have $v_u\ne1$. At any vertex where these variables take values ±1, F is a Krawtchouk sum $K(n,k',r)$ with $r\le23$ negatives. For $n\ge100$, take
$$
 e=\max(0,-\min_{0\le r\le23} K(n,k',r)).
$$
By multilinearity $F\ge-e$. The offset and forced sites give a factor of absolute value at most one. [QuarterSquare.error](../pool/modules/QuarterSquare.lean) proves their contribution times F is at most $F+2e$. This last expression is nonnegative. It is now valid to use the marginal fair-bit comparison. For $n<100$ charge the layer size. Also at larger n one may take the smaller of the grid upper bound and the layer size. Sum over layers, divide by $2^{98}$, multiply by $\rho$, and add $\delta$ once.

For the exact grid expectation, retain $H=\{g:-7\le g\le15, (s-g)\bmod128<n\}$. There are 19 such masks over the tested layers and starts. [quartic.cpp](billing/quartic.cpp) computes all coefficients of
$$
 2^{16L}\,\mathbb E_{\rm grid}\prod_{g\in H}(1+zv_g)
$$
for L surviving lanes. Process g in increasing order. In a lane with first and last tap times u and v, retain bits from $g+u$ through $g+v-1$, insert the new bit at $g+v$ if in range, and shift right by one for the next step. Outside bits are zero. Every free bit enters exactly once. The sum of stored widths is at most eight by enumeration. Sum across all branches, multiplying by $1+zv_g$ at each retained start. The constant coefficient is $2^{16L}$. Each coefficient before or after summing states has magnitude at most $2^{64}\binom{23}{j}$, well within signed 128-bit arithmetic. The remaining free sites supply the factor $(1+z)^{n-|H|}$, inserted using Python integers.

Take the label averages on the one actual origin s. The largest ceilings over origins for $\mathbb E\omega$ and $\mathbb E\omega^2$ are .086888241 and .028291003. Averaging the unrounded bounds over 16 origins gives approximately .061357293 and .018248944. The final scan uses each origin separately.

## Several active slices

For a label with odd logical coefficient retain only the taps with odd coefficients, with extreme times u and v. The following windows count odd projections. If the active chunk's next neighbor is zero, take 16 starts from $-u$. If the previous neighbor is zero, take 16 from $-v$. In an interior chunk use starts from $-u$ to $15-v$. On a fair-bit grid these parities are independent, by the first or last nonzero tap in one lane as a triangular pivot. Other labels and other chunks can be arbitrarily dependent.

For two through seven active chunks one may use two disjoint boundary windows. With at least three and at most seven, [multi.py](billing/multi.py) also selects three windows, prioritizing the longer ones, and checks disjointness for each sector of active chunks. With all eight active use six interior windows as in pooledcost/carried/low.md. For a layer let $d_i$ count the retained free positions in the chosen windows. A sign flip cancels the quarter phase if any selected site there has odd projection. With X the sum of odd counts in the windows, the unnormalized upper bound is $\binom{n-X}{k'}$. This sequence is nonnegative, decreasing and convex by the binomial difference identity. Thus the same hinge splitting as in the cited low calculation bounds its mean by the expectation with all $\mathrm{Binomial}(d_i,1/2)$ counts on one common quantile interval. Each individual hinge uses one comparison, so the density is $\rho$ once. Add the union of the projection losses. [quarter2.py](billing/quarter2.py) evaluates these common quantiles with denominator $2^{\max_i d_i}$. If the combined label has only even taps and is nonzero, divide by two and apply the previous binary parity calculation to that label. A zero label costs one.

For exactly two active chunks away from the edge there is a second offer. At most 46 shifts give a cosine different from one, so the orientation in [the scalar colex bound](scalar.md) is positive. Choose the two length-16 boundary windows with u and v now taken over all nonzero taps, including even ones. For each let
$$
 Z_i=\prod_{g\text{ in window }i}F_{r_{s_i-g}}(v_g),
 \qquad F_r(x)=(1+r+(1-r)x)/2.
$$
Use cyclic shift indices and the exact nonuniform rates from [low.md](low.md). All discarded factors are at most one. The oriented colex bound is at most
$$
 .000606001+.999394\, Z_1 Z_2
 \le .000606001+.999394\,(Z_1^2+Z_2^2)/2 .
$$
Use a separate grid comparison for each square, allowing $2\delta$ in addition to $\rho$ times the full expression. In [quartic.cpp](billing/quartic.cpp) the windows mode uses the same states as above. For a transition with m branches whose cosines sum to c and whose squared cosines sum to p, the numerator multiplier at rate $r/1000$ is
$$
 m(1000+r)^2+2(1000+r)(1000-r)c+(1000-r)^2 p.
$$
Outside the window take r=1000. Divide by $4000000$ times the number of outgoing bit choices at the stage and round each destination upward on a $10^{15}$ grid. All multipliers are nonnegative. Total upward error is at most $23\cdot256$ units since the exact transitions have row sums at most one. The code checks every possible pair of chunk origins and the corresponding two disjoint windows. No independence of the two squares enters the estimate.

The resulting upper moments are as follows.

| Active slices | Scope | $\mathbb E\omega$ | $\mathbb E\omega^2$ |
|---|---|---:|---:|
| 1 | Off edge, maximum over starts | .086888241 | .028291003 |
| 2 | Off edge | .016209889 | .009619510 |
| 3 through 7 | Off edge | .006809189 | .012241319 |
| 8 | All | .001385440 | .007389106 |

## The twelve parity moments

Keep the distribution of gcd and tap span for the binary labels in pooledcost/capped/span.py and its proof in pooledcost/capped/low.md. For the single-slice case [multi.py](billing/multi.py) retains the actual s in that calculation rather than taking its maximum. For each free interval the certified number of pivots is the maximum of the two length-16 retained counts and the retained count on the full span less $\deg\gcd-u$. The other prior bounds remain available. For two through seven active slices use the corresponding two-window bound. Use the earlier full-activity moments with eight slices. [quartic.py](billing/quartic.py) checks that the maxima of the two coarse off-edge priors reproduce all thirteen entries of the earlier count table.

[audit_projection.py](billing/audit_projection.py) reconstructs the 128 signed physical addresses and label counts, checks all nonempty linear coefficients, a sample of quadratic coefficients, the independent-lane factorizations and three full one-lane grids. [audit_windows.py](billing/audit_windows.py) checks the weighted squares by independent products for every word having one tap per lane and by enumeration for six word and window choices at four starts. The audits supplement the complete integer recurrences.

## One interior window on the edge

For the low mean only, [edge_priors.py](billing/edge_priors.py) handles the two edge groups c=152 and c=184 using the chosen active slice that occupies a bit plane there. The other positions can be arbitrary. In a label with odd coefficients choose u and v as the first and last times among the odd taps. On starts $-u\le g\le15-v$ all odd taps lie in the selected bit plane. Hence the odd indicators are independent fair bits on its auxiliary grid by the same triangular pivot. Even taps outside the plane cannot affect them.

For the quarter phase, use the binomial cancellation estimate above with a single window. Its retained free length is
$$
 d=\#\{g:-u\le g\le15-v,\ (s-g)\bmod128<n\}.
$$
For a binary phase, with X negatives in these d places, there are at least X negatives and at least d−X positives in the free prefix. Use the earlier convex folded Krawtchouk envelope at $\min(X,d-X)$, integrated at $X\sim\operatorname{Binomial}(d,1/2)$. This is the one-window case of pooledcost/carried/chunks.py. Use the smaller of this and the prior per-span binary bound after charging the density and bad mass. Quarter labels with only even coefficients use this binary case after division by two. The zero label costs one. [edge-grid.log](billing/edge-grid.log) records the maxima .257434758 and .327667064 on the signed moments. The mean estimate uses the individual 16 rows for actual origins s. A whole group runs through all of them once, independently of which applicable slice contributed the plane.
