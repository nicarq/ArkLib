# Rank-free bounds for the original response

The **unrestricted .004 exhaustion target remains open** for the [fixed sampling law](../../historymass/README.md#experiment). The calculations use the [locked statement](../Statement.lean) and the inputs in the [research manifest](../../manifest.sha256).

## Actual estimates

For every fixed admitted request and ordinary query the unnormalized reached expectation of the [original response charge](../law.md) satisfies
$$
 \boxed{\mathbb E[1_{R_2}D]\le 10.645216482.}
$$
The [previous upper bound](../capped/README.md) was 11.392924065. D is a charge that can exceed one. The proof uses all the original setup, labels, repeated reads, shared masks, point, admission and rejection rules, 4096 attempts and 73,231-byte direct schedule. There is no condition on the ranks, support, query, period or number of inactive inputs. The local projection, guard, guide and first-passing comparisons are the same written hypotheses as in the earlier proofs named below. The [zero request](../../zerorow/README.md) has a separate argument.

Let L and Z be the sums of the two low and two carried middle energies, respectively, across the 512 columns on a prospective raw L2 draw. At every fixed S2 prefix a single middle channel has mean at most $9833414917/(2\cdot10^6)=4916.7074585$. The reached law through L1, including the shared setup and with zero across earlier stops, gives the following integral ceilings.

| Quantity | Previous | This calculation |
|---|---:|---:|
| L | 7,546,757 | **7,130,966** |
| Z | 5,131,357 | **5,034,709** |
| L + Z | 12,678,114 | **12,165,675** |

The same ceilings apply on the unselected earlier proposals with stops retained. Arbitrary further restriction by a weight in [0,1] is allowed. These are integrals with the original masses. No probability is divided by reach or by passing a prospective L2 attempt.

For the same law each row below bounds the mass where the indicated total reaches or exceeds the stated integer. Each column of thresholds yields its own event bound.

| Mass at most | L threshold | L + Z threshold |
|---:|---:|---:|
| .1 | 11,543,295 | 21,985,299 |
| .01 | 12,581,464 | 26,352,569 |
| .0001 | 12,883,368 | 27,563,432 |
| .000001 | 13,396,228 | 28,076,292 |
| .00000001 | 13,698,222 | 28,378,286 |
| 10⁻¹² | 13,957,349 | 28,637,413 |

At mass $10^{-6}$ the previous L threshold was 13,496,555 in [the earlier estimate](../lowmarks/events.md). All 20 lines, including exact slopes and intercepts for arbitrary events, are in [billing/events.json](billing/events.json). At small masses the Z part of the joint estimate uses just its cap. The upper bounds are not estimates of the frequency of a favorable input pattern.

## Derivation

1. [The middle comparison](method.md) uses four actual physical outputs at distance 32, global sign reversal, and the two physical forms of the packed input. It averages the original colex supports and signs. Projection costs keep the common energy and lag. There are 32 separate and 37 simultaneous weighted hinge inequalities on each of 48,832 bins. [The scalar estimate](scalar.md) improves the first knots by keeping a carry and sign correction and by exposing the numbers selected in pairs before applying Jensen. Both arguments are conditional on the complete fixed S2.
2. [The low comparison](low.md) uses all four outputs of one designated block. The same mixture of source quartets pays every signed permutation in a witness. For an exact count pair an affine upper on the fifteen quartet categories retains both count constraints. [The count estimates](signed.md) integrate two signed quarter-period moments with the twelve original parity powers. The single-slice computation keeps the real support origin at each physical position. With two slices it also uses a sum of two weighted squares, each needing only its own marginal projection.
3. [Pricing and transport between components](tariff.md) keeps a common decreasing comparison for all components of the same draw. The supporting polygon agrees at aligned comparison atoms. Its hinge coefficients pay for the simultaneous middle improvements. A spectral high-energy estimate keeps the norm of individual live T1 cells. The endpoint and count optimizations use integer coefficient verification and exact rational integration. No independence between columns or between energy components is needed.
4. [The layouts and selection calculation](activity.md) treat sparse inputs by actual T0, E0, E1, T1, B0 and F0 locations and the earliest possible active slice. At a fixed first L0 draw they enumerate 497 activity and slice cases, with 242 full and 389984 non-full initial placement entries. Refine 309 of the non-full entries before the remaining upper bounds fall below the attained comparison maximum. The largest price before exceptional payments is 127284054418, at the enlarged tuple of residues 1 and 5, slice 0, active indices 10 and 103, one active slice and early group 22. This is an upper maximization, with no claim that the tuple can occur. Add 7590107 to get $B=127291644525$. [The final log](billing/final.log) records the scan.
5. [The event estimates](events.md) use eight T1 groups, one additional T1 or B1 group, seven T0 groups and nineteen disjoint interior F0 groups. Squared-polynomial prices through degree sixteen use the original marginal error estimates. The event argument applies simultaneously to L and Z and also to prefix means.

## From the price to the reached fee

For a reached history h put $Y=\min(S,\sum_j C_j)$ on an enabled raw pass and zero otherwise. Use $S=512\cdot10^9$, $\alpha=3/5$, $\beta_0=37/25000$, $\gamma=200/199$, $g=S-\alpha\cdot509958579976$. Keep the original V, pooled proposal $(Y-\alpha V)_+$ and signed centering variable $x_D$. With $c=49/16$ and $F=62\cdot10^9$ the price proof gives a nonnegative e on reached histories satisfying
$$
 \mathbb E_{\rm raw}[Y\mid h]\le cV-F+e(h),\qquad
 \int e\le b=\frac{5000000001}{5000000000}(B+F)+(S+F)\frac{220}{10^{12}}
 \le189291644690.
$$
Equivalently one can take $e(h)=(\mathbb E_{\rm raw}[Y\mid h]-cV+F)_+$. The proof makes all integrated prices nonnegative after adding the common floor, including the signed count polynomials before removing restrictions. On exceptions take the cap plus floor. This is precisely the physical hypothesis of PooledCost.OppositePrice.priced. Its price theorem, using CarryBudget.affine and PooledColumns.integrate with c at least three, gives
$$
 \mathbb E[1_{R_2}D]\le
 \frac{5\gamma}{g}\left[S-(\alpha+\beta_0)\frac{S+F-b}{c}\right]
 \le 10.645216482 .
$$
Here $\beta_0$ is the credit inside the maximum, named beta in Statement.lean. No raw L2 retry transfer has been inserted into e.

## What is still missing

The 100309 billionths in [the diagnostic](../../residualrank/response.md#integrating-the-test) are the combined sufficient allowance for this fee and the two unresolved image terms. The displayed fee is many orders of magnitude larger. The different eightrows and grouped tests remain subject to their stated hypotheses. No unconditional .004 claim follows.

[Three finite comparison laws](comparison.md) separate the missing dependence estimate from the component calculations. They obey the listed one-bin middle inequalities and scalar low prices, plus all twenty aggregate event lines. Their expected fees are at least .001650060, .000482554 and .000544679, respectively. The third uses seven independent groups of twelve columns on a screened set of low addresses, with 428 independent reference-low columns elsewhere. It also meets both earlier maximum-of-low-pair bounds. These are **synthetic** laws, with no claim of a feasible input, prefix or honest lower bound. The missing step is to bound the simultaneous expensive columns on the same physical mask tuple, together with the image prices at that prefix. The retained scalar constraints alone allow too many such columns. The comparisons do not test all of the underlying angular, lag, sign, input or joint carry constraints.

[A separate packed-array calculation](packed.md) fixes legal radix-16 digits and the true shared colex sign law. It gives a lower bound .004647707 on the mass where all 1024 channels have combined low and middle energy above 13361. With a synthetic fixed image array and flags the fee exceeds .000733049. This comparison omits the setup distribution, and its low mean violates the reached estimate above. It is an obstruction to an all-array argument with no setup restrictions.

## Checked lemmas and limits

The [searchable Lean pool](../pool/INDEX.tsv) contains thirteen modules for these bounds. The final implication is [PacketTariff.response](../pool/modules/PacketTariff.lean) under the displayed priced hypothesis. PacketTariff.low and joint use the two rounded event lines. [FourierTariff.aggregate](../pool/modules/FourierTariff.lean) checks the three energy ceilings given the mean hypotheses. Its response theorem records an earlier weaker price only.

| New modules | Checked steps |
|---|---|
| [SignedBlockProduct](../pool/modules/SignedBlockProduct.lean), [LagWindow](../pool/modules/LagWindow.lean), [RareSignLoss](../pool/modules/RareSignLoss.lean) | Signed upper and lower products, window Cauchy bound and half-product loss |
| [PacketAverage](../pool/modules/PacketAverage.lean), [PacketPlane](../pool/modules/PacketPlane.lean), [ForcedProduct](../pool/modules/ForcedProduct.lean) | Common weighted geometric mean, affine category test and forced-product absorption |
| [QuarterSquare](../pool/modules/QuarterSquare.lean), [SpectralDebit](../pool/modules/SpectralDebit.lean) | Quarter-phase identity, moment comparison, spectral interpolation, pricing and two square-window bounds |
| [JointHingeBudget](../pool/modules/JointHingeBudget.lean), [OrdinaryAtom](../pool/modules/OrdinaryAtom.lean), [JointEnergyTail](../pool/modules/JointEnergyTail.lean) | Supporting polygon, contact, simultaneous hinge subtraction, opposite endpoint, square and event bounds |

Earlier checked results used in the proof include PooledCost.QuarterTurns.align, project and correlation, SignedCarryCost.signed_cost and channel, OrbitCorrections.rotate, LastWindow.event, SharedError.hinge, price and allowance, EventPlanes.second and fourth, EnergyChords.event, CappedEnergy.endpoint, MiddleComparison.lower and factor, and the price chain named above. These results have their own hypotheses. The physical reductions, probability comparisons, enumeration and arithmetic certificates are written or executable arguments outside Lean. No end-to-end formal verification is claimed.

## Reproduction

Run `bash pooledcost/check.sh --kernel` at the research root. [The experiment](../../leanpool/experiment.py) first reconstructs the earlier count and angular tables. [The replay](replay.py) uses those tables to build the middle certificates, low prices, layout and event charges in a fresh directory. It compares the logs and both saved tables byte for byte. [The final check](verify.py) reads those new results and computes the ceiling by rational arithmetic.

The [436 middle witnesses](certificate/witnesses.txt) and [low witnesses](billing/low-witnesses.txt) are coefficient lists. Each list is tested against its defining inequalities. Floating-point optimization proposes coefficients. [The integer price check](billing/audit_prices.py) verifies 2,640 offers on 56,347,200 combinations of counts and upper vertices and reproduces 48 individual image maxima. The main calculation evaluates the full set of required maxima.

A [paper on Boolean convolution](https://eprint.iacr.org/2026/2032), Lemma 5.3 on page 39, suggested exposing unsigned choices first. Its argument uses independent mixtures of separated real values. For the shared modular digits here, [the sign calculation](signed.md) derives its own bounds.
