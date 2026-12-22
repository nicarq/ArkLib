# Low sides and the response charge

Use the [locked response](../Statement.lean) and [fixed request](../law.md).

## Result

The following upper bounds apply to every admitted root and ordinary query fixed before setup, under the original 73,231-byte honest law and the written earlier comparisons below.

| Quantity | Upper bound |
|---|---:|
| Reached expectation of the original response charge D | **11.814468762** |
| Reached expectation of the sum of all 1,024 low-side energies with one prospective raw L2 draw | **8,388,219** |
| Same sum with one raw draw through L0 and L1, keeping stops | **8,388,219** |

The first line improves 11.816314924 in [pooledcost/lastrow/price.md](../lastrow/price.md). The other two improve 9,464,872 in [pooledcost/twosides/README.md](../twosides/README.md). The average over physical sides in the second line is below 8,192. This last statement is an average, with no per-side guarantee of 8,192. The charge can exceed one. The 100,309-billionths diagnostic, the original maximum tail, and the other response terms remain open.

There are two separate arguments. [Direct pricing](direct.md) uses five-plane and wider quotient windows, an earlier B1 comparison and the old conditional price tables. It does not substitute an integrated first moment inside a nonlinear price. [Total low energy](reached.md) also exploits [fixed-source counting](counts.md), [carried-middle access](middle.md), and the sparse cases. The aggregate bound is available for any later affine price.

For the local question at an actual fixed S2, the table `hinges.json` emitted by [hinges.py](hinges.py) gives simultaneous one-side bounds by number of disjoint marked sets in a single packed input cell. The keys are thresholds. Entry t of each 33-entry row is the bound at t marks, 0 through 32. A nonzero non-eight residue marks one site. A zero and eight together also give one mark. The single scalar at position zero in a list is the unqualified cap. There is a separate cap of 11,116 if all 30 packed inputs have at least eight sites different from eight. These bounds hold before any L2 pass filtering. One can restrict the left side to any event. They hold for the hinge of the conditional mean by Jensen and for any intermediate threshold by linear interpolation.

## Law and dependencies

Use [historymass/README.md](../../historymass/README.md), [pooledcost/law.md](../law.md), [residualrank/response.md](../../residualrank/response.md), [carry/argument.md](../../carry/argument.md) and the correction in [reference/README.md](../../reference/README.md). Use six radix-eight slots for the response at L0. The radix-128 line of the older specialized [moving/history.hpp](../../moving/history.hpp) is superseded. The root digit matrix still has 1,024 rows and 2,560 columns with degree below 2,048 and coefficients bounded by 64. Use q = 2^32 − 99 and K of size q^4. The ideal scalar setup is reused at every address. Distinct fresh labels give independent draws. The input and ordinary query can be arbitrary fixed admissible choices. No distribution is assumed for those choices. The zero root has zero charge by [zerorow/README.md](../../zerorow/README.md).

Use the layout from [pooledcost/twosides/README.md](../twosides/README.md) and the actual pack in [law/prefix.hpp](../../law/prefix.hpp). One side p reads all 30 logical 128-vectors at 1024b+p. Write y_b for each packed vector. With one signed mask m_b per block let z be the sum of m_b times y_b under integer negacyclic convolution of length 128. Define

$$
L(p)=\sum_{i=0}^{127}(2-1_{4\mid i})\,d(z_i)^2,
\qquad d(x)=((x+8)\bmod16)-8.
$$

The weight sum is 224, so M = 14,336 is a cap. Column j reads p = 171j mod 512 and p + 512. Their total over j reads each side once. L1 uses stride 16 in length 2,048. L2 uses stride one. Each mask has a uniform rank in the first 2^98 weight-31 colex supports and independent fair signs. Masks are shared across channels. No translation invariance is needed.

Keep unnormalized reached mass through L1. At a reached S2 use one fresh raw L2 proposal with residues extended across stops. The extension at L1 uses the low and carried-middle residues everywhere, setting an invalid high digit to zero. Products and sums are within the integer range in [pooledcost/twosides/README.md](../twosides/README.md). Every dropped stop or competing setup restriction is dropped on a nonnegative bound before any signed expansion. A statement fixing S1 refers to a point before its fresh L1 masks and the 12 new K coordinates. No field-word independence after observing an unrelated output is assumed.

## Checking the work

Run `bash check.sh --kernel` from [pooledcost](../README.md). The [driver](../../leanpool/experiment.py) creates a fresh tariff and hinge table. The layout calculations take maxima over enlarged sets. The argument only needs upper bounds on those sets.

The following modules were accepted by the pool under the original statement.

* [MiddleLift](../pool/modules/MiddleLift.lean) provides channel placement, a weighted hinge inequality and the one-slot and two-slot numeric implications.
* [EightLane](../pool/modules/EightLane.lean) provides eight-pivot counting, omission averaging, the lane and four-lane estimates, and the ordinary and consistency budget implications.
* [LowAssembly](../pool/modules/LowAssembly.lean) provides an intermediate bound without the additional quotient coverage and a general affine integration lemma with a variable low budget.
* [QuotientWindows](../pool/modules/QuotientWindows.lean) provides `selected` for the ceiling 8,388,220 and `universal` for the response result. The final one-unit improvement uses the sharper first-success constants in [reached.md](reached.md#selection).

The proofs also use the checked prior mean identities from Independent, the kernel projection from MaskParity and the pivot count from SevenSupport, plus LowCover's constants and PooledColumns.integrate. The invoked previous comparisons use ColexOffset.fixed_offset and restricted_power, PairOrbit.total, LastWindow.event, SlotDeviation.price and SharedError.hinge, price and allowance. These Lean checks cover finite implications. The mapping to the honest sampler, Fourier and rank arguments, and enumeration are written mathematics and executable arithmetic.

The independent layout pass in [crosscheck.py](crosscheck.py) uses the forward positions of 79,380 distinct parameter combinations and includes the complete physical 16-side groups. [assembly.py](assembly.py) separately verifies the second-active-row check at the 24 remaining tuples. The price pass in [verify_price.py](verify_price.py) rebuilds the physical column pairings from the rates and compares the 103,653 eligible choices. The locked [pooledcost/narrow/check_sharp.py](../narrow/check_sharp.py) verifies its 224 earlier rate entries from the supplied tariff file. Its older final number is a control for its own layout rule. For the final calculations see [assembly.log](assembly.log), [verify_price.log](verify_price.log) and [direct.log](direct.log).
