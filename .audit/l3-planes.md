# Unrestricted L3 with joint response digits

The target E[K] ≤ 4056/2¹⁵⁰ remains open. Baseline `db1e4014f` on `akita-offset-completeness`. See [the results](../research/akita-completeness/original/RESULTS.md) and [decisions](l3-planes.tsv).

## What the new steps remove

The [five-basis calculation](../research/akita-completeness/original/diagnostics/joint_tilt.md) pays for the detected quadratic and signed excursions on the actual prior. Its last allocation uses 30400 common, 1993 stopped, one previous weighted and two lots of 187 tests. This is one allocation of 32768, not several cumulative budgets. The alternatives in methods 04 and 09 do not enter it. The remaining E[M] ≤ 4054/2¹⁵⁰ is still needed, including uncovered and deficient histories. The first-passing, shared setup, graph, filter, earlier and downstream charges stay unchanged.

The first fixed image has five disjoint bases for 183 selected labels. This is a sign property after fixing the earlier data. The dense example uses none, as a valid fallback. The first replay's bound of 109336 is on a contribution spread across four columns. It cannot be compared directly with a threshold on two columns. The one-site example is a comparison law only. Its probability above 1/200 is for the price and minimum graph in that law before other gates. Two particular branches are impossible under the original signs. The genuine remaining mean has not been measured.

## Reproduction and review

* Research dispatches p01 through p10 correspond to the [ten assignments](../research/akita-completeness/original/diagnostics/planes/methods.tsv) in four integration batches. At most three workers ran concurrently. [Discovery](../research/akita-completeness/original/diagnostics/planes/discovery.tsv) records both IACR indexes per assignment. The papers were not used as proof sources.
* The [runner](../research/akita-completeness/original/diagnostics/planes/replay.py) executed ten assertion blocks in isolated Python processes. Both earlier 50-case runners passed as regression checks. See local logs /tmp/l3planes/planes.log, survivors.log and movements.log. The numerical tests are not proofs of the full reports.
* [The checker](../research/akita-completeness/original/diagnostics/joint_tilt.py) regenerated both earlier fold replays. The final two runs proof.log and final.log agree byte for byte. The outputs include all reported caps and projection thresholds. Exact checks use integer arithmetic or fractions. The initial floating point experiments on bases and spectral scales were for design only.
* All six protected hashes match. The original comparator controls passed with the target open. All prepared local sources matched the checked cache. OverflowLaw and EntropyLaw were rebuilt and the original axiom sweep rerun, covering 2854 declarations in 125 modules with 147 checked reports. See /tmp/l3planes/audit/log. The separate repository run of `./scripts/validate.sh --axioms` passed for 28354 declarations in 1506 ArkLib modules. See validate.log.
* [JointTilt.lean](../research/akita-completeness/original/diagnostics/JointTilt.lean) is a private diagnostic. The three initial reports at 129e8bdf9 and the four final reports use only propext, Classical.choice and Quot.sound. See JointTilt.log for the latter. The final check used the rebuilt modules, autoImplicit off and warnings as errors. The stock interpretation of the character expansion, Gaussian integral, determinant rounding, comparison law and invocation with the original budget are written arguments. No unconditional stock theorem was added.
* The independent mathematics review identified that the real quadratic threshold at 757868ce7 cannot be rounded down for arbitrary weights. The current proof requires positive scale and permits flooring only for integer-valued costs. The integer replays were unaffected. A regression check uses a one-sign weight of 1/1000 and scale 1/500. Exact checks were also added for the Fourier minima and the unweighted projection. The code comment review reported no changes. Review model choice follows AGENTS.md.

## Replay evidence for rows 3–6 and 8

The trail reviewer flagged that the original pointers in these rows lead to the ledger and discovery data. The outputs below supplement those pointers. All three commands exited successfully twice with identical output. Run them from original. Each digest covers stdout including the final newline.

| Row | Command | SHA-256 |
|---|---|---|
| 3–6, 8 | `python3 -I -B diagnostics/planes/replay.py` | `9784d150d549ff2a2adbc9ffddc176d8723fe73107345fb35a70193fdb01447f` |
| 8 | `python3 -I -B diagnostics/survivors/replay.py` | `f16a453e00bb8b2a96fe487c3e389b1f629fc1b37922edc742c001b8c90957f8` |
| 8 | `python3 -I -B diagnostics/movements/replay.py` | `2ecb94fc875f1fe90d79183456e9816be1ed6a7bec7b16198eebf93ea5036eb6` |

The ten new checks produced the following output.

```text
01 # One quadratic charge for three column prices
4096 letters, 19 even and 18 odd candidates
02 # One passing orientation constrains other carries
2185 magnitudes checked
03 # Pruning weighted excursions by conditional counts
cap 27125, at most 3432 assignments at equality
04 # A uniform low digit at a fixed sum or difference
Projection above 2^-168, refined below 2^-170
05 # Clipping high squares to cap joint movements
joint cap 0, fixed high movement 12
06 # Fractional matching on the two outcomes of a tap pair
15/64 3969/16384 35/128
07 # Lifting lower digits along a negacyclic cell
288 lower bound, 25044320 misses
08 # Counting groups of responders with disjoint raw positions
156 bits
09 # A conditional covariance test for joint demands
Joint bound below 2^-170
10 # Switching to a conditional count at any sign depth
joint peak (24949, 1)
```
