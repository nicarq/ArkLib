# Unrestricted L3 conditional counts

Baseline `a2d3d36bf`, branch `akita-offset-completeness`. The [research note](../research/akita-completeness/original/diagnostics/prefix_count.md) distinguishes the original expectation, the payments, a conditional obstruction and two actual replays. See the [decisions](l3-prefix.tsv) and [ledger](../research/akita-completeness/original/diagnostics/prefixes/README.md).

The sufficient E[M] ≤ 4054/2¹⁵⁰ is open. The first affordable prefix test uses one existing schedule. It preserves the shared setup, filters, graph choices, later histories and 73,231-byte row. The output of any relaxed comparison is never used as the probability of honest failure. In particular the necessary earlier mass below 2⁻¹³⁷ is for paying the indicated relaxation without retaining the other gates, under the stated lower estimates. No bound on the actual earlier mass was obtained.

## Evidence by decision

* Row 2 records c01 through c10 in four integration batches of 3, 3, 3 and 1, with up to three active workers. Each assignment has its own [query and Denseon and Graphify results](../research/akita-completeness/original/diagnostics/prefixes/discovery.tsv). These were discovery only. The arguments use the original data and elementary finite calculations.
* Rows 3, 4, 6 and 7 have the isolated outputs below. Row 8 corrected the ledger header for the existing runner. Two successful runs agreed byte for byte. The preceding ten joint-digit checks also passed. The isolated blocks do not verify all the inputs described in the prose. On the actual stored folds the extra checks in 02 and 08 and the four raw rows in 04 were rerun separately. The first and dense single ranks were 929 and 80. The paired ranks were 512 and 68. The six additional lifts in 02 passed. See local /tmp/l3prefix/ranks.log.
* Rows 5, 10 and 11 have private Lean diagnostics. `PrefixCount.lean` has three axiom reports. `PrefixBlocks.lean` originally had three and now has six. All use only propext, Classical.choice and Quot.sound with autoImplicit off and warnings as errors. The scratch proof of `retained_mass` first hit a recursion limit. A local depth of 4096 sufficed. The committed proof and the final direct Lean run have no such error. The arithmetic, finite sum and supermartingale implications assume the inputs specified in the report. There is no unconditional theorem about the stock expectation.
* Row 9 counts all 2³¹ row paths on the dense lift in both directions. The full 64-bin output agrees. The scalar tails were independently checked. This grid was already excluded before the new sign tests. The first replay covers one ten-sign subcube.
* Row 10 uses forty bases per block, **different pairings permitted for different blocks**. The proof applies to every consecutive-quintet label on the fixed first fold. The local trial and the regenerated fold agree on every output. Both the mathematical and code reviews identified the need to give the bit order of the retry counts. The report specifies increasing bit order for those counts and decreasing order for the cap experiment. The comment review found no code comments needing changes.

## Verification

The repository run of `./scripts/validate.sh --axioms` passed with 28354 declarations in 1506 modules. The original comparison found every prepared source identical to the checked cache, rebuilt OverflowLaw and EntropyLaw, passed the comparator controls with the target open, checked EntropyScope and swept 2854 declarations in 125 modules with 147 checked reports. All six frozen hashes still match. The separate diagnostic checks used those rebuilt modules. The stock audit and repository sweep do not include the new private files. Local logs are in /tmp/l3prefix, including validate.log, audit/log, PrefixBlocks.log and PrefixCount.log.

From original the following standard output digests include the final newline. Use Python with NumPy and the stock C++20 replay dependencies for the first two.

| Command | SHA-256 |
|---|---|
| `python3 -B diagnostics/prefix_blocks.py` | `62bdfd37146d3276e6f65b492f33dc9c795fefc8bda43bf83a5b8b16f99f7fef` |
| `python3 -B diagnostics/prefix_count.py` | `5728687d369b22258572f2e99b7af4361e2495bd63bde0448432213b820cc165` |
| `python3 -I -B diagnostics/prefixes/replay.py` | `f1f0bce63afcaaa42cfb16c58fc33978817addba5a32842e7a89fe73e94d8b7a` |
| `python3 -I -B diagnostics/planes/replay.py` | `9784d150d549ff2a2adbc9ffddc176d8723fe73107345fb35a70193fdb01447f` |

### Numerical outputs

```text
01 # Counting a row by capped responder weights
6144 capped sums
02 # Recovering five bases from low and middle digits
labels 186 free bits 744
03 # Count labels inside repeated tap classes
[193101909, 195918723]
04 # Four joint digit thresholds with unequal multipliers
joint bound below 2^-187
05 # Fractional tap counts on a label fiber
one joint hit on 16 completions
06 # Stop at the first infeasible omission
five depths and four row classes
07 # One carry rules out an adjacent hit on both parity classes
[(58315, 58288), (57273, 57271)]
08 # Summing column residues with only a partial five-basis label
dense squared ratio 0.02977992650094756
09 # One path forces both tests across columns
90037563 623819
10 # Splitting one stopping budget among different pivot orders
tree 4, partition 3
L0 range -2 2
L1 range -350 413
L2 range -742 779
forty bases 65536 alternate pairings [5, 8, 5, 61]
relaxed price floor 597168555376 required rows 22
labels False splits 1 price range 623528053300 623528053300
labels False splits 2 price range 570154214723 570154214723
labels False splits 4 price range 531242764540 531242764540
labels True splits 1 price range 507228136239 509627059207
labels True splits 2 price range 460554157964 461980403004
labels True splits 4 price range 427043925120 428552271443
L0 range -2 2
L1 range -350 413
L2 range -742 779
first [76051620154, 76297286816, 76287233848, 76063786191] [102561855931, 102217043368, 102362679424, 102382701647] 23116
L0 range -1 2
L1 range -36 36
L2 range -162 160
directions 2710 28 81
L0 range -1 2
L1 range -36 36
L2 range -162 160
fixed 4911481156395 245708 232398 232398
floor 389038245330 110890 101714 101714
dense 296772550 524991990 36957858 358375861 34 12
counts by label [5694573, 5696418, 5515776, 5679103, 5454467, 5611053, 5711335, 5678777, 5473246, 5602307, 5691164, 5643177, 5724793, 5688475, 5520617, 5668145, 5444635, 5572661, 5656911, 5675030, 5658899, 5702117, 5505687, 5636969, 5650407, 5722633, 5493759, 5637253, 5420723, 5574661, 5662122, 5695454, 5672203, 5581724, 5405193, 5584989, 5482515, 5597276, 5699969, 5663871, 5471307, 5591488, 5674748, 5656677, 5671110, 5601401, 5405724, 5584123, 5499630, 5529405, 5647702, 5691596, 5635759, 5618094, 5463675, 5558626, 5647992, 5607772, 5456592, 5559401, 5506091, 5530213, 5645846, 5669802]
```

The independent trail review checked rows 2 through 12 against the transcript and supporting logs and verified all four digests. It raised no flags. The final replay after spacing the coefficient formula in 03 matched the earlier output.
