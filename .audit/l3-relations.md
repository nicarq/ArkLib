# General mask relations and rank loss at L3

Work on `akita-offset-completeness` began at c460ee542 on
2026-12-29 at 17:45:08 UTC. The run identifier is the branch, start time and
base revision above. Earlier rows span 2026-12-29T06:44:20Z to
2026-12-29T16:07:49Z. See [decision log](l3-backward.tsv) rows
93 onward and [the proof and obstruction](../research/akita-completeness/original/diagnostics/relations.md).
Local signed implementation commits are 8ebc4e301, 614a86927,
14a83493a, e7a9555ec, fcd6be0ad and 90ca56aa3. The stock target is open.

## What changed

* Rows 93–95. Keep a common wrap through all planes. Omitting the
  wrap count fails on reduced cases. The exact filter and the
  two upper counts (13) and (16) allow arbitrary mask relations
  and affine ranks. The stronger all-eight union below 2⁻¹⁷⁸
  applies only to pairs with direction (14). The two counts
  need not be small after arbitrary conditioning.
* Rows 96–98. Compute the earlier and later expectations separately,
  and charge one union of at most 512 group events. The first
  arithmetic check for the nonzero signed direction used a different
  expression from its proof. The corrected check includes the wrap
  factor and valuation 255. The first scoped run printed 22 axiom
  reports and the next one 23. In Lean, passing the event explicitly
  to the finite Markov lemma avoided expanding the stock decision
  procedure. No recursion-limit increase was needed. The low-square
  enumeration has a local heartbeat budget.
* Rows 99–100. Select one low cell per column away from the nonlinear
  suffix. The address calculation is universal. The extra tape
  pivots were checked only on the two fixture prefixes. At the
  second exposure, clip rather than require those pivots. Rates,
  group counts, the convex hull, exact grid tail bounds and the
  adjacent mesh checks supersede exploratory prices. The early
  pilot used a smaller rate list and a different allowance for
  multiple groups. The final calculation charges 178 bits per
  group, adds the wrap cost, and saturates each table lookup at
  its final entry.
* Row 101. Averaging the entire direct table cannot certify a
  uniform bound on every earlier part. The fixed dense part has
  conditional direct price above 1−2⁻²⁹⁶. Its actual replay
  has zero direct price, and its earlier source score already
  exceeds the prior cutoff. The lower bound concerns the table
  only. Neither actual rejection nor a lower bound on the
  original probability of that part follows.
* Rows 102–104. Row 102 supplies the missing run boundary in row
  93. Equation (16a) keeps both factors from (12) after projecting
  out corrections. The final run includes `path_count`, which
  proves the finite reindexing bound assuming the cover, coordinate
  equivalences and conditional cardinality bounds. The projection
  to these coordinates is still a written argument. The reduced
  example with two and three masks checks 4691 target counts.

The resulting sufficient inequality (18) uses the original law
including failed proposals, with zero bill for failure and coverage.
The remaining estimate is for the prior mass and cost of expensive
profiles. The exact smaller grouped price is available in (10).
No field of Retained.Estimates was discharged. The original challenge,
shared setup, nonce rule, caps, verifier, prover, parameters, later
transfer and 73,231-byte proof are unchanged.

## Reproduction

From `research/akita-completeness/original`, with the pinned
prerequisites available, use fresh directories.

```sh
python3 -B replay.py /tmp/akita-relations-replay --jobs 3 \
  --section mask_relations --section joint_entropy \
  --section entropy_rank --section entropy_measure
python3 -I -B check.py /tmp/akita-relations-audit/checked --all --jobs 6
```

The second command is the cold build procedure. The actual Lean
run was incremental, using the [audited driver](l3-entropy.md#lean-verification).
All prepared local Lean sources matched the pinned cache. The driver
rebuilt OverflowLaw and EntropyLaw, checked the frozen comparator,
compiled the private bridge under warnings as errors, and swept
125 roots. The private bridge is separate from that sweep.
Each of its 24 reports uses a subset of propext, Classical.choice
and Quot.sound. In particular `low_comparison` uses kernel reduction,
and `equation_eight_of_joint` is conditional. The stock application
of the exposure and grid arguments and the numerical inequalities
are outside the Lean proof.

From the fork root, `./scripts/validate.sh --axioms` passed for the
separate ArkLib library, 28,354 declarations in 1,506 modules.
Ruff check and format check passed on both new Python scripts and
replay.py. The diff against c460ee542 contains no production Lean
or public API changes. No push was made. Scratch experiments in
`/tmp/akita-relations.7DDvIRwy` can be discarded.

Selected final results from the incremental driver and the replay
follow. The remainder of the transcript stays local.

```text
changed local inputs []
Built 2 modules
The target is open. Comparator controls passed.
axiomsweep: check passed (no sorry or non-standard axioms).
125 modules 2854 declarations
subgroup projections 256 nonunit pivot control [2, 2]
affine comparisons 1500 strict upper bounds 915 wrap omission fails True
signed target counts 4691 omitted correction fails 37 informative three-mask corrections 501
combined reserve with 512 group tests below 2^-160
pair cases 55680 width 92683 all-eight union below 2^-178
largest integral caps against step two (64, 64, 50, 38, 22)
residual with clipping [25000, 24900, 24800, 24650, 24300, 23600]
residual with density cost [25000, 23000, 20750, 15800, 6850, None]
image lower comparison, union below 2^-296
uniform direct saturation 0 47050 508985938976 513550667632
dense sum H 16708726 max H 51898 numerator 2507947358492 rate 320
dense score upper bound 26 limit 9616 direct 285667130122
dense direct floor at deficiencies 0, 23 and 24 [804696877521, 515955678606, 506014159599]
shift sum H 2774293 max H 10795 numerator 40677331153 rate 28
shift score upper bound 0 limit 9616 direct 168949851
shift direct floor at deficiencies 0, 23 and 24 [317772351, 224543128, 221680435]
ok mask_relations 00-mask_relations
ok entropy_rank 00-entropy_rank
checked entropy_rank
ok entropy_measure 00-entropy_measure
checked entropy_measure
ok joint_entropy 00-joint_entropy
ok mask_relations 01-affine_profile
checked mask_relations
ok joint_entropy 01-joint_projection
ok joint_entropy 02-joint_response
checked joint_entropy
Passed arithmetic and fixture checks. The response bound remains open.
```
