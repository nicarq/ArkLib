Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES (minor: none changes N_d, M_0 or any bound at C1)

Base commit efbd142fd. Akita 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719. jolt-transcript 25d87ba6…. spongefish 0.8.0 (crate SHA-256 equals Cargo.lock's checksum).

**report.md was not written.** The Write tool refused a report `.md` file in this harness, so this hand-back is the full report. Everything else is in `offset/swarm/s13-code-facts/`.

## Possible errors in the proof or an earlier note

1. **Lemma 1.2 step 4 does not list every route to a public absorb.** [read; facts A7, A8, A11, A14, A14b] The helper calls themselves are all listed, but three routes that reach them are in neither the proof nor `code_facts.py`. All three run only with a setup batch.
   - `bind_outer_statement` is called on the main channel at `akita-prover/src/protocol/prove/execution.rs:371` and `prove/fold/sumcheck.rs:722`. This confirms referee-fixes.md error 2.
   - New: the Stage 3 slot absorb has a second caller. `bind_outer_prefix` (`prove/fold/sumcheck.rs:681`) calls `stage3_public_slot` at `akita-types/src/setup_claims/transcript.rs:172`. It sits in the `if let Some(inherited)` branch, which leaves before the ordinary slot absorb at `sumcheck.rs:716`, so a fold still absorbs at most one slot.
   - New: there are seven sum-check call sites, not six. `prove_setup_batch` (`akita-prover/src/setup_batch/mod.rs:32`) calls `prove_sumcheck` on its own channel, built at `setup_claims/transcript.rs:98-99`. That is also a third construction site of a live channel.
   - C1 is unaffected [run; R3, R10]: the logged 30-variable prove builds one live channel and makes 40 public absorbs, all in the five site families step 4 counts, with no Stage 3 absorb.
2. **Step 4's last sentence cites `setup_claims/transcript.rs:99-132` as "its own channel".** [read] Lines 98-115 are the standalone channel; line 132 is `bind_outer_statement`, which absorbs into the main channel. Same as referee-fixes.md error 2.
3. **"One preview per attempt, 5 steps each" is not exercised by a run for rejected attempts.** [run; R3] The logged prove made 7 previews for 7 kept attempts, so no attempt was rejected. Discarded previews are covered by code structure only (A15, A16, K4a to K4d).

## What was built

- `code_facts2.py` with `rustlite.py`: 79 facts, 145 mutations, exit 0, about 15 s. Log line: "every fact holds and every mutation is caught" (`code_facts2.log`).
- Each fact has an extractor, the proof's value, a relation (`==` or `<=`) and at least one mutation. It passes only if the real input holds and the same extractor misses the proof's value on every altered input.
- The harness tests itself first: a false fact, an unseen mutation, an unchanged input, an unapplied mutation, no mutation and a raising extractor all fail.
- While I was writing it, the harness caught a vacuous check of my own: call sites keyed by line hid a second call on the same line. Keys now carry an ordinal.
- Runs were made in my own pristine worktree `/tmp/akita-swarm/s13-code-facts` (HEAD, no planner patch): the plan dump, a full event dump of a 30-variable prove and verify, and the same prove with a counter at each of the ten prover-side absorb and construction sites. The instrumented run has the same event stream and proof length as the pristine one (R2).

## Coverage

| Area | Facts | What is extracted |
|---|---|---|
| Inputs | S1-S6 | revisions, Cargo.lock pins, spongefish source equals the .crate, default backend is Keccak |
| Lemma 1.2, static | A1-A20 | absorbing functions derived from spongefish and jolt by closure; every Akita call site; helpers and their callers; loops around each site; skips of empty messages; each prover message writes at least one byte |
| Lemma 1.2, runs | R1-R13 | counters against the event log; per-family and per-level public counts; N_d recomputed |
| K5 and K2 | K5a-K5g, K2a-K2c | first plan entry, plan totals, root shape, events before the L0 nonce, plan against events, builder order, the single challenge-draw chain |
| γ placement | W2a-W2c | terms of the Stage 2 oracle, compression oracle and input claim |
| K4 | K4a-K4g | statement order in `FoldPreview::new`, `grind`, `FoldWork::commit`, live commit, verifier; cited line numbers; attempt order in the real transcript |
| Domain strings | D1-D5 | the 17 names; all byte-string literals against T_DIG and T_OFF; version 8; 32-byte tags |
| Planner patch | P1-P8 | archived patch equals `git diff HEAD`; switch defaults; factor-1 rows equal published rows; patched and pristine plan dumps equal |
| L15 | L15a-L15c | digit map evaluated from the parsed Rust expressions; C1 rows L0 and L1; ρ_0, ρ_1 |

## Proof numbers as extracted (all equal the proof's)

| Proof value | Extracted | Label |
|---|---|---|
| creation of a channel: 3 | 1 (E0, specification) + 1 absorb in `init` + 1 in `from_parts` | [read] |
| prover-message absorbs ≤ 75,163 | code prints 75,163; C1 TSV 75,163; real proof 70,776 bytes with 1,009 such absorbs | [run] |
| empty commit absorbs: 7 | 7 FoldResponse runs, 7 nonces logged, 7 counter hits | [run] |
| public absorbs ≤ 73 | 73 recomputed from sites, 6 levels, 1 group; real run 40 | [exact], [run] |
| sum-check claims ≤ 7 per level, 43 total | 7 from call sites and the longest arity arm; real run at most 5 per level, 24 total | [read], [run] |
| previews: 5 steps | 3 + 1 + 1 from the function bodies; real run 35 steps on 7 previews | [read], [run] |
| attempts 6,291,712 | 256·(1 + 6·2^12); 6 and 12 extracted, 256 is P_256's | [exact] |
| per transcript 75,246; N_d 50,721,536 | same; real run 1,059 live steps | [exact], [run] |
| M_0 = 0 | 0 plan entries before FoldResponse{0}; 0 challenges before the L0 nonce on both sides | [run] |
| 498 once-only sites | 498 counted from the rows and printed by the code | [run] |
| γ on eq̃·w(w+1) only | `batching_coeff` appears in one top-level term of the oracle and one of the claim | [read] |

## Facts where the extracted value differs from the proof's

- Only the three unlisted routes of error 1.
- One side observation [read; D3]: among text literals, `"akita"` (`akita-setup/src/lib.rs:170`, a cache directory name) is a prefix of both edit tags. It is hashed nowhere, and the proof's claim about the 17 domain names and about byte strings holds (D1, D2).

## What I could not make falsifiable, and why

1. **Which site runs once per fold level.** R9's table is typed by hand. Sites, loops and callers are extracted, and R10 checks each family per level on one run; no whole-program call multiplicity is derived. [argued + run]
2. **C1 itself.** The plan dump and both prove runs use the published fp32_dense 30-variable row. C1 differs in the L5 cap only (P6), and pristine code cannot load it. That the cap leaves the plan and absorb counts unchanged is not checked here. [not done]
3. **Rejected attempts.** One run, zero rejections (error 3).
4. **"At most" over all honest runs.** A run is one sample; the static facts bound sites and loops, not every path.
5. **Types and features.** `rustlite.py` matches names, not types, and treats all `cfg(feature)` code as live. It over-counts (A2 classifies three `Vec::append` hits). It would miss an absorb through an API outside the five external files of A1, a macro-generated name, or an `.into()` construction. A20 rules out renamed imports and function values.
6. **Names to symbols.** That `batching_coeff` is γ and `binary_batching` is ζ_bin is read from the names, not traced to the challenge sites. [read]
7. **Specification inputs.** E0's `d := H_dig(T_DIG)`, one digest step per absorb, and P_256's 256 root phases are not code.
8. **Patch neutrality in general.** P3 parses the switch defaults and the two cap factors. The other hunks restructure control flow; neutrality is shown by run on one row only (P5, P7, P8). [run]
9. **Pinned values.** The log tags each proof value `md` (parsed from completeness-final.md), `list` (parsed from the cited artifact) or `pin`. A pin is a structure I typed after reading code and proof side by side. The mutation shows the check can fail, but the match to the proof's sentence is my reading.

## Not checked

- Lemma 1.2 step 2's citations of the proof-byte model (`runtime.rs:686-700`, `fold_grind.rs:111-120`, `tail_segments.rs:42-46`, `proof_size.rs`). Replaced only by the run: the code prints 75,163 and the real proof is 70,776 bytes.
- The L15 to L17 citation list of the old part 2 (dense paths, source profiles, sampler). Only the digit map, the plan rows and ρ are redone.
- K5's citation that validation rejects a non-packing root (`schedule.rs`). Replaced by the plan's own root method (K5c).
- The same vacuous pattern in `soundness-final/final_checks.py` part 2 (out of slice).
- `completeness-final/final.py` still imports `digest_bound` from the old `code_facts.py`; R12 recomputes the same total from extracted values.

## Proposed text changes (not applied)

completeness-final.md, Lemma 1.2 step 4:
- Replace "is listed and classified in `code_facts.log` part 1, and the check fails if a site is unclassified or missing" with "is extracted and classified in `swarm/s13-code-facts/code_facts2.log` (facts A1 to A11, A14, A20), each with a mutation that the check catches".
- Replace the last sentence with: "Three routes run only when the proof carries a setup batch, which C1 does not: `bind_outer_statement` on the main channel (`execution.rs:371`, `fold/sumcheck.rs:722`, absorbing at `setup_claims/transcript.rs:132`); the Stage 3 slot through `bind_outer_prefix` (`fold/sumcheck.rs:681`, `setup_claims/transcript.rs:172`), which takes the place of that fold's ordinary slot absorb; and `prove_setup_batch` (`akita-prover/src/setup_batch/mod.rs:16-51`), which proves one sum-check on its own channel (`setup_claims/transcript.rs:98-99`). The logged 30-variable prove builds one channel and makes no public absorb outside the families counted above (`code_facts2.log` R3, R10)."
- After `opening_reduction.rs:112` in the "at most 7 per fold level" parenthesis, add: "a seventh call site, `setup_batch/mod.rs:32`, is on the standalone channel".
- Files table: add a row for `offset/swarm/s13-code-facts/code_facts2.py`.

## Commands and exit codes

```
git -C /tmp/akita-w2/akita worktree add /tmp/akita-swarm/s13-code-facts HEAD                               # 0
cargo build -j 4 --release -p akita-planner --features catalog-gen --example k5_plan_dump                  # 0
cargo build -j 4 --release -p akita-pcs --features logging-transcript --example k5_events_all              # 0
./target/release/examples/k5_plan_dump                                                                     # 0
RUST_MIN_STACK=268435456 K5_NUM_VARS=30 K5_ALL=1 ./target/release/examples/k5_events_all                   # 0 (pristine)
python3 -I instrument.py /tmp/akita-swarm/s13-code-facts                                                   # 0
cargo build -j 4 --release -p akita-pcs --features logging-transcript --example k5_events_all              # 0
RUST_MIN_STACK=268435456 K5_NUM_VARS=30 K5_ALL=1 ./target/release/examples/k5_events_all                   # 0 (instrumented)
python3 -I code_facts2.py > code_facts2.log                                                                # 0
python3 -I offset/fixes-final/code_facts.py   (old script, for reference)                                  # 0
```

The examples are `referee-fixes/k5_plan_dump.rs` unchanged and `referee-fixes/k5_events.rs` with a `K5_ALL` switch that prints every event. `code_facts2.py` reads `/tmp/akita-w2/akita` (HEAD, and its working-tree diff for P1), the two cargo source directories and `runs/`. The worktree `/tmp/akita-swarm/s13-code-facts` is left in its instrumented state (693 MB target). No commit, push or edit outside my directory.

## Files (all under /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s13-code-facts/)

- code_facts2.py
- code_facts2.log
- rustlite.py
- instrument.py
- runs/plan_dump_pristine.log
- runs/events_all_pristine_nv30.log
- runs/events_all_probe_nv30.log
- runs/instrumentation.diff
- runs/k5_events_all.instrumented.rs
- runs/build_plan.log, runs/build_events.log, runs/build_events_probe.log
