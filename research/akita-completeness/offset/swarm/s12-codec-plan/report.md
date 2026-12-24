Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

No error proved in the paper, the two proofs or the earlier notes within this slice. K1 to K4 each hold by a run. `report.md` was NOT written: the Write tool refused a report file for a subagent, so this hand-back is the full report. Scripts and logs are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s12-codec-plan/`.

Base commit efbd142fd. Akita 999b59f0, jolt-transcript 25d87ba, spongefish 0.8.0. Own worktree `/tmp/akita-swarm/s12-codec-plan` = 999b59f0 + `pricing/planner-probe.patch` (applies clean, equals the `/tmp/akita-w2/akita` diff) + three examples + one prover-side test switch (`fold_grind_test_switch.patch`; verifier untouched).

## Issues (wording or sourcing; none changes a theorem)

1. **E_plan now has a derivation: E_plan = 1,715** [run]. It is `expanded_query_count` of C1's plan. C1's plan equals the published row's plan run for run (519 runs), although the schedules differ. "E_plan ≤ 2^16 (cited input, A4)" is true and no longer needs citing. H(256) = 2^41.6141 with the measured value [exact]. The completeness proof does not use E_plan.
2. **ε_pow = 2^-162.05100 reproduces and is valid, but 4.003 bits loose** [exact]. Charging each search at its own plan target gives 2^-166.054. It still dominates ε(0).
3. **The plan multiplicities above 64 (1,025, 111, 31, ...) are not codec messages** [run]. They are fold-challenge group runs: one sampler squeeze each, priced as coordinates + 1. The largest field challenge message has 26 elements. The codec has one rule for every length.
4. **The sampler's "2^-161" (stream.rs:25-29) is at an unproved sizing rate.** At the certified rate, run-out is 2^-80.135, 2^-79.654, 2^-79.091 for L4, L5, T [exact]. The proof uses 2^-79 inside g_k, with run-out rejecting one attempt, which matches the code. Read as an abort it would cost 2^-57.98 over 256 × 4,096 attempts; the proof does not do that.

## 1. K1 to K4

| Premise | Falsifying observable | Test | Result |
|---|---|---|---|
| K1 codec | compiled `challenge_bytes` differs from the stated rule; a field message with more than 64 elements | compiled codec tabulated for 4,234 lengths against a port of the rule; every challenge message of a 30-variable prove and verify logged | **HOLDS** [run]. Port equals code on all lengths. 498 field messages, lengths {1: 481, 2: 5, 4: 4, 5: 2, 17: 2, 18: 1, 20: 1, 22: 1, 26: 1}. Length 1,048,560 fits the 2^24-byte cap; 1,048,570 is refused |
| K2 one plan entry per field message | a Challenge record not directly after its own proof-of-work records; count ≠ 498 | the 519 plan runs walked against the verifier's event stream in three runs; grep of every draw route | **HOLDS** [run, read]. Events follow the plan run by run. Only non-test caller of `ext_challenges` is `replay.rs:218`; `.challenges(` is called only at `proof_stream.rs:831` |
| K3 proof of work | prover's counter is not the least passing one; verifier accepts a failing counter or one ≥ 2^(g+7) | `s12_pow`: g = 1..12, 8 sessions each, predicate evaluated independently through the prover's sponge oracle | **HOLDS** [run], 96 of 96. Verifier also accepts every non-minimal passing counter below 2^(g+7) and rejects the first passing one at or above it |
| K4 attempt order and previews | event order differs; verifier rejects; preview/live mismatch error | event order at all 7 folds in three runs; cited lines checked | **HOLDS** [run, read]. Order is FoldResponseNonce, GrindingNonce, GrindingCheck, fold Challenge, then next-witness ProofAtoms (terminal message at T). Cited lines of `proof_stream.rs` (935-950, 960-969, 985-992) and `replay.rs` (378, 399, 573, 592) are as stated |

## 2. Codec pool rule, exact failure per message

Rule (jolt-transcript `challenge.rs:162-185`): n = 4·len coordinates; least k with (k + 1)(25 − ⌈log2(n + k)⌉) ≥ 161; candidates rounded up to even; refused when the margin is ≤ 0 or bytes exceed 2^24. Same path for every length. ρ = 99/2^32.

| len | k | candidates | bytes | log2 Pr[fail] exact | messages |
|---:|---:|---:|---:|---:|---:|
| 1 | 7 | 12 | 48 | −220.554 | 481 |
| 2 | 7 | 16 | 64 | −214.854 | 5 |
| 4 | 8 | 24 | 96 | −208.017 | 4 |
| 5 | 8 | 28 | 112 | −205.616 | 2 |
| 17 | 8 | 76 | 304 | −191.284 | 2 |
| 18 | 8 | 80 | 320 | −190.581 | 1 |
| 20 | 8 | 88 | 352 | −189.280 | 1 |
| 22 | 8 | 96 | 384 | −188.098 | 1 |
| 26 | 8 | 112 | 448 | −186.015 | 1 |

- Sum over one transcript's 498 messages: 2^-185.495 [exact]. The proof's 2^-161 per message holds with 25 bits to spare.
- Exact maximum over len 1..64: 2^-184.220 at len 30. Upper bound over len 65..4,200, 65,536 and 1,048,560: 2^-194.44 at len 253. So lengths above 64 are safe, and none occurs.
- The seven fold messages are sampler messages: 16,384 / 1,776 / 488 / 200 bytes at L0 to L3 (unfiltered, candidates = count, cannot fail) and 2,800 / 2,688 / 2,456 bytes at L4, L5, T.
- The δ row's "M_1 < 2^32" holds with M_1 = 498.

## 3. E_plan

1,715 = 7 + 7 + (1,025 + 111 + 31 + 13 + 9 + 8 + 6) + 498 [run]. H(256) = 2^41.6141 at 1,715 and at 2^16; 2^42.0219 at 2^32 [exact]. The largest target in the plan is g = 12, so 2^19 hashes per search is right. The check at `soundness-final/final_checks.py:502` ("S2 at Q_max = 2^42 holds only under the argued bound") now rests on a measured count.

## 4. ε_pow

- Plan targets [run]: fold work L0 10, L1 6, L2 4, L3 to T 3. Once-only sites: 16 at g=1, 288 at g=2, 180 at g=3, 1 at g=4, 7 at g=5, 4 at g=8, 2 at g=12; total 498. Every entry has nonce width g + 7; every FoldResponse entry has width 12.
- Per search, exactly (1 − 2^-g)^(2^(g+7)): 2^-256 (g=1), 2^-212.499 (2), 2^-197.269 (3), 2^-190.688 (4), 2^-187.612 (5), 2^-186.123 (6), 2^-185.027 (8), 2^-184.755 (10), 2^-184.688 (12); all below e^-128 = 2^-184.665.
- Per-target union 2^-166.054, of which L1's 256 × 4,096 searches at g = 6 are 2^-166.123.
- Non-minimal fold nonces [run]: with the prover forced to start at nonce 5, and at nonce 200, all 7 levels kept that nonce and the unmodified verifier accepted. `replay.rs:589-602` checks only the 12-bit width.
- A proof-of-work failure on a preview aborts the stock prover, as P_256 specifies [read].

## 5. Sampler loop at L4, L5, T

- **Bounded** [read, run]: one fixed-length squeeze holds 172, 165, 151 candidates of 130 bits for W = 8, 7, 5; `first_accepted` (`stream.rs:473-515`) scans once and returns `None` on run-out. Pools equal a port of `pool_len`.
- Prover: `None` becomes `Ok(None)`, so the next nonce is tried, up to 4,096 (`fold_grind.rs`, both loops). Verifier: `None` is `InvalidProof` (`fold/challenges.rs:31`).
- This matches completeness.md R4 and g_k = (1 − 2^-79)(1 − 0.00091)^k. At α = 0.480273907 the run-outs are 2^-80.208, 2^-79.725, 2^-79.159.
- L0 to L3 are unfiltered and L4, L5, T filtered, in both the published and the C1 schedule [run].

## Proposed text changes

- completeness-final.md 6.4, append: "Charging each search at its own target from the plan (fold work 10, 6, 4, 3, 3, 3, 3; once-only 16, 288, 180, 1, 7, 4, 2 sites at g = 1, 2, 3, 4, 5, 8, 12) gives 2^-166.054 (`swarm/s12-codec-plan/s12_analysis.log` part E). The stated bound is kept."
- completeness-final.md K1, after "at most 64 elements": "A logged 30-variable run has 498 field messages of lengths 1, 2, 4, 5, 17, 18, 20, 22 and 26; each fails with probability at most 2^-186.0."
- completeness-final.md K5, add: "C1's plan equals the published row's plan run for run (`swarm/s12-codec-plan/plan_C1.log`) [run]."
- soundness-final.md A4, lines 470 and 650: replace "E_plan ≤ 2^16 (cited input)" by "E_plan = 1,715 (C1's plan, run)".

## Not checked

- The α certificate, the inner set I and its mass 0.00091 (only the pool arithmetic given α).
- Model M (uniform squeezed bytes).
- Verifier rejection of a fold nonce ≥ 4,096, and codec pool exhaustion: read only.
- Claim-batch and setup-batch messages (`opening_claims.rs:284`, `setup_claims/transcript.rs:37`): not exercised at C1.
- The other inputs of H(256) (1,411,072 group queries, absorb counts).
- Workspace `cargo test` and clippy: no code change is proposed.

## Commands (all exit 0)

```
git -C /tmp/akita-w2/akita worktree add /tmp/akita-swarm/s12-codec-plan HEAD
git apply offset/pricing/planner-probe.patch          # in the worktree
cargo build -j 4 --release -p akita-planner --features catalog-security --example s12_plan
./target/release/examples/s12_plan published                                        > plan_published.log
W2_CAPMUL_4=1 W2_CAPMUL_5=1.1 W2_CAPMUL_T=1 ./target/release/examples/s12_plan plan > plan_C1.log
W2_CAPMUL_4=1 W2_CAPMUL_5=1 W2_CAPMUL_T=1 ./target/release/examples/s12_plan plan   > plan_factor1.log
cargo build -j 4 --release -p akita-pcs --features logging-transcript --example s12_events
S12_CODEC_TABLE=1 ./target/release/examples/s12_events                              > codec_table.log
RUST_MIN_STACK=268435456 K5_NUM_VARS=30 S12_LOG_NONCE=1 S12_FIRST_NONCE={0,5,200} ./target/release/examples/s12_events > events_nv30_first{0,5,200}.log
cargo build -j 4 --release -p akita-transcript --features prover --example s12_pow
./target/release/examples/s12_pow                                                   > pow.log
python3 -I s12_analysis.py > s12_analysis.log         # ALL CHECKS PASS
```

Files in the swarm folder: `s12_plan.rs`, `s12_events.rs`, `s12_pow.rs`, `fold_grind_test_switch.patch`, `plan_published.log`, `plan_C1.log`, `plan_factor1.log`, `codec_table.log`, `events_nv30_first0.log`, `events_nv30_first5.log`, `events_nv30_first200.log`, `pow.log`, `s12_analysis.py`, `s12_analysis.log`. Open `s12_analysis.log` first. The worktree's `target/` is 734 MB and can be deleted.
