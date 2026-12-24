Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

No finding breaks a theorem. Five are wording errors or contradictions between the two proof documents; eight specification choices are still open.

Deliverable: `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s20-normative-spec/spec.md` (529 lines). Part A is the edit as a diff against the paper (A0 to A14, each with the paper quote and line, new text, who computes, code site at 999b59f0). Part B is the audit (B1 to B20, both quotes each). Part C is the one-page author summary.

`report.md` was not written: the harness refused the write ("Subagents should return findings as text"). This hand-back is the report; the rerun logs are beside spec.md.

Base commit efbd142fd. Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, read with `git show HEAD:<path>` in `/tmp/akita-w2/akita`; no build, no worktree.

## Possible errors (each provable from the quoted text)

1. **[read] Wrong equation number in both documents.** Both call `K_2 ξ_2 = p` "(48)". Paper line 2236: (48) is `Mx̂ = p`, the depth-0 row; `K_L ξ̂_L = p` is the last relation of (47), line 2232. Sites: soundness-final.md E3 and P5; completeness-final.md 2.1 and the Lemma 3.4 table; `final_checks.py` part 5 title. Proposed text: "the last relation of (47), K_2 ξ_2 = p, unchanged".
2. **[read][exact] R7's bound has a second code site neither document names.** `akita-params/src/sis/physical_l2.rs:220-241` and `250-316` hard-code `(fold_basis/2)²` for block selection, (87) and U_dir. The verifier calls it at `stages/physical_l2_norm.rs:166-167`, before the cited site (182-197). With only the cited site changed, the code checks (87) and U_dir, not (87′) and U′_dir as R7 requires. At C1 both pass (4,096·63² = 16,257,024 < q/2; U_dir ≥ q). Proposed addition to E5: "and the shape validation in `akita-params/src/sis/physical_l2.rs:220-241, 250-316`, with B′_0 in place of b/2 on plane 0".
3. **[read] R8 does not say which value the ℓ2 cap tests.** soundness-final.md R8: "The prover MUST admit on y, decompose y, and reject a dropped final carry." completeness-final.md Definition A: range on y (A3), "‖z_h‖² ≤ S_max,h" (A4). `accept_toy.py` line 365 tests range on y and norm on z. A prover testing the cap on y is rejected when ‖y‖² ≤ S_max < ‖z‖². Proposed R8: "The prover MUST test the range (147) on y and the cap S_max on z = y − o, decompose y, and reject a dropped final carry."
4. **[read] Attempt counts disagree.** soundness-final.md E5: "N = 256 root phases and 4,096 attempts per fold". completeness-final.md: "Each of L1 to T tries up to 4,096 nonces"; fold 0 runs one attempt per phase with nonce n < 256. Neither states the verifier's nonce set at L0. Proposed: bind N_try,h = 4,096 for every stage (verifier) and N = 256 (prover policy) as separate fields.
5. **[read] The normative text is split.** completeness-final.md 2.1: "The normative text is soundness-final.md Sections 1 and 2". Its verdict then adds four requirements absent from those sections: terminal encoding admission, restart from Σ_0, commit installs the preview's d, the empty absorb of `FoldWork::commit` (`proof_stream.rs:945-949`) must not stay in d. E0 read literally ("Every absorb of a byte string m") steps d on that empty absorb. N8 cites "R6 requires cloning d"; R6 does not mention cloning.

## Other findings (spec.md Part B)

- B6 [read]: Definition A and P_256 are defined only in completeness-final.md.
- B7 [read]: toy coverage. `accept_toy.py` has objects t, e, H1, resp only: no F1, F2, H2, no (105′), no (47′), no scalar row (100′)/(101′), no lift route, no L2 window, no root loop; toy tags, chunk 16, unaligned messages. `final_checks.py` derives o^(4), u_t^(5), u_e^(4) only.
- B8 [read]: `final_checks.py` line 222 uses per-claim bound 12 where R7's formula gives 7, so its "k = 2 accepts" line is for a looser verifier than R7.
- B9 to B16 [read], open choices:
  - coordinate order inside a site (linear order of (g, c, i, t, u); u_e at trace levels where (101) has no (t, u); group in the tag or in the index; coefficient order);
  - tag level of T_{h+1} objects (all sources agree on h+1; E0 does not say it);
  - exact position of E_h when v_pub is several absorb calls;
  - what counts as an absorb (spongefish `init`, the keccak256-digests build, whether the length counts padding);
  - byte encoding and location of the digest additions (instance descriptor or grinding policy bytes);
  - cap rounding (only the script says "rounded up"), and C1 is not producible from the bare revision;
  - d after F_5, and F_h at a fold with 0 work bits;
  - XOF request length.
- B17, B18 [read]: the sign of the chain-row targets is not stated in the quotient-free sentence; names clash (V_{α,τ1} vs V^Q, F′, C1, E1, F3, ẑ_a, W/G labels).
- B19 [read]: `offset/README.md` still says "below 2^-129" and "fourteen code layout facts, four codec facts".
- B20 [read][exact]: in `stage2.rs:309-342` m_τ1(r_2) is three separate weights; ũ(r_2) must multiply all three and not the `physical_l2_oracle` weight.

## Checks that passed

- [run] Both toys rerun, exit 0, output byte-identical to the stored logs.
- [exact] E1 site lengths sum to 619,520 and 245,760; D = 91,652,480; L5 cap = ⌈1.1 × 1,457,283,367⌉ = 1,603,011,704; radius 98.56% of the 2^44 key.
- [run log read] At C1 every fold and the terminal has a `FoldChallengeWork` entry (10, 6, 4, 3, 3, 3, 3 work bits), so F_h is defined at every level (`referee-fixes/k5_plan_dump.log`).
- [read] The four sources agree on the digest step, the H_off input, both samplers, the keys, plane-0 subtraction, the unshifted binding and the γ / ζ_bin placement.
- [exact] New cost figures in Part C: 228 SHAKE256 calls and at least 20,169 Keccak permutations per verification when squeezed on demand (147,677 if 32 bytes per element are always squeezed, as the scripts request); expected root phases at most 1/(1 − B) = 1.83.

## Commands (all exit 0)

- `python3 -I <offset>/completeness-final/accept_toy.py > accept_toy.rerun.log`
- `python3 -I <offset>/soundness-final/final_checks.py > final_checks.rerun.log`
- `diff -q` of each rerun log against the stored log (no difference)
- inline `python3 -I -c` for the sums, chunk and permutation counts, cap and 1/(1 − B)
- `git -C /tmp/akita-w2/akita show HEAD:<path>` and `git grep … HEAD` for each code site marked [read]

## Not checked

- No proof step of either document was re-derived; this slice compared wording.
- Code sites marked [cited] in spec.md were not reopened (`opaque/recursive/commit.rs:115-154`, the backend probe kernels, `fold/challenges.rs`, `fold/mod.rs`). The verifier files in A6 were located by name only; the scalar-row file is a guess.
- Whether any absorb call sits between ṽ and v_pub in the code (B11).
- Whether each logged event is exactly one absorb call (the 1,056 figure in Part C).
- No timing: verifier and prover time are unmeasured.
- Lean file not rebuilt; planner not rerun.
