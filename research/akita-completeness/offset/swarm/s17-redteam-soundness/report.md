Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES — no break of Theorem F found in nine attack directions; four statements in soundness-final.md are wrong or incomplete as written, none changes the bound.

`report.md` was NOT written: the harness refused the Write ("subagents return findings as text"). This message is the full report. The scripts and logs are in `offset/swarm/s17-redteam-soundness/`.

Base commit efbd142fd (branch akita-offset-completeness). Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, read from `~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f`; jolt-transcript 25d87ba; spongefish 0.8.0. Nothing built. F′ is unimplemented, so every experiment is a toy.

## Possible errors in soundness-final.md

**I1. P2 and G4 name the wrong separator between H_FS and the offset functions.** [run] [read]
- P2 says SHA3-256 and SHAKE256 are "not the transcript's duplex sponge" and are separated "by tag and padding".
- The transcript sponge is spongefish `DuplexSponge<KeccakF1600, 200, 136>`: zero initial state, overwrite absorb, no padding (`duplex_sponge.rs`, `with_permutation` and `absorb`/`squeeze`; `suites.rs:32`). That is the same permutation, rate and initial state as SHAKE256 and SHA3-256.
- H_off is therefore a restriction of the transcript's own sponge function: H_off(x) equals the first squeeze of a fresh transcript sponge that absorbed `x ‖ 1F 00…00 80` (whole 4,096-byte chunk, three chunks). Each H_dig step is likewise reproduced (8 blocks). Padding separates nothing, because pad bytes are ordinary absorbable bytes.
- The only separator is the first 32 bytes of the first block. For the transcript that is the session identifier, a SHAKE128 output (`setup.rs:134`, `proof_stream.rs:228`). `final_checks.py` part 1 compares the tags with 17 domain names and not with it.
- The conclusion survives: the v8 and v9 standalone session identifiers and jolt's differ from T_DIG and T_OFF (my derivation reproduces jolt's known answer `e4f7c585…`).
- Counterfactual: with session identifier := T_OFF and the rest of block one chosen suitably, the first H_FS squeeze equals an H_off stream, so A2 is false for that host. In embedded mode the host chooses the session identifier, the prover does not, and a real coincidence would also need a digest fixed point. Not reachable.

**I2. Attack rows A1 and F1 give a false reason.** [read] [run]
- "Each probe is a counted H_FS query" is wrong. H_dig and H_off are uncounted, and E_0 is keyed on preamble and application messages only, so all 262,528 L0 inner offsets can be recomputed for any number of candidate commitments with zero H_FS queries.
- The other reason given is sufficient: (F) holds for every fixed aux′. The toy confirms it with the offset vector chosen freely by the adversary.

**I3. E0's "every absorb" is not a function of what H_FS sees.** [run] [read]
- The sponge ignores absorb boundaries and empty absorbs; the side digest frames each absorb with LE64(|m|). Three absorb sequences give one H_FS challenge and three different d.
- So "siblings share F_h" (P1, P7) holds for stage inputs as message lists, but for sponge addresses it needs the absorb segmentation to be a function of the absorbed bytes. That is the published encoding's injectivity (`setup.rs:21-24`), which the proof does not cite. I did not verify it for every Akita message.
- The code already has an absorb the verifier never makes: `FoldWork::commit` does one empty absorb on the prover's live sponge and then replaces the sponge with the preview's (`proof_stream.rs`, around 935-952). E0 says the preview copies d on creation, but not that d is taken back on commit. This is a completeness and interoperability hazard (family of N8), not a soundness one.

**I4. Name clash.** [read] The paper (around lines 3794-3796) already uses "H_dig" for the terminal last-block digest, which soundness-final.md calls H_o. Rename the side digest before this goes to the author.

## Directions and verdicts

| # | Direction | Verdict |
|---|---|---|
| 1 | Grind nonces, restarts, commitment randomness to steer offsets | **FAILS BECAUSE** P13 / Proposition G1.4 holds for every fixed aux′. [exact] Modulus 4001, every statement × 64 offset vectors: a statement with no weak opening passes at most 1 of 4 challenges, for offset 0 and for adversarially chosen offsets alike. Steering enlarges the single-challenge set (217 → 730 statements), which no term of ε_int reads |
| 2 | Offsets known before a later message; non-short witness whose shifted limbs pass | **FAILS BECAUSE** P7 (range levels) and Proposition G3 (norm levels). [run] At a range-only level F′ accepts 84 of 4,096 attempts whose z the published verifier rejects. Over 600 prefixes × 27 reprogrammed challenges the largest accepted sibling difference is 4,094 ≤ 4,095. At a norm level 0 of 2,663 accepted attempts exceed the cap |
| 3 | Mix conventions or planes between levels | **FAILS BECAUSE** any shift that is a function of the shared prefix cancels in the sibling difference. [run] 100,000 trials over k ∈ {0,1,2}, plane 1, and another site's vector. It breaks C1 as written and completeness only |
| 4 | Offset wraps mod q | **FAILS BECAUSE** (87′): 4096·63² = 16,257,024 < q/2 (margin 132×), \|z_u^Z\| ≤ 2,111, and U′_dir ≥ q bars the direct route. [exact] A positive control at modulus 12,289 certifies energy 29 for a table of true energy 15,852,839, so (87′) is the check that matters |
| 5 | Aim for the capped sampler's fallback | **FAILS BECAUSE** P1 needs only totality and no step uses the offset distribution. [argued] |
| 6 | Digest omits or reorders a message | Non-siblings sharing offsets: **FAILS BECAUSE** Section 5.3. Siblings with different offsets: **UNDECIDED at the text level**, see I3 |
| 7 | Offsets on z_2..z_5 against the challenge filter | **FAILS BECAUSE** a filter is a witness-independent predicate on C (paper line 1360), response grinding is not a filter (line 4335), and offsets read no J entry (P1). [read] [argued] |
| 8 | Terminal stage | **FAILS BECAUSE** R1 and P11: the terminal uses clear values, and o^(5) is keyed at F_5, inside every later input. [read] [argued] |
| 9 | Replay across PROTOCOL_VERSION or schedules | **FAILS BECAUSE** session tag, PROTOCOL_TAG and descriptor are absorbed before any challenge (`proof_stream.rs:228, 263`) and R10 renames them. [run] The v8 and v9 session identifiers differ. No replay toy was run |

Positive controls fired in both toys: a late key (N2) lets 24 bad statements pass two challenges and gives a sibling difference of 4,147 > 4,095.

**Two notes that are findings without being attacks.**
- **Single-response range at L2 and L3.** The accepted set grows by the window (z ∈ [−2303, 2047] at L2). I found no step that reads a single-response ℓ∞ bound, but I checked only Definition 10.30, Theorem 10.31 (β̄_∞ = Δ^cert for the difference, line 5466) and Corollary 10.26. [read]
- **One mix that is not harmless.** u_e is read by two rows, (102′)/(103″) and (100′)/(101′). If they read different vectors, the verifier accepts an evaluation shifted by Σ ω (u − u′) and rejects the true one. R3 excludes it, but it is the one place where an indexing slip (Pack order at L0/L1 against the (g,c,i,t,u) order) is a wrong-statement bug and not only a rejection. [argued, algebra on E3; no experiment]

## Proposed text changes

1. **P2:** replace the separation bullets with "H_dig and H_off are restrictions of the same sponge function as H_FS (Keccak-f[1600], rate 136, zero initial state). They are separated from H_FS by the first 32 bytes of the first block alone: T_DIG and T_OFF against the session identifier. A2 assumes no session identifier under which Akita runs equals either tag." Add the session identifiers to `final_checks.py` part 1. Add to R2 that a host session identifier equal to T_DIG or T_OFF MUST be rejected.
2. **Optional hardening for G4:** use a function whose first permutation input cannot be a transcript first block, e.g. SHAKE128 (rate 168) with a non-zero tag byte in positions 136-167.
3. **A1, F1:** "fails. (F) holds for every fixed aux′ (P13). Offset probes are free: H_dig and H_off are not counted in Q."
4. **E0:** add "an empty absorb does not change d; the framing unit is the encoded message of the transcript layer; `FoldWork::commit` MUST install the preview's d together with its sponge." Add to P1 a citation that the absorb segmentation is a function of the absorbed bytes.
5. **Naming:** rename the side digest.

## Commands (from `offset/swarm/s17-redteam-soundness/`)

| Command | Exit | Result |
|---|---:|---|
| `python3 -I sponge_domains.py > sponge_domains.log` | 0 | 11 checks pass |
| `python3 -I toy_attacks.py > toy_attacks.log` | 0 | 15 lines pass; one (the L2/L3 window line) is a statement with no computation behind it, so 14 real checks |

`toy_attacks.py` exited 1 twice before the final run, on the part A positive control only. The first challenge set {1,2,3,4} contained its own differences, so the control could not fire; with {10,11,12,13} it does. The claims under test passed in all three runs.

## Not checked

- The sum-check realisation of the norm check. My toy verifier computes ‖y − o‖² directly; I did not rerun `final_checks.py` part 2.
- Inner Z_q offsets beyond algebra: no toy for the compression chain (P5) or the lift route at L0 and L1.
- Encoding injectivity of every Akita message (I3).
- Theorem 10.17, Lemma 10.2 and Lemma 10.14 beyond the passages quoted.
- The Blake2b transcript backend; I1 concerns the default Keccak backend.
- Exact line numbers for `duplex_sponge.rs` and `FoldWork::commit` are approximate.
- Completeness, chunked and offloaded schedules, the quantum model.

Files:
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s17-redteam-soundness/sponge_domains.py
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s17-redteam-soundness/sponge_domains.log
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s17-redteam-soundness/toy_attacks.py
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s17-redteam-soundness/toy_attacks.log
