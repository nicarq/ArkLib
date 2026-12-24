Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

No quoted result fails in a way that breaks Theorem F, Theorem 3.10 or Theorem 8.1. Eight items need a text change; one (I4) is a mismatch between the paper's model and the code that both the published protocol and F′ inherit.

Note on files: the harness refused my write of `offset/swarm/s08-quoted-results/report.md` ("subagents should return findings as text"), so the full report is this message. `checks.py` and `checks.log` are in that folder (26 PASS, exit 0). Nothing else was written.

Base commit efbd142fd; Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719. Line numbers are `refs/akita.txt` (text extraction, not the PDF). Labels: [exact] = `checks.py`; [read] = reading of paper, documents or code; [argued] = reasoning not turned into a computation.

## 1. Issues (one line each, then detail)

- I1 [read] soundness-final Section 11 lists Lemma 10.34 as quoted with hypotheses checked; its statement is about G ẑ and does not apply to F′. Proof of F uses Proposition G3 instead, so only the label is wrong.
- I2 [read] P15 checks the wrong hypothesis of Lemma 10.47 (tag separation). The needed one (no offset key covers a digest position) is unstated but holds.
- I3 [read] A2 in soundness-final names independence from H_FS only; Lemma 10.20, Theorem 10.45 and Lemma 10.47 need independence from H_setup (S) and H_o too.
- I4 [read] E2, Lemma 10.2 and the "indexed" fold stage of Proposition 10.44 describe per-coordinate streams; the code squeezes one message per group and pools candidates. Inherited, not caused by the edit.
- I5 [read] completeness-final Lemma 3.9(a) cites Theorem 5.1 for completeness; Theorem 5.1 has only soundness and honest-abort clauses.
- I6 [read] P4's "Lemma 7.1 [quoted; hypotheses unchanged]" needs one sentence: the unreduced offset target is not a degree-below-d target.
- I7 [read] Both documents call the new side digest H_dig, which is the paper's name for the terminal digest oracle (lines 3794 to 3796).
- I8 [read] P14 does not check membership in family F1 to F3, which Definition 9.2 presupposes (line 4014).

**I1.** Lemma 10.34 (5569 to 5590) concludes `E_int(ẑ) = E_resp ≤ S_max` and `‖z‖² ≤ E_resp` for `z = G ẑ`; its proof uses Lemma 6.4 and Proposition 6.5 on the committed planes and "injectivity of the response-digit map and monotonicity under centered reduction" (5585). In F′ the committed digits decompose y = z + o, so as stated it certifies ‖G ŷ‖², the excluded k = 0 convention. P9 and P10 use G3, so Theorem F is unaffected. Only the error count (185) is reused, unchanged. Corollary 10.35(ii)'s proof is "Lemma 10.34 and Corollary 10.26" (5607), so it too needs G3 substituted.
Proposed text (Section 11): "Lemma 10.34: not quoted. Its statement is about G ẑ and is replaced by Proposition G3. Only its error count (185) is used, unchanged. Corollary 10.35(ii): quoted with Proposition G3 in place of Lemma 10.34 in its proof."

**I2.** Lemma 10.47 requires that Π_H's verifier "accepts exactly when these checks pass and the verifier of Π accepts the expanded proof" (6352 to 6354). The side digest absorbs bytes as absorbed: 32-byte digests in Π_H, full blocks in Π. The two verifiers compute the same offsets only if no key covers a digest position. This holds: the last key is F_5, before the successor payload carrying δ_t (E1 order; paper line 6411); δ_e is later; T has no offsets (R1). d after F_5 differs between Π and Π_H but nothing reads it.
Proposed text (P15): "Every offset key (E_h, F_h for h ≤ 5) is a prefix that ends before δ_t is absorbed, and T derives no offset (R1). So the verifier of Π_H and the verifier of Π on the expanded proof compute the same offsets, which is the form Lemma 10.47 requires (lines 6352 to 6354). The side digest after F_5 differs between the two and is never read."

**I3.** Lemma 10.20 (5017): "(z, O) sampled independently of S". Theorem 10.45 (6205): same. Lemma 10.47 (6348): H_o "independent of H_FS, of H_setup, and of the other types". completeness-final's model M states all five independent; soundness-final's A2 does not. Input domains are disjoint in the code: setup XOF input starts LE64(6) ‖ "domain" (`akita-types/src/proof/setup.rs:318-331, 368-373`) against the 32-byte T_OFF; the terminal digest hashes the 32-byte tag `akita-pcs/field-digest/v8` first (`akita-transcript/src/proof_stream/digest.rs:17, 28-34`) against T_DIG.
Proposed text (A2): "H_dig and H_off are drawn independently of H_FS, of H_setup (hence of S) and of the terminal digest oracles H_o."

**I4.** Paper: "coordinate u of a fold challenge reads its draws from its own coordinate stream … No stream depends on the answers of another" (4277 to 4283); E2 (3990 to 3996); "Every fold coordinate is read from its own coordinate stream, so the stage is indexed" (5965 to 5968); and "The implementation expands each stream with SHAKE from the group's transcript seed" (4281). Code: one message per group squeezed from the sponge, candidate j is bits [jK, (j+1)K), and for a filtered family "the first `count` accepted candidates are the challenges" from one pool (`akita-challenges/src/sampler/stream.rs:1-30`; `akita-transcript/src/proof_stream.rs:45-50`). So at L4, L5 and T a coordinate is not a separately addressed entry. P14 marks E2 "unchanged", true against the published code, but neither protocol meets E2 as written.
Consequence [argued]: given no run-out the accepted tuple is uniform on the product of accepted sets, so the stage can be read as an ordinary flat stage of Lemma 10.14 with error ε_cw,h per queried key. (210) with (Q + 1)·ε_int is unchanged. In (211) a fold key weighs W_h/|C| instead of 1/|C|; the largest is 2^-118.09 at L0, below the ring-reduction weight 4095/|E| = 2^-116.00, so ϵ_max and the Section 7.2 table are unchanged [exact]. I did not prove the conditional-sampling condition of Lemma 10.14(ii) for the pooled message.
Proposed text (P14 row E2 and Section 11 "Assumed"): "E2 and the indexed fold stage of Proposition 10.44 are the paper's model (separately indexed coordinate streams). The code at 999b59f0 squeezes one message per group and, at L4, L5 and T, takes the first accepted candidates of one pool. Theorem F is stated in the paper's model. In the code's form the fold stage is one address of weight ε_cw,h; (210) is unchanged and ϵ_max in (211) is unchanged at this schedule."

**I5.** Theorem 5.1 (2485 to 2498) states soundness and honest abort only. That honest column partials, sum-check (54) and final products pass comes from the construction in Sections 3.7 and 5.2 and is asserted in one sentence in the proof of Lemma 10.7 (4493 to 4497). The edit does not touch these checks (they read w^(h+1) and its claim, no offset).
Proposed text: "each check is an identity by the construction of Sections 3.7 and 5.2, which the proof of Lemma 10.7 asserts and this note does not re-derive; Lemma 3.1 covers (54)". List under "cited" in Section 9.

**I6.** Lemma 7.1 takes targets of degree below d_b (3390, 3442 to 3448). At L0 and L1 the offset term is the unreduced product c_i(α)·u_i(α), degree up to 2d − 2. The lemma applies after reading offsets as extra public columns (w′ = (w, u), M′ = [M | −c]); the D.2 proof (8703 to 8713) uses only that everything is fixed before α. P4's own degree argument is also correct.
Proposed text (P4): replace "[quoted; hypotheses unchanged]" by "[quoted, with the offsets read as public columns of the witness, fixed before α by P3]".

**I7.** Rename the side digest (for example H_side) or add one line to both model sections; the author will read "H_dig" as his terminal digest oracle.

**I8.** The edit changes no method, route, compression path or ring-check tag, so membership is the published schedule's. Proposed P14 row: "F1 to F3 | unchanged; the edit changes no method, route, compression path or ring-check tag".

**Paper proofs that are incomplete or heuristic, inherited [read]:**
- H1. Duplex sponge modelled as a random oracle on message keys, no error term (4678 to 4683). Both documents already say so.
- H2. Coordinate-stream model against the code (I4).
- H3. Lemma 10.7's proof asserts the honest identities in one sentence. completeness-final re-proves the edited rows by linearity but takes the packing fold-evaluation row (102), scalar rows (100), (101) and tensor-reduction checks from that assertion.
- H4. Theorem 5.1(2), behind 94/q^4, has a four-line proof (8673 to 8677). It depends on the opening point, not the witness, so neither the edit nor the restart policy enters. I did not re-derive that θ_g is a nonzero polynomial for every point.
- H5. Lemma 10.42 and Proposition 10.44 are stage-by-stage sketches (6020, 6074). P10 and P12 inherit that level outside the steps they redo.
- H6. Lemma 10.14(ii) and Appendix E.1 rest on the sampling game of [43, Lemmas 8.2, 8.3], cited.
- H7. Gadget lift rule (line 1406) is stated without proof; true for q and every base used [exact].

## 2. Table

S = soundness-final.md, C = completeness-final.md. "handled" = the document re-proves the affected step.

| # | Paper result (lines) | Where used | Quote accurate | Hypotheses met in F′ at C1 | Proof affected by edit |
|---|---|---|---|---|---|
| 1 | H_setup, H_FS as restrictions of one oracle (1957-1959) | S A1, P2, G1.4 | yes | yes, but A2 must name H_setup and H_o (I3) | no (model) |
| 2 | (36), Δ_setup (1945-1956, 6286) | S Theorem F | yes | yes | no |
| 3 | Fiat-Shamir profile, nonce sets in digest (1885-1893) | S 7.5, R10 | yes | yes | no |
| 4 | Gadget lift rule (1381-1406) | C 3.3(a),(b) | yes | yes [exact] | no (H7) |
| 5 | Lemma 3.4 (1542-1552) | C 1.3, 3.5(a) | yes | yes | no |
| 6 | Theorem 3.3, Figure 2 | C Lemma 3.1 (own proof); S via 10.42 | yes | yes, degree 3 kept | no |
| 7 | Definition 3.7 (1691-1710) | S Theorem F | yes | yes: root relation unchanged by R1 | no |
| 8 | (47), (48), Lemma 4.3 (2227-2272) | S P5 | yes | no as stated: rows carry offsets | yes; handled (P5, equal offsets) |
| 9 | Theorem 5.1(2) (2492-2496; 8673-8677) | C 6.3, δ | yes | yes | no; terse (H4) |
| 10 | Theorem 5.1 as completeness | C 3.9(a) | **no** (I5) | yes | no |
| 11 | Figure 4 order (2779-2839), line 2786 | S E1, P3; C L12, 6.3 | yes | yes; figure omits the proof-of-work nonce, E1 adds it from code, Remark 10.18 covers it | no |
| 12 | Range check (79), (80), 2865-2871, 2904, 2925 | C 3.6; S G3 | yes | yes | no |
| 13 | (81)-(84), (86)-(90), (92), (93), 3031-3040 | S 6.1; C 2.2 | yes | edited on purpose; (92), P_bind kept | n/a |
| 14 | Lemma 6.4, Proposition 6.5, D.1 (3094-3099, 8691-8699) | S G3; C 3.7 | yes | no as stated (z′_0 is not a digit plane); restated 6.4′, 6.5′ | yes; handled: D.1 uses only the bound and bilinearity; (87′) holds [exact] |
| 15 | Figure 5, rows (100)-(106) | S E3, P4 (U3); C 3.4 | yes: z_g only in families 1, 2 | yes | n/a |
| 16 | Lemma 7.1 (3454-3465; 8703-8713) | S P4; C 3.5(a) | yes | yes after I6's reading | no |
| 17 | Lemma 7.3, (117)-(120) | C 3.5(b); S E3 | yes | yes | no |
| 18 | Theorem 7.4 (3551-3569; 8722-8729) | S P4; C 3.5(b) | yes in substance; the words in quotation marks paraphrase 3551-3552 | yes: every key ≤ F_h precedes C_{W,h+1} and α | no |
| 19 | (123)-(126), (132), Figure 6 | S E4; C 2.2, 3.8 | yes: γ on eq̃ only | (125′) is the edit | n/a |
| 20 | (127), Section 8.2, (128)-(131), 3761, 3782 | C 2.3, 3.9; S P11, P15 | yes | yes: T has no offset | no |
| 21 | Definition 9.2, F1-F3, I, C, E, S (3942-4022) | S Section 0, P14, 6.4, 7 | yes; C1 verbatim | F1-F3 unchecked (I8); C1 by G3; E2 **unclear against code** (I4); S1 yes [exact]; S2, S3 not my slice | n/a |
| 22 | Lemma 10.2, coordinate streams (4277-4320) | S P13, P14 | yes | **unclear against code** (I4) | no |
| 23 | (146), Proposition 10.3, 4201, 4395, 9718, Table 14 | S 7.4, 7.5 | yes | context only | no |
| 24 | Definition 10.5, (147) | C Definition A | yes; intervals [exact] | tested value changed on purpose | n/a |
| 25 | Lemma 10.7 proof (4493-4497) | C 3.4, 3.9 | yes | "decompositions exist" replaced by C Lemma 3.3(c) | asserted, not proved (H3) |
| 26 | Lemma 10.14, E.1, (F1), (F2), (283), aux clause | S G1.4 | yes | yes: aux fixed, offsets read no J | no; H1, H6 |
| 27 | Definitions 10.15, 10.16, Theorem 10.17, Remark 10.18, E.2 | S P12, P13, G1.4 | yes | yes: maps total for every aux; only J reprogrammed | no: E.2 uses aux only as a fixed parameter (8844-8853, 8958-8963) |
| 28 | Lemma 10.20 (5015-5047) | S P16 | yes | yes once A2 covers S (I3) | no |
| 29 | Definitions 10.21, 10.22, Lemma 10.23 (5077-5219) | S P6 | yes | no as stated: line 5209 uses A s = G t̂ | yes; handled with a common u_t |
| 30 | Corollary 10.25 (5244-5267) | S P8 | yes | only for equal offsets; every use shares the key or is at the root | yes; handled. Its proof uses neither the opening point nor the D/H path (5261-5262), which is why differing E_{h+1} offsets across two certificates do not matter |
| 31 | Corollary 10.26 (5269-5291) | S G3, P18, Section 9 | yes | yes: 2,111 < q/2; radii inside keys [exact] | no |
| 32 | Lemma 10.28 | S P8 | yes | yes; not used by the Fiat-Shamir proof | no |
| 33 | Proposition 10.29, (181)-(183) | S P11 | yes | yes | no |
| 34 | Definition 10.30, Theorem 10.31, Corollary 10.32 | S P7 | yes | yes with primed rows and G3 | yes at "Coordinate siblings" (5491-5510); handled: o cancels |
| 35 | Lemma 10.34, (184), (185) | S P9, Section 11 | statement yes | **no** (I1) | **yes**; replaced by G3; only (185) reused |
| 36 | Corollary 10.35 | S P9, P18 | yes | (ii) with G3 for 10.34; (i) not used | via 10.34 only |
| 37 | Theorem 10.36, Lemma 10.37, (186)-(195) | S P17, 7 | yes | yes | no |
| 38 | Lemma 10.42, Remark 10.43 (5995-6088) | S P10 | yes | yes: tables fixed by source, prefix, aux | yes at "Integer norms" and the leaf; handled by P10, G3 |
| 39 | Proposition 10.44 (6129-6186) | S P12 | yes | yes, fold stage as in I4 | yes (test and certificates read offsets); handled |
| 40 | Theorem 10.45 (6209-6281) | S P14 | yes | yes with I3; Λ = 1 | no |
| 41 | Theorem 10.46, (210), (211) | S Theorem F | yes | yes, subject to I4, I8 | no |
| 42 | Lemma 10.47, (212), (213) | S P15, 5.3 | yes; (213) at 2^64 is 2^-126.68 [exact] | yes after I2's check | no |
| 43 | Corollary 10.48, (214), (215) | S 7.4 | yes [exact] | yes | no |
| 44 | Lemma 9.1, 10.39, Theorems 10.52, 11.2 | S Section 11, out of scope | n/a | not applicable at this schedule | n/a |

Rows with "no" or "unclear": 8, 14, 29 (statement changed by the edit, re-proved and labelled so), 35 (mislabelled, I1), 10 (I5), 21 and 22 (I4).

## 3. The specific risks in the brief

- **Decomposed value = committed value.** Assumed by Lemma 10.23 (5209), Lemma 4.3 (2267) and Lemma 10.34 (5585). First two re-proved with equal offsets (P5, P6); third replaced by G3 (I1). Theorem 10.31 reads it only through differences.
- **Balanced digits in a fixed interval.** Alphabets unchanged. Lemma 6.4 needs |digit − o| ≤ 63 and 4,096·63² < q/2 [exact].
- **Transcript contains only H_FS queries.** (F1), (F2), (283) and Claims 1, 2 of E.2 count H_FS addresses with aux fixed; nothing requires the prover to make no other oracle calls (aux clause, 4759 to 4767).
- **Changed L5 cap.** E_resp width stays 31 bits; 64·13²·1,603,011,704 = 2^43.979 ≤ 2^44, the same key as the published cap at 2^43.842 [exact; key read at `pricing/security_published.txt:1109`].
- **Direct schedule.** Setup-group and chunk clauses are vacuous.
- **Restart policy.** No quoted soundness result reads it (S2 only). On the completeness side, Theorem 5.1(2) is applied once per kept chain.

## 4. Not checked

- Proofs inside the two documents beyond the interface with each quoted result.
- S2 and S3 numbers, the ε_int bracket, N_try values, the Lean file, paper Appendices C, H, K, L, and the PDF against the text extraction.
- Existence of the conditional sampler of Lemma 10.14(ii) for the code's pooled fold-challenge message (I4).
- Code beyond `stream.rs:1-30`, `proof_stream.rs:40-52`, `setup.rs:305-380`, `digest.rs:1-40`, `fold_challenges.rs:20-82`.

## 5. Commands (all exit 0)

```
git rev-parse HEAD                                   # efbd142fd…
git -C /tmp/akita-w2/akita rev-parse HEAD            # 999b59f0…
grep -nE "^(Theorem|Lemma|Corollary|Proposition|Definition|Remark|Figure|Table) …" refs/akita.txt
git -C /tmp/akita-w2/akita grep -n -iE "shake|sha3|Keccak|…" HEAD -- 'crates/*/src/…'
git -C /tmp/akita-w2/akita show HEAD:crates/akita-types/src/proof/setup.rs
git -C /tmp/akita-w2/akita show HEAD:crates/akita-transcript/src/proof_stream/digest.rs
git -C /tmp/akita-w2/akita show HEAD:crates/akita-challenges/src/sampler/stream.rs
git -C /tmp/akita-w2/akita show HEAD:crates/akita-types/src/proof/fold_challenges.rs
python3 -I offset/swarm/s08-quoted-results/checks.py > checks.log    # 26 PASS
```

Files: `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s08-quoted-results/checks.py` and `checks.log`.
