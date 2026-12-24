Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

No soundness break found in offset/soundness-final.md at efbd142fd. I would not sign Theorem F as worded; I would sign it after changes 1 to 5 below. `report.md` was not written: the harness refused the write ("subagents should return findings as text"), so this hand-back is the full report. The only file I created is `offset/swarm/s06-referee-soundness/final_checks.rerun.log`.

Base commit efbd142fd0e1d991f76f8fce50b5bd5d435d26c8. Akita revision 999b59f0 (not built or run by me). Paper line numbers refer to `refs/akita.txt`. I read soundness-final.md lines 1 to 853.

## Possible errors (none breaks soundness)

1. **WRONG as written, Theorem F: the name H_dig collides with the paper's.** The paper's terminal digest oracle is H_dig (line 3795), and (213) is ε_dig(Q, Q_dig). The document uses H_dig for the offset side digest and H_o for the paper's oracle. Theorem F says "H_dig" queries are "unbounded and not counted" and then that Q_dig queries enter ε_dig. A reader who knows the paper reads a contradiction. [read]
2. **WRONG as written, Theorem F: left side of (F).** κ(P*, E) of Definition 10.15 (line 4773) already excludes R_bind witnesses, so it carries no Σ Adv_I term. (210) bounds "the verifier accepts and the extractor returns no witness for Rel_batch" (lines 6289 to 6294). (F) is a true inequality that names the wrong quantity. [read]
3. **GAP, P15 (Lemma 10.47 with offsets).** The lemma needs "Π_H accepts exactly when the digest checks pass and Π accepts the expanded proof" (lines 6352 to 6354). The two verifiers digest different byte strings, so equal offsets are not automatic. Missing lemma: every offset key is at or before F_5; the first digest position δ_t is absorbed in step 3 of L5, after c_5 (lines 3796, 6411); T has no offsets. So the offsets coincide. P15's stated reason ("the tags differ") does not address this. [read; argued]
4. **WRONG as written, P5 step 3.** "x = G_{−2} ξ_1 − u^(1) = x′" is false. What is equal is the image M x̂ = M x̂′; the step drops the B or D collision case of Lemma 4.3 case 1 (lines 2259, 2266 to 2268). Section 9 lists those instances, so the conclusion holds. [read]
5. **GAP, A2 too narrow.** A2 gives independence from H_FS only. Lemma 10.20 needs independence from the setup S (line 5017), and Lemma 10.47 needs H_o independent of H_setup and "the other types" (line 6348). Both hold trivially for a fixed pair, but A2 does not say it. [read]
6. **Overstated label, Section 4 opening and P14.** Theorem 10.46 is stated for admissible Akita schedules (line 6284); sch′ has a different verifier. The document replays the one-claim branch of its proof (lines 6326 to 6329) with primed lemmas. That is a re-proof, not a quotation. [read]

Minor: P4 puts quotation marks around a paraphrase of line 3551. P10's sum-check item mentions v_0 only; it needs every v_a. "C1" names both the configuration and condition C1 of Definition 9.2 within Section 6.4. Three of the 69 script checks are true by construction (`final_checks.py` lines 198, 373, 385) and are not evidence. [read]

## Answers to the kickoff's focus points

- **Reduction to the paper's protocol.** There is none, and none is possible: the published verifier rejects primed rows. Offsets are absorbed as functions in the auxiliary environment aux′, which Definition 10.16 lets every map read (lines 4759 to 4767, 4781). Every Akita-specific result on the one-claim path of Theorem 10.46 is re-proved in primed form. I checked that list is complete: Lemma 4.3, 6.4, Proposition 6.5, Lemma 7.1, Theorem 7.4, Lemma 10.23, Corollaries 10.25, 10.26, 10.35, Proposition 10.29, Theorem 10.31, Corollary 10.32, Lemmas 10.34, 10.42, Proposition 10.44, and the setup and Module-SIS steps of Theorem 10.45. Nothing on the path is skipped. [read]
- **Proposition G1.4 and Theorem 10.17.** VERIFIED. Maps are total for every aux (line 8852 requires it), bad-set sizes are degree counts independent of offset values, (F1) and (F2) and Claim 1 hold with aux fixed (lines 4725 to 4734, 8958 to 8961). Good can be the sure event. [read]
- **Zero loss and zero digest-collision term.** VERIFIED for the structure (stage types, arities, weights, tree size). No item compares objects under different prefixes, and the side digest never replaces a message in an H_FS key. Cross-check [argued]: with a constant H_dig the offsets are public constants and sch′ is the paper's relation with shifted public targets. I did not recompute ε_int.
- **Norm check, (90) to (93), Proposition G3.** VERIFIED against lines 3008 to 3171, 5569 to 5590, 6058 to 6067, 8691 to 8699. Lemma 6.4's proof uses only the digit bounds and (87); 4,096·63² = 16,257,024 < q/2 [exact]. The window bound holds for every H_off because the byte map enforces it. The certified quantity is Σ_u (z_u^Z)² for the coordinate that (103″) and (104″) read.
- **Siblings share the offsets.** VERIFIED at every level and kind. u_e and u_H key at E_h, u_t and u_F at F_{h−1}, o^(h) at F_h, which is the message part of the key of c_h itself; all lie inside the input of c_h (lines 4741 to 4743, 5446, 8909). T_{h+1} keys at F_h, inside the input of α_h. The terminal has no offsets; L5's offsets are read by L5's branch relation at α_5 with keys at or before F_5 (lines 2817, 5420 to 5431, 6173 to 6175). The response difference is G(ŷ^1 − ŷ^0), bounded by the digit-difference envelope (78). [read]
- **Capped sampler.** VERIFIED. Total, always in Z_q or the window; (99/2^32)^8 = 2^−202.97 [exact]. Soundness uses range and totality only.
- **Theorem F scope.** One fixed schedule, Λ = 1, no application segment, no schedule family, no offloading, no chunking, unimplemented specification, relative to the paper's proofs and A1 to A3. The theorem does not name the relation.

## Verdict per item

VERIFIED: Section 0; E0 to E5; P1; P2 (conditional on A2); P3; P4 (Lemma 7.1 applies verbatim to the shifted witness; quotient-free terms enter reduced); P6; P7; P8; P9 and G3; P10; P11; P12; P13 and G1.4; P16; Sections 5.1, 5.3, 5.4, 6.3, 6.4; arithmetic of Section 7. Redone exactly: offset totals 619,520 + 245,760 = 865,280; radii 2^42.932, 2^43.979, 2^43.481; L5 cap = ⌈1.1 × 1,457,283,367⌉; counterfactual radii 539,400 and 130,696; ε_dig ≤ 2^−125.
WRONG as written: Theorem F (issues 1, 2); P5 step 3 (issue 4).
GAP: P15 (issue 3); A2 (issue 5).
Label overstated: P14 (issue 6).

## Exact changes needed

1. Rename the side-digest oracle (for example H_side, tag T_SIDE) and call the paper's terminal oracle H_dig. Theorem F: "Its queries to H_setup, H_side and H_off are unbounded and not counted. Its Q_dig queries to H_dig enter only ε_dig."
2. In (F), replace "κ(P*, E) ≤" by "Pr[V accepts and E returns no witness for Rel_batch^Akita(pp, x_batch)] ≤". Add: "Λ = 1, so Rel_batch is Rel_eval of (27). The root commitment and its relation are the published ones (R1)."
3. Replace P15's second sentence by: "Every offset key is at or before F_5. The first digest position, δ_t, is absorbed in step 3 of L5, after c_5 and therefore after F_5, and T has no offsets (R1). So the absorbed prefix through every offset key is the same in Π and Π_H, the two verifiers compute the same offsets, and Π_H accepts exactly when its digest checks pass and Π accepts the expanded proof. Lemma 10.47 applies, and ε_dig of (213) is added unchanged and is not multiplied by Q + 1."
4. Replace P5 step 3 by: "In that case (105′) or (106′) gives M x̂ = G_{−2} ξ_1 − u^(1) = M x̂′. Either x̂ ≠ x̂′, which is a collision for B or D of norm at most the certified alphabet diameter η_in (Lemma 4.3, case 1), or x̂ = x̂′."
5. A2: "H_side and H_off are drawn independently of H_FS, H_setup and H_dig."
6. Section 4, first sentence: "The proof replays the one-claim branch of the proof of Theorem 10.46 (lines 6326 to 6329) for sch′: Proposition 10.44 in the primed form P12, Theorem 10.17 (P13), and the setup and Module-SIS steps of Theorem 10.45 (P14, P16). Theorem 10.46 itself is stated for Akita schedules and is not applied as a black box." Relabel P14 "[proved here relative to Theorems 10.45 and 10.46, quoted]".
7. P4: quote line 3551 exactly or drop the quotation marks. P10: "if every v_a is true".

Changes 1 to 5 are required; 6 and 7 are wording.

## Not checked

- ε_int and its bracket, S2 counts, Module-SIS bits, the 35-instance inventory (other workers).
- The full list of quoted results and the 15 comparison sites in P8 (other worker).
- Every code citation (message order, block_len, digest positions).
- The paper's own proofs; the older scripts; completeness.

## Commands (from offset/)

- `python3 soundness-final/final_checks.py > swarm/s06-referee-soundness/final_checks.rerun.log 2>&1`: exit 0, 69 PASS, 0 FAIL.
- `cmp soundness-final/final_checks.log swarm/s06-referee-soundness/final_checks.rerun.log`: exit 0, identical.
- `python3 -I soundness-final/final_checks.py > /tmp/s06_I.log 2>&1`: exit 0; `cmp` with the stored log: identical.
