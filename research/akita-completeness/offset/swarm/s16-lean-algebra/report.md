Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES (one minor wording error; no defect found in the algebra of either proof)

Possible error in the proofs:
1. completeness-final.md Lemma 3.8, misplaced-γ remark: "differ whenever γ ≠ 1 and v_W(v_W+1)·eq̃_Ibin(r_v,r_2) ≠ 0" omits ζ_bin ≠ 0. The difference is exactly (γ−1)·ζ_bin·eq̃_Ibin·v_W(v_W+1) [Lean `misplaced_gamma`, `misplaced_gamma_ne`]. It is a side remark on a withdrawn version; no proof step uses it. Proposed text is in report.md.

What is fully checked [Lean], 42 theorems, exit 0 under `-DwarningAsError=true`, no `sorry`, no `axiom`, axioms only `propext`, `Classical.choice`, `Quot.sound`:
- Target 1 (digits): δ-digit balanced expansion with carry for every integer; zero carry and G x̂ = x on [−M_δ, T_δ]; the converse (δ balanced digits land in that interval); integer offset recomposition; the paper's lift lands in the interval when q ≤ b^δ; for every x, o in Z_q, Σ b^a x̂_a − o = x; C1 depths and intervals; top-digit range after the offset (`top_digit_range`, `top_add_offset_bounds`, `top_add_window`); B′_1 = b/2 and B′_0 = b − 1.
- Target 2 (rows), any commutative ring, arbitrary matrices A, G, G_z: (104′)/(104″), (103″), (105′)/(106′)/(47′), (100′)/(101′); the edited row holds iff the unedited row holds for G t̂ − u and G_z ŷ − o; plane-0 subtraction removes g_0·o exactly once for any gadget row; the algebra of Lemma 3.5(b).
- Target 3 (norm): (88) for any plane count, partition and ring; with k·o on plane 0 it equals Σ((Gŷ)_u − k·o_u)²; k = 1 gives G3 step 5; honest case gives ‖z‖²; claim bound, unique lift when 2B < q, 2·4096·63² < q, |z_u^Z| ≤ 2111; leaf evaluates z_0 − (s+l)·o; binding (92); sibling difference cancels k·o for every ring element k and every G; sibling squared norm ≤ 4S.
- Target 4 (fused claim): Σ g = V^Q + C_bind + γ·s_claim with coefficient (γ·eq̃ + ζ_bin·eq̃_Ibin), with and without the binding; the binary sum vanishes on honest cells.

Statements not formalisable as written (findings, not errors):
- Theorem 3.10 is a protocol-run statement; only its algebraic row lemmas are in Lean.
- Proposition G3 is stated "outside batching and sum-check errors"; steps 1 and 3 are probabilistic and not in Lean; steps 2, 4, 5, 6 are.
- Lemma 3.3(a) needs q ≤ b^δ (implicit via δ = ⌈log_b q⌉); made a hypothesis and checked at C1.
- G_{−2} is read as weights 2^a with digits {−1, 0}, as Lemma 3.3(b)'s interval implies [read]; weights (−2)^a would not be covered.
- The bound |digit − o| ≤ b − 1 needs o inside the digit window; W_2 = [−136, 119] at L2 spans two base-16 digits, so it does not apply there. No check uses it at L2 [read].

Not checked: Lemma 3.1, 3.2, 3.9; Lemma 3.3(d), (f), (g); Lemma 1.1's and 1.2's probability and counting; that the code's digit loop and gadget match the Lean definitions; uniqueness of the expansion; the claim that a mismatched k rejects every honest proof (value-dependent, a toy run in the documents).

Note: `half`, `lowDigit`, `top` are restated from OffsetDigits.lean (identical text) so the file checks alone; it does not import that file.

Files (all under /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s16-lean-algebra/):
- Accept.lean
- check.log
- report.md

Command, from research/akita-completeness/, exit 0:
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/swarm/s16-lean-algebra/Accept.lean

Base commit efbd142fd; Akita 999b59f0 not built or read (algebra-only slice). No commit, no edits outside the slice directory.
