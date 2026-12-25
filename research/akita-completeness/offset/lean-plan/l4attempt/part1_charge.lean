namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## 1. The encoding charge for the exact filter -/

section OuterFacts

theorem enc_isShell_iff {d : ℕ} (w : ℕ) (c : Fin d → ℤ) :
    Enc.IsShell w c ↔ AkitaFilter.IsShell w c := by
  unfold Enc.IsShell AkitaFilter.IsShell
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> convert h

theorem enc_shell_eq {d : ℕ} [NeZero d] (w : ℕ) : Enc.shell d w = AkitaFilter.shell d w := by
  ext c
  rw [Enc.mem_shell, AkitaFilter.mem_shell, enc_isShell_iff]

/-- The signed permutation `act 1 d` is negation: `X^d = −1`. -/
theorem act_one_self {d : ℕ} [NeZero d] (c : Fin d → ℤ) : AkitaFilter.act 1 d c = -c := by
  funext i
  unfold AkitaFilter.act
  have := AkitaFilter.nega_add_mul c i 1
  rw [AkitaFilter.nega_of_lt] at this
  simpa using this

/-- Every spectral level set of the shell is closed under negation
(`AkitaFilter.level_invariant` at `X^d`), with a strict or a weak threshold. -/
theorem shellSpectral_neg {d : ℕ} [NeZero d] (w : ℕ) (p : ℝ → Prop) (c : Fin d → ℤ)
    (h : AkitaFilter.IsShell w c ∧ AkitaFilter.Spectral p c) :
    AkitaFilter.IsShell w (-c) ∧ AkitaFilter.Spectral p (-c) := by
  have h1 := AkitaFilter.level_invariant (d := d) w p 1 d (Nat.coprime_one_left _) c
    (AkitaFilter.mem_level.2 h)
  rw [act_one_self] at h1
  exact AkitaFilter.mem_level.1 h1

/-- The outer level set of the shell is closed under negation. -/
theorem outer_neg (c : Fin 128 → ℤ) (h : Shell31 c ∧ Outer c) : Shell31 (-c) ∧ Outer (-c) := by
  rw [shell31_iff, outer_iff] at h ⊢
  exact shellSpectral_neg 31 _ c h

theorem enc_card_shell {d : ℕ} [NeZero d] (w : ℕ) : #(Enc.shell d w) = d.choose w * 2 ^ w := by
  rw [enc_shell_eq, AkitaFilter.card_shell]

theorem mass_arith {s i a x : ℕ} (h1 : 25 * a = 12 * x) (h2 : s = x) (h3 : a ≤ i) :
    12 * s ≤ 25 * i := by omega

/-- **`Enc.Facts` for the accepted set of the exact filter**, from its three properties: it is
the outer level set of the shell, it has at least `12/25` of the shell (`AkitaFilter.accFloor`)
and it is isotropic. It lies in the shell, is closed under negation and has second-moment matrix
`(31/128)·Id`. -/
theorem facts_of_outer {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c)
    (hfloor : AkitaFilter.accFloor ≤ #I) (hiso : Isotropic I) : Facts I :=
  facts_of_isotropic
    (fun c hc => Enc.mem_shell.2 ((enc_isShell_iff 31 c).2 ((shell31_iff c).1 ((hI c).1 hc).1)))
    (fun c hc => (hI _).2 (outer_neg c ((hI c).1 hc)))
    (mass_arith (a := AkitaFilter.accFloor) (x := Nat.choose 128 31 * 2 ^ 31)
      AkitaFilter.accFloor_eq (enc_card_shell (d := 128) 31) hfloor)
    hiso.cross hiso.diag

/-- `Enc.Facts` for `outerMasks`, the accepted set of `outerFilter`. No hypothesis. -/
theorem outerFacts : Facts outerMasks :=
  facts_of_outer mem_outerMasks accFloor_le_outerMasks outerMasks_isotropic

end OuterFacts

/-- `PoolUpper` of `Encoding.lean` with `Outer` for `Inner`: on the event that the pool gives
`W` masks, all in the outer level set, the masks are at most as likely as `W` independent
uniform draws from `I`. The text is `encoding/p42_charge.lean` lines 41 to 45 with the two
names replaced, copied by `l4attempt/build.sh`. -/
@@POOLUPPER@@

/-- The upper form of the product law for a filter whose accepted masks are exactly `I`, with
any side condition `R` on the masks. From the exact identity `poolMasks_exact`. -/
theorem poolUpper_of {F : Filter} {I : Finset (Fin 128 → ℤ)}
    (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ F.acc c) (W n : ℕ) (R : (Fin 128 → ℤ) → Prop)
    (Q : (Fin W → Fin 128 → ℤ) → Prop) :
    (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, R (m r)) ∧ Q m) ≤
      #((Fintype.piFinset fun _ : Fin W => I).filter Q) := by
  have hne : Nonempty (Fin n → Fin (2 ^ 130)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hex := poolMasks_exact hI n W Q
  have hmono : uPr (Fin n → Fin (2 ^ 130))
      (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, R (m r)) ∧ Q m)
      ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
        (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ Q m) :=
    uPr_mono fun a ⟨m, hm, _, hQ⟩ =>
      ⟨m, hm, Fintype.mem_piFinset.mpr fun r => poolMasks_mem hI hm r, hQ⟩
  have h1 := uPr_le_one (fun a : Fin n → Fin (2 ^ 130) => (poolMasks F W a).isSome)
  have hK : (0 : ℝ) ≤ #((Fintype.piFinset fun _ : Fin W => I).filter Q) := by positivity
  have hI0 : (0 : ℝ) ≤ (#I : ℝ) ^ W := by positivity
  calc (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, R (m r)) ∧ Q m)
      ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
        (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ Q m) :=
        mul_le_mul_of_nonneg_left hmono hI0
    _ = uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => I).filter Q) := by rw [mul_comm, hex]
    _ ≤ 1 * #((Fintype.piFinset fun _ : Fin W => I).filter Q) :=
        mul_le_mul_of_nonneg_right h1 hK
    _ = #((Fintype.piFinset fun _ : Fin W => I).filter Q) := one_mul _

/-- **`PoolUpperOuter` for the exact filter**, for every pool size and mask count. No
hypothesis. -/
theorem poolUpperOuter (W n : ℕ) : PoolUpperOuter outerFilter outerMasks W n := fun Q =>
  poolUpper_of (F := outerFilter) mem_outerMasks W n Outer Q

/-- `charge_aux` of `Encoding.lean` with `Outer` for `Inner`. The statement and the proof are
`encoding/p42_charge.lean` lines 99 to 126 with the names replaced and no other change, copied
by `l4attempt/build.sh`: the proof reads `Facts I` and the pool law only. -/
@@CHARGE@@

/-- **Encoding charge, `Outer` form** (`Encoding.lean`'s `encoding_charge` with `Outer` for
`Inner`): for `Facts I` and `PoolUpperOuter F I 8 172`, a legal `S_4` and any layout, one L4
attempt has the pool give eight masks, all in the outer level set, and the tested value `z_4 + o`
outside `[−2080, 2015]` with probability at most `ε(E(S_4))`. -/
theorem encoding_charge_outer {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpperOuter F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Outer (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) :=
  charge_aux_outer hI hP bl s hs

/-- The encoding charge of the exact filter, for any finite set `I` that is its accepted set. -/
theorem encoding_charge_of {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c)
    (hfloor : AkitaFilter.accFloor ≤ #I) (hiso : Isotropic I) (bl : BinLay) (s : St 4)
    (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) := by
  have hP : PoolUpperOuter outerFilter I 8 172 := fun Q =>
    poolUpper_of (F := outerFilter) hI 8 172 Outer Q
  refine le_trans (uPr_mono fun a h => ?_)
    (encoding_charge_outer (facts_of_outer hI hfloor hiso) hP bl s hs)
  obtain ⟨m, hm, hr⟩ := h
  exact ⟨m, hm, fun r => ((hI _).mp (poolMasks_mem (F := outerFilter) hI hm r)).2, hr⟩

/-- **Encoding charge of the exact filter** (`orbit.md`, "Encoding charge"; completeness.md
Section 7.6). For a legal `S_4` and every layout of the binary cells: in one L4 attempt of the
edited protocol, the probability that the pool gives eight masks and the tested value `z_4 + o`
leaves `[−2080, 2015]` in some coordinate is at most `ε(E(S_4))`. No hypothesis. -/
theorem encoding_charge_exact (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) :=
  encoding_charge_of mem_outerMasks accFloor_le_outerMasks outerMasks_isotropic bl s hs

/-- The charge at the threshold `E*_4 = 24,558,997.5`: at most `0.000157056`. -/
theorem encoding_charge_exact_star (bl : BinLay) (s : St 4) (hs : Legal4 s)
    (he : E4 bl s ≤ 49117995 / 2) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      0.000157056 :=
  (encoding_charge_exact bl s hs).trans ((eps_mono he).trans eps_star)

end C1

end AkitaOffset
