namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The encoding charge of one L4 attempt -/

theorem uPr_card {α : Type} [Fintype α] (A : α → Prop) :
    uPr α A = (#(univ.filter A) : ℝ) / Fintype.card α := rfl

/-- The probability on a product is the average over the second component. -/
theorem uPr_prod_avg {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (A : α × β → Prop) (f : β → ℝ) (hf : ∀ b, uPr α (fun a => A (a, b)) ≤ f b) :
    uPr (α × β) A * Fintype.card β ≤ ∑ b, f b := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hc : (#(univ.filter A) : ℝ) = ∑ b, (#(univ.filter fun a => A (a, b)) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [card_filter, ← univ_product_univ, sum_product_right]
    exact sum_congr rfl fun b _ => (card_filter _ _).symm
  have h1 : ∀ b, (#(univ.filter fun a => A (a, b)) : ℝ) =
      uPr α (fun a => A (a, b)) * Fintype.card α := fun b => by
    rw [uPr_card]
    field_simp
  rw [uPr_card, hc, Fintype.card_prod]
  simp only [h1]
  rw [← sum_mul]
  push_cast
  have e : (∑ b, uPr α fun a => A (a, b)) * (Fintype.card α : ℝ) /
      ((Fintype.card α : ℝ) * Fintype.card β) * Fintype.card β = ∑ b, uPr α fun a => A (a, b) := by
    field_simp
  rw [e]
  exact sum_le_sum fun b _ => hf b

/-- **Hypothesis (pool law, upper form).** On the event that the pool gives `W` masks, all in the
inner level set, the masks are at most as likely as `W` independent uniform draws from `I`.
`Annulus.lean` proves this as `AkitaAnnulus.poolMasks_inner_le` with `card_innC_tuples`, for
`I` the masks of weight 31 in the inner level set, under its hypothesis `MaskBij`. -/
def PoolUpper (F : Filter) (I : Finset (Fin 128 → ℤ)) (W n : ℕ) : Prop :=
  ∀ Q : (Fin W → Fin 128 → ℤ) → Prop,
    (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, Inner (m r)) ∧ Q m) ≤
      #((Fintype.piFinset fun _ : Fin W => I).filter Q)

/-- The masks as seven rows and the last row, the offsets by coordinate. -/
def splitAtt (x : Σ _ : Fin 256 → Fin 128 → Fin 64, Fin 8 → Fin 128 → ℤ) :
    ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (Fin 256 × Fin 128 → Fin 64) :=
  ((fun r => x.2 r.castSucc, x.2 (Fin.last 7)), fun c => x.1 c.1 c.2)

theorem splitAtt_injective : Function.Injective splitAtt := by
  rintro ⟨o, m⟩ ⟨o', m'⟩ h
  have h1 : (fun r : Fin 7 => m r.castSucc) = fun r => m' r.castSucc := congrArg (·.1.1) h
  have h2 : m (Fin.last 7) = m' (Fin.last 7) := congrArg (·.1.2) h
  have h3 : (fun c : Fin 256 × Fin 128 => o c.1 c.2) = fun c => o' c.1 c.2 := congrArg (·.2) h
  have hm : m = m' := funext fun r => by
    rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
    · exact congrFun h1 j
    · exact h2
  have ho : o = o' := funext fun p => funext fun k => congrFun h3 (p, k)
  rw [hm, ho]

/-- The tested value of an attempt with offsets `o` and masks `m` leaves the interval. -/
def OutR (bl : BinLay) (s : St 4) (o : Fin 256 → Fin 128 → Fin 64) (m : Fin 8 → Fin 128 → ℤ) :
    Prop :=
  ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((o p k).val - 32))

theorem not_inRange {P d : ℕ} {lo hi : ℤ} {y : Fin P → Fin d → ℤ} (h : ¬ InRange lo hi y) :
    ∃ p k, ¬ (lo ≤ y p k ∧ y p k ≤ hi) := by
  by_contra hc
  exact h fun p k => by
    by_contra hpk
    exact hc ⟨p, k, hpk⟩

theorem count_le (bl : BinLay) (s : St 4) (I : Finset (Fin 128 → ℤ)) :
    ∑ o : Fin 256 → Fin 128 → Fin 64,
        #((Fintype.piFinset fun _ : Fin 8 => I).filter (OutR bl s o)) ≤
      #(badAll I (ycell bl s) (xcell bl s)) := by
  rw [← card_sigma]
  refine card_le_card_of_injOn splitAtt (fun x => ?_) (splitAtt_injective.injOn)
  rw [mem_coe, mem_sigma, mem_filter, Fintype.mem_piFinset]
  rintro ⟨-, hm, hr⟩
  obtain ⟨p, k, hpk⟩ := not_inRange hr
  exact mem_badAll_of (fun r => hm _) (hm _) (p, k) (z4_eq bl s x.2 p k) hpk

theorem card_offsets : (Fintype.card (Fin 256 → Fin 128 → Fin 64) : ℝ) =
    (64 : ℝ) ^ Fintype.card (Fin 256 × Fin 128) := by
  rw [← Fintype.card_congr (Equiv.curry (Fin 256) (Fin 128) (Fin 64)), Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  rfl

theorem cancel_aux {u e N J : ℝ} (hN : 0 < N) (hJ : 0 < J) (h : u * N * J ≤ J * N * e) :
    u ≤ e := by
  have h5 : u * (N * J) ≤ e * (N * J) := by linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

theorem charge_aux {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64))
        (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ OutR bl s a.2 m) ≤
      eps (E4 bl s) := by
  have hI0 : (0 : ℝ) < #I := by
    have hs0 : (0 : ℝ) < #(shell 128 31) := by
      rw [card_shell_128]
      unfold cardShell
      norm_num
    have h' : 12 * (#(shell 128 31) : ℝ) ≤ 25 * #I := by exact_mod_cast hI.mass
    linarith
  have hJ : (0 : ℝ) < (#I : ℝ) ^ 8 := pow_pos hI0 8
  have h1 := uPr_prod_avg
    (fun a : (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64) =>
      ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ OutR bl s a.2 m)
    (fun o => (#((Fintype.piFinset fun _ : Fin 8 => I).filter (OutR bl s o)) : ℝ) /
      (#I : ℝ) ^ 8)
    (fun o => (le_div_iff₀ hJ).2 ((mul_comm _ _).trans_le (hP (OutR bl s o))))
  rw [← sum_div, le_div_iff₀ hJ] at h1
  have h2 := (Nat.cast_le (α := ℝ)).2 (count_le bl s I)
  rw [Nat.cast_sum] at h2
  have h3 := charge_total hI (ycell bl s) (xcell bl s) (fun c => ycell_dominated bl s hs c)
    (fun c => ycell_abs bl s hs c) (fun c => xcell_abs bl s c) (fun c => xcell_sq bl s c)
    (by simp) (ycell_energy bl s)
  have h4 := (h1.trans h2).trans h3
  rw [card_offsets] at h4
  exact cancel_aux (by positivity) hJ h4

/-- **Encoding charge** (`orbit.md`, "Encoding charge"; `completeness.md` Section 7.6). For a
legal `S_4`, every filter between the two level sets and every layout of the binary cells: in
one L4 attempt, the probability that the pool gives eight masks, all in the inner level set, and
the tested value `z_4 + o` leaves `[−2080, 2015]` in some coordinate is at most `ε(E(S_4))`. -/
theorem encoding_charge {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) :=
  charge_aux hI hP bl s hs

/-- The charge below an energy threshold `e4`, and the number of `budget.encoding_bound` at
`E*_4 = 24,558,997.5`. -/
theorem encoding_charge_le {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) {e4 : ℝ}
    (he : E4 bl s ≤ e4) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤ eps e4 :=
  (encoding_charge hI hP bl s hs).trans (eps_mono he)

theorem encoding_charge_star {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s)
    (he : E4 bl s ≤ 49117995 / 2) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      0.000157056 :=
  (encoding_charge_le hI hP bl s hs he).trans eps_star

end C1

end AkitaOffset
