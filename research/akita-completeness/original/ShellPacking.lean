import ShellCyclo

open AkitaFilter Finset

namespace AkitaOriginal.Stock.Incidence

private def distance (a b : Fin 32 → ℤ) := ∑ j, (a j - b j) ^ 2

private theorem distance_eq {a b : Fin 32 → ℤ} {y : ℕ}
    (ha : IsShell y a) (hb : IsShell y b) :
    distance a b = 2 * y - 2 * ∑ j, a j * b j := by
  calc
    _ = (∑ j, a j ^ 2) + (∑ j, b j ^ 2) - 2 * ∑ j, a j * b j := by
      rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [ha.energy, hb.energy]; ring

private theorem eval_sub (a b : Fin 32 → ℤ) :
    eval (a - b) (oddRoot 32 0) = eval a (oddRoot 32 0) - eval b (oddRoot 32 0) := by
  simp [eval, sub_mul, sum_sub_distrib]

theorem distance_lower {a b : Fin 32 → ℤ} {y e : ℕ} {δ : ℝ}
    (ha : IsShell y a) (hb : IsShell y b) (hne : a ≠ b)
    (he : Even e) (he2 : 2 < e)
    (hδ : δ ^ 2 * (16 * (e - 2 : ℝ) / 15) ^ 15 ≤ 1)
    (hclose : ‖eval a (oddRoot 32 0) - eval b (oddRoot 32 0)‖ < δ) :
    (e : ℤ) ≤ distance a b := by
  by_contra! h
  have ht : distance a b ≤ (e : ℤ) - 2 := by
    rw [distance_eq ha hb] at h ⊢
    obtain ⟨u, hu⟩ := he
    omega
  have hu : ∑ i, ((a - b) i : ℝ) ^ 2 ≤ (e : ℝ) - 2 := by
    unfold distance at ht
    simp only [Pi.sub_apply, Int.cast_sub]
    exact_mod_cast ht
  have hlow := value_lower (sub_ne_zero.mpr hne) hu
  rw [eval_sub] at hlow
  have hp : 2 < (e : ℝ) := by exact_mod_cast he2
  have hpos : 0 < (16 * ((e : ℝ) - 2) / 15) ^ 15 :=
    pow_pos (by linarith) _
  exact (not_lt_of_ge (hδ.trans hlow))
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hclose (norm_nonneg _) (by decide : 2 ≠ 0)) hpos)

private theorem plotkin_upper (S : Finset (Fin 32 → ℤ)) {y : ℕ} (hs : ∀ a ∈ S, IsShell y a) :
    ∑ a ∈ S, ∑ b ∈ S, distance a b ≤ S.card * (S.card * (2 * (y : ℤ))) := by
  have he : ∑ a ∈ S, ∑ b ∈ S, distance a b =
      ∑ a ∈ S, ∑ b ∈ S, (2 * (y : ℤ) - 2 * ∑ j, a j * b j) :=
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => distance_eq (hs a ha) (hs b hb)
  rw [he]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  refine sub_le_self _ (mul_nonneg (by decide) ?_)
  have h : ∑ a ∈ S, ∑ b ∈ S, ∑ j, a j * b j =
      ∑ j, (∑ a ∈ S, a j) ^ 2 := by
    simp_rw [sum_comm (s := S) (t := univ)]
    simp_rw [sq, sum_mul, mul_sum]
  rw [h]
  exact sum_nonneg fun i _ => sq_nonneg _

private theorem plotkin_lower (S : Finset (Fin 32 → ℤ)) {e : ℕ}
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (e : ℤ) ≤ distance a b) :
    (S.card : ℤ) * ((S.card - 1 : ℤ) * e) ≤ ∑ a ∈ S, ∑ b ∈ S, distance a b := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  have h : ∑ b ∈ S, (if b = a then 0 else (e : ℤ)) = (S.card - 1 : ℤ) * e := by
    rw [← add_sum_erase S _ ha, ite_eq_left rfl, zero_add]
    rw [sum_congr rfl (g := fun _ => (e : ℤ)) (fun b hb => ite_eq_right (mem_erase.mp hb).1)]
    rw [sum_const, card_erase_of_mem ha, nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨_, ha⟩)]
    simp
  rw [← h]
  refine sum_le_sum fun b hb => ?_
  split
  next h => simp [h, distance]
  next h => exact hd a ha b hb (Ne.symm h)

theorem packed_card (S : Finset (Fin 32 → ℤ)) {y e : ℕ} {δ : ℝ}
    (hs : ∀ a ∈ S, IsShell y a)
    (he : Even e) (he2 : 2 < e) (hy : 2 * y < e)
    (hδ : δ ^ 2 * (16 * (e - 2 : ℝ) / 15) ^ 15 ≤ 1)
    (hclose : ∀ a ∈ S, ∀ b ∈ S, ‖eval a (oddRoot 32 0) - eval b (oddRoot 32 0)‖ < δ) :
    S.card ≤ e / (e - 2 * y) := by
  by_cases hp : S.card = 0
  · simp [hp]
  have hpos : 0 < (S.card : ℤ) := by omega
  have h := (plotkin_lower S (e := e) (fun a ha b hb hab =>
    distance_lower (hs a ha) (hs b hb) hab he he2 hδ (hclose a ha b hb))).trans
      (plotkin_upper S hs)
  have h' := le_of_mul_le_mul_left h hpos
  apply (Nat.le_div_iff_mul_le (by omega : 0 < e - 2*y)).mpr
  have hle : (S.card : ℤ) * (e - 2 * (y : ℤ)) ≤ e := by linarith
  rw [← Int.ofNat_le, Int.natCast_mul, Int.natCast_sub hy.le]
  exact_mod_cast hle

end AkitaOriginal.Stock.Incidence
