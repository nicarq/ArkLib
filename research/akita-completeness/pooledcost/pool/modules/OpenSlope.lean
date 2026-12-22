import Pool.ChosenFiber

namespace PooledCost.OpenSlope

open Finset

variable {F I T X V : Type} [Fintype F] [AddGroup F] [DecidableEq F] [Nontrivial F]
  [Fintype I] [Fintype T] [Fintype X] [Fintype V] [Zero V] [DecidableEq V]

omit [DecidableEq F] [Nontrivial F] [Fintype F] in
def Spread (p : I → F) : Prop :=
  ∀ c : F, ∃ e : Equiv.Perm I, ∀ i, p (e i) = c + p i

omit [Nontrivial F] in
noncomputable def score (c : F) : ℝ :=
  ((Fintype.card F : ℝ) * (if c = 0 then 1 else 0) - 1) / (Fintype.card F - 1)

omit [AddGroup F] [DecidableEq F] in
theorem card_pos : 0 < (Fintype.card F : ℝ) - 1 := by
  exact sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)

theorem score_zero : score (0 : F) = 1 := by
  simp [score, (card_pos (F := F)).ne']

theorem score_le (c : F) : score c ≤ 1 := by
  unfold score
  apply (div_le_iff₀ (card_pos (F := F))).mpr
  rw [one_mul]
  exact sub_le_sub (mul_le_of_le_one_right (Nat.cast_nonneg _) (by split <;> simp)) le_rfl

omit [Nontrivial F] in
theorem mean_zero (p : I → F) (h : Spread p) :
    ∑ i, score (p i) = 0 := by
  choose e he using h
  have hz := ChosenFiber.replace p (fun c _ => if c = 0 then 1 else 0)
    (fun _ d => e d) (by simp) (fun _ d i _ => he d i)
  simp only [score, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum, hz]
  simp

theorem averaged (p : T → X → V → F) (hit : T → X → Bool) (bad : T → V → Bool)
    (constant : ∀ t x, hit t x = true → ∀ v, p t x v = 0)
    (rows : ∀ t x, hit t x = false → Spread (p t x))
    (columns : ∀ t v, bad t v = false → Spread (fun x => p t x v))
    (d : ℝ) (hd : 0 ≤ d)
    (rare : ∀ v, v ≠ 0 → (∑ t, if bad t v then (1 : ℝ) else 0) ≤ d) :
    (Fintype.card V : ℝ) * (∑ t, ∑ x, if hit t x then (1 : ℝ) else 0)
      ≤ Fintype.card X * ((Fintype.card T : ℝ) + Fintype.card V * d) := by
  have row (t : T) (x : X) :
      (Fintype.card V : ℝ) * (if hit t x then 1 else 0) = ∑ v, score (p t x v) := by
    cases e : hit t x with
    | false => simp [mean_zero _ (rows t x e)]
    | true => simp [score_zero,constant t x e]
  have col (t : T) (v : V) :
      (∑ x, score (p t x v)) ≤ Fintype.card X * (if bad t v then (1 : ℝ) else 0) := by
    cases e : bad t v with
    | false => simpa using (mean_zero _ (columns t v e)).le
    | true => simpa using (sum_le_sum (s := (univ : Finset X))
        (fun x _ => score_le (p t x v)))
  have freq (v : V) :
      (∑ t, if bad t v then (1 : ℝ) else 0) ≤ (if v = 0 then (Fintype.card T : ℝ) else 0) + d := by
    by_cases h : v = 0
    · simp only [h, ite_true]
      refine le_trans ?_ (le_add_of_nonneg_right hd)
      simpa using (sum_le_sum (s := (univ : Finset T))
        (fun t _ => show (if bad t 0 then (1 : ℝ) else 0) ≤ 1 by split <;> simp))
    · simpa [h] using rare v h
  simp_rw [mul_sum, row]
  calc
    _ ≤ ∑ t, ∑ v, Fintype.card X * (if bad t v then (1 : ℝ) else 0) := by
      refine sum_le_sum fun t _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun v _ => col t v
    _ = Fintype.card X * (∑ v, ∑ t, if bad t v then (1 : ℝ) else 0) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      simpa [sum_add_distrib] using (sum_le_sum (s := (univ : Finset V))
        (fun v _ => freq v))

end PooledCost.OpenSlope
