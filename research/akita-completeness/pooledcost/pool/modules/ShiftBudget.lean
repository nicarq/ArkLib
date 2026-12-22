import Pool.HalvedComponent

namespace PooledCost.ShiftBudget

open Module Submodule LinearMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem rank_map {W : Type} [AddCommGroup W] [Module F W] (T : V →ₗ[F] W) (A : Submodule F V) :
    finrank F (A.map T) + finrank F (A ⊓ T.ker : Submodule F V) = finrank F A := by
  have h := finrank_range_add_finrank_ker (T.domRestrict A)
  rw [range_domRestrict, ker_domRestrict, ← finrank_map_subtype_eq A, map_comap_subtype] at h
  exact h

theorem next (T : V →ₗ[F] V) (D A B : Submodule F V) (le : A ≤ B) :
    finrank F (D ⊔ B.map T : Submodule F V) + finrank F A ≤
      finrank F (D ⊔ A.map T : Submodule F V) + finrank F B := by
  have left := finrank_sup_add_finrank_inf_eq D (A.map T)
  have right := finrank_sup_add_finrank_inf_eq D (B.map T)
  have small := finrank_mono (inf_le_inf_left D (map_mono (f := T) le))
  have kernel := finrank_mono (inf_le_inf_right (T.ker) le)
  have a := rank_map T A
  have b := rank_map T B
  omega

theorem average (r : ℕ → ℕ) (inc : ∀ j, r j ≤ r (j+1))
    (dec : ∀ j, r (j+2) + r j ≤ r (j+1) + r (j+1)) (m h : ℕ) :
    (m+h) * (r (m+h) - r m) ≤ h * r (m+h) := by
  let g := fun j => r (j+1) - r j
  have down : Antitone g := by
    apply antitone_nat_of_succ_le
    intro j
    change g (j+1) ≤ g j
    have e1 : g j + r j = r (j+1) := Nat.sub_add_cancel (inc j)
    have e2 : g (j+1) + r (j+1) = r (j+2) := Nat.sub_add_cancel (inc (j+1))
    have := dec j
    omega
  have left : m * g m ≤ r m := by
    induction m with
    | zero => simp
    | succ k ih =>
      refine (Nat.mul_le_mul_left (k+1) (down (Nat.le_succ k))).trans ?_
      rw [Nat.succ_mul]
      have hg : g k + r k = r (k+1) := Nat.sub_add_cancel (inc k)
      omega
  have right : r (m+h) ≤ r m + h * g m := by
    induction h with
    | zero => simp
    | succ k ih =>
      have z := down (Nat.le_add_right m k)
      have hg : g (m+k) + r (m+k) = r (m+k+1) := Nat.sub_add_cancel (inc (m+k))
      rw [Nat.succ_mul, ← Nat.add_assoc m k 1]
      omega
  have z := Nat.mul_le_mul_left m right
  have y := Nat.mul_le_mul_left h left
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m h, Nat.mul_assoc] at z
  rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul]
  omega

theorem loss (T : V →ₗ[F] V) (D : Submodule F V) (E : ℕ → Submodule F V)
    (start : E 0 = ⊥) (step : ∀ j, E (j+1) = D ⊔ (E j).map T)
    (n h : ℕ) (hn : h ≤ n) (U : Submodule F V)
    (embed : E (n-h) →ₗ[F] U) (inj : Function.Injective embed) :
    n * (finrank F (E n) - finrank F U) ≤ h * finrank F (E n) := by
  have inc (k : ℕ) : E k ≤ E (k+1) := by
    induction k with
    | zero => rw [start]; exact bot_le
    | succ k ih =>
      have h := sup_le_sup_left (map_mono (f := T) ih) D
      rw [← step, ← step] at h
      exact h
  have dec (k : ℕ) : finrank F (E (k+2)) + finrank F (E k) ≤
      finrank F (E (k+1)) + finrank F (E (k+1)) := by
    have a := next T D _ _ (inc k)
    rw [← step, ← step] at a
    exact a
  have a := average (fun i => finrank F (E i)) (fun j => finrank_mono (inc j)) dec (n-h) h
  rw [Nat.sub_add_cancel hn] at a
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (LinearMap.finrank_le_finrank_of_injective inj) _)) a

theorem restrict {U W : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] (O : U →ₗ[F] V) (H : U →ₗ[F] W)
    (T : V →ₗ[F] V) (D : Submodule F V) (E : ℕ → Submodule F V)
    (start : E 0 = ⊥) (step : ∀ j, E (j+1) = D ⊔ (E j).map T)
    (n h : ℕ) (hn : h ≤ n) (last : E n = O.range)
    (embed : E (n-h) →ₗ[F] (H.ker.map O)) (inj : Function.Injective embed) :
    n * (finrank F H.range - finrank F (O.ker.map H)) ≤ h * finrank F O.range := by
  have a := loss T D E start step n h hn _ embed inj
  rw [last] at a
  have b := rank_map O H.ker
  have c := rank_map H O.ker
  rw [inf_comm] at c
  have e := finrank_range_add_finrank_ker H
  have f := finrank_range_add_finrank_ker O
  have eq : finrank F H.range - finrank F (O.ker.map H) =
      finrank F O.range - finrank F (H.ker.map O) := by omega
  rw [eq]
  exact a

end PooledCost.ShiftBudget
