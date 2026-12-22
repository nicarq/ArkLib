import Pool.ImageShifts
import Mathlib.Tactic.Linarith

namespace PooledCost.TruncatedChunks

open Module LinearMap Submodule

theorem initial (d : ℕ → ℕ) (m t : ℕ) (ht : t ≤ m) (zero : d 0 = 0)
    (convex : ∀ j, j+2 ≤ m → d (j+1) + d (j+1) ≤ d j + d (j+2)) :
    m * d t ≤ t * d m := by
  have step (k : ℕ) (hk : k+1 ≤ m) : (k+1) * d k ≤ k * d (k+1) := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      have a := Nat.mul_le_mul_left (k+1) (convex k hk)
      have b := ih (by omega)
      change (k+2) * d (k+1) ≤ (k+1) * d (k+2)
      linarith only [a,b]
  have all (n : ℕ) (hn : n ≤ m) (low : t ≤ n) : n * d t ≤ t * d n := by
    induction n with
    | zero => simp [Nat.eq_zero_of_le_zero low]
    | succ n ih =>
      by_cases a : t ≤ n
      · by_cases h : n = 0
        · subst n
          simp [Nat.eq_zero_of_le_zero a,zero]
        apply Nat.le_of_mul_le_mul_left (c := n) _ (Nat.pos_of_ne_zero h)
        have x := Nat.mul_le_mul_left (n+1) (ih (by omega) a)
        have y := Nat.mul_le_mul_left t (step n hn)
        linarith only [x,y]
      · rw [show t = n+1 by omega]
  exact all m le_rfl ht

variable {F V W : Type} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]

theorem projected (m h : ℕ) (hh : h ≤ m) (S : ℕ → Submodule F V)
    (shift : V ≃ₗ[F] V) (p : V →ₗ[F] V) (T : V →ₗ[F] W)
    (zero : S 0 = ⊥) (nested : ∀ i, i < m → S i ≤ S (i+1))
    (advance : ∀ i, i < m → ∀ v ∈ S i, shift v ∈ S (i+1))
    (retreat : ∀ i, i+2 ≤ m → ∀ v ∈ S (i+1), shift v ∈ S (i+1) → v ∈ S i)
    (divide : ∀ v ∈ S m, T v = 0 → ∃ u ∈ S (m-h), p u = v) :
    h * finrank F (S m) ≤ m * finrank F ((S m).map T) := by
  have convex (i : ℕ) (hi : i+2 ≤ m) :
      finrank F (S (i+1)) + finrank F (S (i+1)) ≤ finrank F (S i) + finrank F (S (i+2)) := by
    let x := shift.toLinearMap
    have join : S (i+1) ⊔ (S (i+1)).map x ≤ S (i+2) := by
      refine sup_le (nested _ hi) ?_
      rintro _ ⟨v,hv,rfl⟩
      exact advance (i+1) hi v hv
    have meet : S (i+1) ⊓ (S (i+1)).map x ≤ (S i).map x := by
      rintro _ ⟨h1,v,hv,rfl⟩
      exact ⟨v,retreat i hi v hv h1,rfl⟩
    have a := finrank_mono join
    have b := (finrank_mono meet).trans (finrank_map_le x (S i))
    have c := finrank_sup_add_finrank_inf_eq (S (i+1)) ((S (i+1)).map x)
    have e : finrank F ((S (i+1)).map x) = finrank F (S (i+1)) :=
      shift.finrank_map_eq _
    omega
  have segment := initial (fun i => finrank F (S i)) m (m-h)
    (Nat.sub_le _ _) (by simp [zero]) convex
  let g := T.comp (S m).subtype
  have img : g.range ≤ (S m).map T := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v.val,v.property,rfl⟩
  let j : ker g →ₗ[F] V := (S m).subtype.comp (ker g).subtype
  have inc : j.range ≤ (S (m-h)).map p := by
    rintro _ ⟨v,rfl⟩
    exact divide v.val.val v.val.property v.property
  have mono : Function.Injective j := by
    intro u v eq
    exact Subtype.ext (Subtype.ext eq)
  have dim := finrank_range_add_finrank_ker g
  have dimj := finrank_range_add_finrank_ker j
  rw [ker_eq_bot.mpr mono] at dimj
  simp only [finrank_bot, add_zero] at dimj
  have bound : finrank F (S m) ≤ finrank F ((S m).map T) + finrank F (S (m-h)) := by
    rw [← dim, ← dimj]
    exact Nat.add_le_add (finrank_mono img)
      ((finrank_mono inc).trans (finrank_map_le p (S (m-h))))
  have upper := Nat.mul_le_mul_left m bound
  rw [← Nat.sub_add_cancel hh] at upper segment ⊢
  simp only [Nat.add_sub_cancel] at upper segment ⊢
  linarith only [segment, upper]

end PooledCost.TruncatedChunks
