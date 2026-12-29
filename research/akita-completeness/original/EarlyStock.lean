import EarlyAdmission
import EarlyNative
import Exceptional

open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

theorem reached_step {f : Coefficients} {r : Query} {ω : Coins} {n : ℕ} {x : Vector}
    (h : reached f r ω (n + 1) = some x) :
    ∃ y m, reached f r ω n = some y ∧ x = next ω.1 (level n) (point r ω.2.1 n) y m := by
  rw [reached] at h
  cases he : reached f r ω n with
  | none => simp [he] at h
  | some y =>
    rw [he] at h
    simp only at h
    split at h
    · rename_i hn
      cases hc : first y (ω.2.2 ⟨n, Nat.lt_succ_of_lt hn⟩) with
      | none => simp [hc] at h
      | some m => exact ⟨y,m,rfl,by simpa [hc,eq_comm] using h⟩
    · contradiction

def earlyFailure : ℕ → ℝ
  | 0 => 0.003279282600
  | 1 => 0.000000001500
  | 2 => 0.0047198061
  | _ => 1

theorem early_score (f : Coefficients) (r : Query) (ω : Coins) (h : Fin 7)
    (hh : h.val ≤ 2) : 1 - earlyFailure h.val ≤ score f r h ω := by
  unfold score
  cases he : reached f r ω h.val with
  | none =>
    have hv : h.val = 0 ∨ h.val = 1 ∨ h.val = 2 := by omega
    rcases hv with hv | hv | hv <;> norm_num [hv, earlyFailure]
  | some x =>
    have hv : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hv with rfl | rfl | rfl
    · have hx : x = native f := (Option.some.inj he).symm
      rw [hx]
      exact root_admission (native_digits f)
    · obtain ⟨y,m,_,rfl⟩ := reached_step (n := 0) he
      exact first_admission (first_digits ω.1 _ y m)
    · obtain ⟨y,m,_,rfl⟩ := reached_step (n := 1) he
      obtain ⟨z,hz,e⟩ := second_digits ω.1 (point r ω.2.1 1) y m
      change 1 - (0.0047198061 : ℝ) ≤ admission 2 (next ω.1 one (point r ω.2.1 1) y m)
      rw [e]
      exact le_trans (by norm_num) (second_admission hz)

theorem early_exceptional (f : Coefficients) (r : Query) (h : Fin 7) (hh : h.val ≤ 2) :
    exceptional f r h = 0 := by
  have hb : (1 : ℝ) / 40 ≤ 1 - earlyFailure h.val := by
    have hv : h.val = 0 ∨ h.val = 1 ∨ h.val = 2 := by omega
    rcases hv with hv | hv | hv <;> norm_num [hv, earlyFailure]
  have hp (ω : Coins) := not_lt.mpr (hb.trans (early_score f r ω h hh))
  simp only [exceptional, hp, ↓reduceIte, mean_const]

theorem through_third {f : Coefficients} {r : Query} (h3 : exceptional f r 3 ≤ 1 / 2 ^ 136)
    (h : Fin 7) (hh : h.val ≤ 3) : exceptional f r h ≤ 1 / 2 ^ 136 := by
  by_cases he : h.val ≤ 2
  · rw [early_exceptional f r h he]
    positivity
  · have hh3 : h = 3 := by omega
    exact hh3.symm ▸ h3

end AkitaOriginal.Stock
