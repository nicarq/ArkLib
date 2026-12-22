import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace PooledCost.SignedPlanes

def hit (x : ℤ) : ℤ := if (x + 8) % 16 = 0 then 1 else 0

def next (x : ℤ) : ℤ := (x + 8) / 16

def count : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, x => hit x + count n (next x)

def valid (x : ℤ) : Prop := -2290649125 ≤ x ∧ x ≤ 2004318071

theorem carry (x y c r d : ℤ)
    (hc : c = -1 ∨ c = 0) (hr : r = 0 ∨ r = 3 ∨ r = 6)
    (h : x + y + c = r + 16*d) :
    ∃ e : ℤ, (e = -1 ∨ e = 0) ∧ next x + next y + e = d ∧
      hit x + hit y ≤ 1 + c - e - (if r = 3 ∧ c = 0 then 1 else 0) := by
  refine ⟨d - next x - next y, ?_⟩
  unfold next hit
  split_ifs <;> omega

def rest : ℕ → ℤ → ℤ
  | 0, x => x
  | n+1, x => rest n (next x)

theorem ends (x : ℤ) (hx : valid x) : rest 8 x = 0 := by
  unfold valid at hx
  simp only [rest, next]
  omega

theorem full (n : ℕ) (x : ℤ) :
    count n x ≤ n ∧ (count n x = n → 15*x + 8*(16^n-1) = 15*16^n*rest n x) := by
  induction n generalizing x with
  | zero => simp [count, rest]
  | succ n ih =>
    obtain ⟨hu, he⟩ := ih (next x)
    rw [count, rest, pow_succ]
    by_cases h : (x+8)%16 = 0
    · simp only [hit, h, ite_true]
      refine ⟨by omega, fun hh => ?_⟩
      have eq := he (by omega)
      have v : x = 16*next x - 8 := by unfold next; omega
      calc
        _ = 16 * (15*next x + 8*(16^n-1)) := by
          conv => lhs; rw [v]
          ring
        _ = _ := by rw [eq]; ring
    · simp [hit, h]
      exact ⟨by omega, fun hh => by omega⟩

theorem one (x : ℤ) (hx : valid x) : count 8 x ≤ 7 := by
  obtain ⟨hu, he⟩ := full 8 x
  rw [ends x hx] at he
  unfold valid at hx
  norm_num at he hu
  omega

theorem sum (n : ℕ) (x y c d : ℤ) (hx : rest n x = 0) (hy : rest n y = 0)
    (hc : c = -1 ∨ c = 0) (h : x + y + c = d*16^n) :
    count n x + count n y ≤ n + c - d := by
  induction n generalizing x y c with
  | zero =>
    simp only [rest] at hx hy
    simp only [count, pow_zero] at *
    omega
  | succ n ih =>
    obtain ⟨e, he, ht, hp⟩ := carry x y c 0 (d*16^n) hc (by omega) (by rw [h, pow_succ]; ring)
    have ht' := ih _ _ _ hx hy he ht
    simp only [count]
    simp at hp
    omega

theorem opposite (x y : ℤ) (hx : valid x) (hy : valid y)
    (h : x + y = 0 ∨ x + y = -4294967197) :
    count 8 x + count 8 y ≤ 8 := by
  obtain ⟨b, hb, hbxy⟩ : ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ x+y = -4294967197*b := by
    rcases h with h|h
    · exact ⟨0, Or.inl rfl, by omega⟩
    · exact ⟨1, Or.inr rfl, by omega⟩
  obtain ⟨c1, a1, h1, t1⟩ := carry x y 0 (3*b) (-268435450*b) (by omega) (by omega) (by omega)
  obtain ⟨c2, a2, h2, t2⟩ := carry _ _ c1 (6*b) (-16777216*b) a1 (by omega)
    (show next x + next y + c1 = _ by omega)
  have u := sum 6 (next (next x)) (next (next y)) c2 (-b)
    (ends x hx) (ends y hy) a2 (by norm_num; omega)
  simp only [count] at u ⊢
  rcases hb with h|h <;> subst b <;> simp at t1 t2 <;> omega

end PooledCost.SignedPlanes
