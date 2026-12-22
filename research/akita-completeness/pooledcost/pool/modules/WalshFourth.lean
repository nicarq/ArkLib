import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.WalshFourth

noncomputable def average : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f =>
      (average n (fun t => f (true :: t)) + average n (fun t => f (false :: t))) / 2

noncomputable def constantPart (f : List Bool → ℝ) (t : List Bool) : ℝ :=
  (f (true :: t) + f (false :: t)) / 2

noncomputable def signPart (f : List Bool → ℝ) (t : List Bool) : ℝ :=
  (f (true :: t) - f (false :: t)) / 2

noncomputable def weightedSquares : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f [] ^ 2
  | n + 1, f =>
      weightedSquares n (constantPart f) + 3 * weightedSquares n (signPart f)

theorem average_add (n : ℕ) (f g : List Bool → ℝ) :
    average n (fun t => f t + g t) = average n f + average n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [average, ih]
    ring

theorem average_mul (n : ℕ) (k : ℝ) (f : List Bool → ℝ) :
    average n (fun t => k * f t) = k * average n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [average, ih]
    ring

theorem average_mono (n : ℕ) (f g : List Bool → ℝ) (h : ∀ t, f t ≤ g t) :
    average n f ≤ average n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    have h₁ := ih (fun t => f (true :: t)) (fun t => g (true :: t)) (fun t => h _)
    have h₂ := ih (fun t => f (false :: t)) (fun t => g (false :: t)) (fun t => h _)
    rw [average, average]
    linarith

noncomputable def pair (f g : List Bool → ℝ) (t : List Bool) : ℝ := (f t)^2 * (g t)^2

theorem step (a b c d : ℝ) :
    (2:ℝ)⁻¹ * ((a+b)^2 * (c+d)^2 + (a-b)^2 * (c-d)^2) ≤
      a^2*c^2 + 3*(a^2*d^2) + 3*(b^2*c^2) + 9*(b^2*d^2) := by
  nlinarith only [sq_nonneg (a*d-b*c), sq_nonneg (b*d)]

theorem product (n : ℕ) (f g : List Bool → ℝ) :
    average n (pair f g) ≤ weightedSquares n f * weightedSquares n g := by
  induction n generalizing f g with
  | zero => exact le_rfl
  | succ n ih =>
    let a := constantPart f
    let b := signPart f
    let c := constantPart g
    let d := signPart g
    have action (t : List Bool) :
        (2:ℝ)⁻¹ * (pair f g (true :: t) + pair f g (false :: t)) ≤
          pair a c t + 3 * pair a d t + 3 * pair b c t + 9 * pair b d t := by
      have h := step (a t) (b t) (c t) (d t)
      have add (u : List Bool → ℝ) :
          constantPart u t + signPart u t = u (true :: t) := by
        unfold constantPart signPart
        ring
      have sub (u : List Bool → ℝ) :
          constantPart u t - signPart u t = u (false :: t) := by
        unfold constantPart signPart
        ring
      dsimp only [a,b,c,d] at h
      rw [add, add, sub, sub] at h
      exact h
    have h := average_mono n _ _ action
    simp only [average_add, average_mul] at h
    rw [average, weightedSquares, weightedSquares]
    dsimp only [a,b,c,d] at *
    linarith only [h, ih (constantPart f) (constantPart g), ih (constantPart f) (signPart g),
      ih (signPart f) (constantPart g), ih (signPart f) (signPart g)]

theorem fourth (n : ℕ) (f : List Bool → ℝ) :
    average n (fun t => f t ^ 4) ≤ weightedSquares n f ^ 2 := by
  have h : pair f f = fun t => f t ^ 4 := by
    funext t
    unfold pair
    ring
  rw [← h, sq]
  exact product n f f

end PooledCost.WalshFourth
