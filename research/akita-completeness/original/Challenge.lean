import StockFold
import StockSampler
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

abbrev Query := Fin 30 → Fin 4 → Word
/-- Level 1 takes an ordinary endpoint. The next four take unpadded tensor endpoints. -/
abbrev Points := Fin 5 → Fin 26 → Fin 4 → Word
abbrev Proposals := (h : Fin 7) → Fin 4096 → Attempt h.val
abbrev Coins := Tape × Points × Proposals

instance coinsSpace : Fintype Coins := inferInstanceAs (Fintype (Tape × Points × Proposals))

def extend {n : ℕ} (p : Fin n → Fin 4 → Word) : Point := fun j =>
  if h : j < n then words (p ⟨j, h⟩) else scalar 0

def point (r : Query) (p : Points) (h : ℕ) : Point :=
  if h = 0 then extend r
  else if h' : h - 1 < 5 then extend (p ⟨h - 1, h'⟩) else fun _ => scalar 0

def first {h n : ℕ} (x : Vector) (a : Fin n → Attempt h) : Option Mask :=
  (List.ofFn a).findSome? (trial x)

def reached (f : Coefficients) (r : Query) (ω : Coins) : ℕ → Option Vector
  | 0 => some (native f)
  | h + 1 => do
    let x ← reached f r ω h
    if hj : h < 6 then
      let m ← first x (ω.2.2 ⟨h, Nat.lt_succ_of_lt hj⟩)
      some (next ω.1 (level h) (point r ω.2.1 h) x m)
    else none

def mean {α : Type} [Fintype α] (F : α → ℝ) : ℝ :=
  ∑ a, (Fintype.card α : ℝ)⁻¹ * F a

def admission (h : ℕ) (x : Vector) : ℝ :=
  mean fun a : Attempt h => if trial x a = none then 0 else 1

def score (f : Coefficients) (r : Query) (h : Fin 7) (ω : Coins) : ℝ :=
  match reached f r ω h.val with
  | none => 1
  | some x => admission h.val x

def exhaustion (f : Coefficients) (r : Query) (h : Fin 7) : ℝ :=
  mean fun ω => (1 - score f r h ω) ^ 4096

/-- Akita Theorem 10.9, (154), on the coefficient process with unrelated early stops omitted. -/
def ResponseBound (ξ : Fin 7 → ℝ) : Prop :=
  ∀ f r h, exhaustion f r h ≤ ξ h

/-- A sufficient research target for all response stages of the fp32 direct 30-variable row. -/
def Challenge : Prop :=
  ∃ ξ : Fin 7 → ℝ, ResponseBound ξ ∧ ∑ h, ξ h ≤ (1 : ℝ) / 2 ^ 128

end AkitaOriginal.Stock
