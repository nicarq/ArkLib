import Normalized
import Mathlib.Tactic.Ring

open Finset

noncomputable section

namespace AkitaOriginal.Stock

variable {I : Type} [Fintype I]

def squareEnergy (r s : I → ℝ) : ℝ := ∑ i, (r i)^2 + ∑ i, (s i)^2

def componentDot (r s u v : I → ℝ) : ℝ := ∑ i, (r i * u i + s i * v i)

theorem centered_square (r s u v : I → ℝ) :
    squareEnergy r s =
      squareEnergy (fun i => r i - u i) (fun i => s i - v i) +
      2 * componentDot r s u v - squareEnergy u v := by
  unfold squareEnergy componentDot
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem principal_split (r s u v : I → ℝ) (t m shift c chi endpoint ray : ℝ)
    (hray : 3 * (ray + shift) = t * squareEnergy r s)
    (hlin : 2 * t * componentDot r s u v - t * squareEnergy u v =
      c + 3 * chi + endpoint) :
    3 * (m - 116/5) = (c - 3 * shift - 348/5) +
      3 * chi + endpoint + t * squareEnergy
        (fun i => r i - u i) (fun i => s i - v i) + 3 * (m - ray) := by
  rw [centered_square r s u v] at hray
  linarith only [hray, hlin]

end AkitaOriginal.Stock
