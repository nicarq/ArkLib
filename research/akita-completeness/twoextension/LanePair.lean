module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AkitaLanes

section

variable {K : Type*} [CommRing K]

theorem conjugate (Y A B r t : K)
    (hr : r * (A + Y * B) = B + 2 * Y * A)
    (ht : t * (A - Y * B) = B - 2 * Y * A) :
    (2 - r * t) * (2 * Y) * ((A + Y * B) * (A - Y * B)) =
      (1 + 2 * Y ^ 2) * (r - t) * ((A + Y * B) * (A - Y * B)) := by
  calc
    _ = (2 * ((A + Y * B) * (A - Y * B)) -
        (r * (A + Y * B)) * (t * (A - Y * B))) * (2 * Y) := by ring
    _ = (1 + 2 * Y ^ 2) * ((r * (A + Y * B)) * (A - Y * B) -
        (t * (A - Y * B)) * (A + Y * B)) := by rw [hr, ht]; ring
    _ = _ := by ring

theorem pullback (a b c d x y r t s : K)
    (hr : r * (c * x + d) = a * x + b)
    (ht : t * (c * y + d) = a * y + b)
    (hs : 2 - r * t = s * (r - t)) :
    (2 * c ^ 2 - a ^ 2) * (x * y) + (2 * c * d - a * b) * (x + y) +
      (2 * d ^ 2 - b ^ 2) = (a * d - b * c) * s * (x - y) := by
  calc
    _ = 2 * (c * x + d) * (c * y + d) - (a * x + b) * (a * y + b) := by ring
    _ = (2 - r * t) * (c * x + d) * (c * y + d) := by rw [← hr, ← ht]; ring
    _ = s * (r * (c * x + d) * (c * y + d) - t * (c * y + d) * (c * x + d)) := by
      rw [hs]
      ring
    _ = _ := by rw [hr, ht]; ring

theorem determinant (a b c d : K) :
    (2 * c ^ 2 - a ^ 2) * (2 * d ^ 2 - b ^ 2) - (2 * c * d - a * b) ^ 2 =
      -2 * (a * d - b * c) ^ 2 := by ring

def certificate (Z C D E F a b c d : K) : K :=
  (a ^ 2 - 2 * c ^ 2) * (C ^ 2 - Z * D ^ 2) +
  (b ^ 2 - 2 * d ^ 2) * (E ^ 2 - Z * F ^ 2) +
  (a * b - 2 * c * d) * (2 * (C * E - Z * D * F)) +
  (a * d - b * c) * ((1 + 2 * Z) * (C * F - D * E))

theorem expand (Z C D E F a b c d : K) :
    certificate Z C D E F a b c d =
      (a * C + b * E + 2 * Z * (c * D + d * F)) *
      (a * C + b * E + (c * D + d * F)) -
      (Z * (a * D + b * F) + (c * C + d * E)) *
      (a * D + b * F + 2 * (c * C + d * E)) := by
  unfold certificate
  ring

end

variable {K : Type*} [Field K]

theorem zero_direction (P Q R S A B : K)
    (hn : P * S - Q * R ≠ 0)
    (h₁ : P * A + Q * B = 0) (h₂ : R * A + S * B = 0) :
    A = 0 ∧ B = 0 := by
  have hA : (P * S - Q * R) * A = 0 := by
    calc
      _ = S * (P * A + Q * B) - Q * (R * A + S * B) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  have hB : (P * S - Q * R) * B = 0 := by
    calc
      _ = P * (R * A + S * B) - R * (P * A + Q * B) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  exact ⟨(mul_eq_zero.mp hA).resolve_left hn, (mul_eq_zero.mp hB).resolve_left hn⟩

end AkitaLanes
