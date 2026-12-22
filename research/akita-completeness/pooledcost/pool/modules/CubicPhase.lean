import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PooledCost.CubicPhase

variable {K : Type} [Field K]

def phase (a b c d e f g h x y z : K) : K :=
  a*x*y*z+b*x*y+c*x*z+d*y*z+e*x+f*y+g*z+h

def independent (e f b c d a : K) : Prop :=
  ¬∃ s : K, e=s*c ∧ f=s*d ∧ b=s*a

theorem shift (a b c d e f g h x y z : K) (ha : a ≠ 0) :
    phase a b c d e f g h (x-d/a) (y-c/a) (z-b/a) =
    a*x*y*z+(e-b*c/a)*x+(f-b*d/a)*y+(g-c*d/a)*z+
      phase a b c d e f g h (-(d/a)) (-(c/a)) (-(b/a)) := by
  unfold phase
  field_simp
  ring

theorem pair (a b c d e f : K) (ha : a ≠ 0) (r : independent e f b c d a) :
    e-b*c/a ≠ 0 ∨ f-b*d/a ≠ 0 := by
  by_cases he : e-b*c/a = 0
  · right
    intro hf
    exact r ⟨b/a, by rw [sub_eq_zero.mp he]; ring, by rw [sub_eq_zero.mp hf]; ring,
      by field_simp⟩
  · exact Or.inl he

theorem two (a b c d e f g : K) (ha : a ≠ 0)
    (hz : independent e f b c d a) (hy : independent e g c b d a)
    (hx : independent f g d b c a) :
    (e-b*c/a ≠ 0 ∧ f-b*d/a ≠ 0) ∨ (e-b*c/a ≠ 0 ∧ g-c*d/a ≠ 0) ∨
      (f-b*d/a ≠ 0 ∧ g-c*d/a ≠ 0) := by
  have u := pair a b c d e f ha hz
  have v := pair a c b d e g ha hy
  have w := pair a d b c f g ha hx
  rw [mul_comm c b] at v
  rw [mul_comm d b, mul_comm d c] at w
  rcases u with a' | b'
  · rcases w with b' | c'
    · exact Or.inl ⟨a', b'⟩
    · exact Or.inr (Or.inl ⟨a', c'⟩)
  · rcases v with a' | c'
    · exact Or.inl ⟨a', b'⟩
    · exact Or.inr (Or.inr ⟨b', c'⟩)

theorem eliminate (a e y z : K) (ha : a ≠ 0) (he : e ≠ 0) (s : a*y*z+e = 0) :
    y ≠ 0 ∧ z = -e/(a*y) := by
  have hy : y ≠ 0 := by
    intro h
    simp [h,he] at s
  refine ⟨hy, (eq_div_iff (mul_ne_zero ha hy)).mpr ?_⟩
  rw [mul_comm, eq_neg_iff_add_eq_zero]
  exact s

end PooledCost.CubicPhase
