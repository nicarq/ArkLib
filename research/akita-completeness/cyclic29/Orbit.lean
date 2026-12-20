module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AkitaOrbit

variable {G I K : Type*} [AddCommGroup G] [Fintype G] [CommRing K]

def combine (s : I → G → K) (a : G → K) (i : I) (t : G) : K :=
  ∑ u, a u * s i (t + u)

theorem exchange (s : I → G → K) (a b : G → K) (i j : I) (d u v : G) :
    ∑ t, a u * s i (t + u) * (b v * s j (d - t + v)) =
    ∑ t, b v * s i (t + v) * (a u * s j (d - t + u)) := by
  refine Fintype.sum_equiv (Equiv.addRight (u - v)) _ _ ?_
  intro t
  change a u * s i (t + u) * (b v * s j (d - t + v)) =
    b v * s i (t + (u - v) + v) * (a u * s j (d - (t + (u - v)) + u))
  rw [show t + (u - v) + v = t + u by abel, show d - (t + (u - v)) + u = d - t + v by abel]
  ring

theorem commute {J : Type*} [Fintype J] (f : J → J → J → K) :
    ∑ t, ∑ v, ∑ u, f t v u = ∑ v, ∑ u, ∑ t, f t v u := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem cross (s : I → G → K) (a b : G → K) (i j : I) (d : G) :
    ∑ t, combine s a i t * combine s b j (d - t) =
    ∑ t, combine s b i t * combine s a j (d - t) := by
  simp only [combine, Finset.sum_mul, Finset.mul_sum]
  conv =>
    lhs
    rw [commute, Finset.sum_comm]
  conv =>
    rhs
    rw [commute]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => exchange s a b i j d u v

theorem skew_zero (s : I → G → K) (a b : G → K) (i j : I) (d : G) :
    ∑ t, (combine s a i t * combine s b j (d - t) -
          combine s b i t * combine s a j (d - t)) = 0 := by
  rw [Finset.sum_sub_distrib, cross s a b, sub_self]

theorem proportional {L J : Type*} [Field L] {x y : J → L}
    (h : ∀ i j, x i * y j - y i * x j = 0) (i : J) (hi : x i ≠ 0) :
    ∀ j, y j = y i / x i * x j := by
  intro j
  rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm (y j)]
  exact sub_eq_zero.mp (h i j)

end AkitaOrbit
