import Mathlib

namespace AkitaSplit

theorem parity_sections {K : Type*} [Field K] (a b v : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    a*(v/a) + b*0 = v ∧ a*0 + b*(v/b) = v := by
  constructor <;> field_simp <;> ring

theorem target_section {K : Type*} [Field K] (a b c d : K)
    (h : a*d-b*c ≠ 0) (v : K) :
    a*(d*v/(a*d-b*c)) + b*(-c*v/(a*d-b*c)) = v ∧
    c*(d*v/(a*d-b*c)) + d*(-c*v/(a*d-b*c)) = 0 := by
  constructor <;> field_simp <;> ring

theorem moment_sides {U : Type*} [Fintype U] (a b : U → ℝ) (p q : ℝ)
    (left : ∑ u, a u ^ 2 ≤ (Fintype.card U : ℝ)*p)
    (right : ∑ u, b u ^ 2 ≤ (Fintype.card U : ℝ)*q) :
    (∑ u, a u*b u)^2 ≤ (Fintype.card U : ℝ)^2 * (p*q) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [sq (Fintype.card U : ℝ),mul_mul_mul_comm]
  exact hh.trans (mul_le_mul left right (by positivity) ((by positivity : 0 ≤ ∑ u, a u ^ 2).trans left))

theorem pooled_count (n e f u h c a m : ℕ)
    (ends : u ≤ e) (interiors : f + e ≤ n) (ha : a ≤ c) :
    m + (f+u)*(c+4*h-a) + (n-e-f)*(c+f) + (e-u)*(c+f+u) + (n-e-f)*u + (f+u)*a =
      m + n*c + (f+u)*(4*h+n-(f+u)) := by
  have reduced : c + 4*h = (c+4*h-a)+a := by omega
  have rest : n = n-e-f + (e-u) + (f+u) := by omega
  have last : 4*h+n-(f+u) = 4*h+(n-e-f)+(e-u) := by omega
  rw [last]
  nlinarith only [congrArg (fun x : ℕ => x*c) rest, congrArg (fun x : ℕ => (f+u)*x) reduced]

theorem packing_split (k a b : ℕ) (unblocked : 1 ≤ a+b)
    (slots : k ≤ a+b+2) (fail : 3*a+2*b < k) :
    k = 3 ∧ a = 0 ∧ b = 1 := by omega

theorem disjoint_triples (k a b : ℕ) (slots : k ≤ a+b+2) (rank : a+b ≤ 2) :
    k ≠ 6 := by omega

end AkitaSplit
