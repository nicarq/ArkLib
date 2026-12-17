import Compression

open Finset
open scoped Classical

namespace AkitaPivots

variable {H Y : Type} [Fintype H] [Fintype Y] [AddCommGroup H] [AddCommGroup Y]

theorem zeroFiber (g : H →+ Y) (surj : Function.Surjective g) :
    (∑ h, if g h = 0 then (1:ℝ) else 0) = (Fintype.card H : ℝ) / Fintype.card Y := by
  let count (y : Y) := ∑ h, if g h = y then (1:ℝ) else 0
  have constant (y : Y) : count y = count 0 := by
    obtain ⟨t, ht⟩ := surj y
    symm
    apply Fintype.sum_equiv (Equiv.addRight t)
    intro h
    simp [map_add, ht]
  have total : (∑ y, count y) = (Fintype.card H : ℝ) := by
    unfold count
    rw [sum_comm]
    simp
  rw [sum_congr rfl (fun y _ => constant y), sum_const, card_univ, nsmul_eq_mul] at total
  exact (eq_div_iff (by positivity)).mpr ((mul_comm (count 0) _).trans total)

variable {U R J B : Type} [CommRing R] [Fintype R] [Fintype J] [Fintype B]

def multiply (d : U → J → R) (h : B → J → R) (u : U) (b : B) : R :=
  ∑ j, h b j * d u j

theorem pairCollision [DecidableEq B] (d : U → J → R)
    (unit : ∀ u v, v ≠ u → ∃ j, IsUnit (d v j - d u j)) (u v : U) (ne : v ≠ u) :
    (∑ h : B → J → R, if multiply d h v = multiply d h u then (1:ℝ) else 0) =
      (Fintype.card (B → J → R) : ℝ) / Fintype.card (B → R) := by
  let g : (B → J → R) →+ (B → R) := {
    toFun := fun h b => ∑ j, h b j * (d v j - d u j)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, sum_add_distrib]
  }
  have onto : Function.Surjective g := by
    obtain ⟨k, hk⟩ := unit u v ne
    obtain ⟨t,ht⟩ := hk.exists_left_inv
    intro y
    refine ⟨fun b j => if j = k then y b * t else 0, ?_⟩
    funext b
    simp [g, ite_mul, mul_assoc, ht]
  have same (h : B → J → R) : g h = 0 ↔ multiply d h v = multiply d h u := by
    have diff : g h = multiply d h v - multiply d h u := by
      ext
      simp [g, multiply, mul_sub, sum_sub_distrib]
    rw [diff, sub_eq_zero]
  simpa only [same] using zeroFiber g onto

omit [Fintype B] in
theorem pairComparison {A : Type} [Fintype A] (d : A → J → R)
    (unit : ∀ u v, v ≠ u → ∃ j, IsUnit (d v j - d u j))
    (s : ℝ) (sp : 0 ≤ s)
    (w : (Fin 2 → J → R) → (Fin 2 → R) → ℝ)
    (rangeW : ∀ h y, 0 ≤ w h y ∧ w h y ≤ 1) :
    4*s * |∑ h, ∑ y, (load (multiply d) h y -
      (Fintype.card A : ℝ) / Fintype.card (Fin 2 → R)) * w h y| ≤
      Fintype.card (Fin 2 → J → R) * (Fintype.card A + Fintype.card (Fin 2 → R)*s^2) := by
  let N : ℝ := Fintype.card (Fin 2 → R)
  have pos : 0 < N := by unfold N; positivity
  have size : (Fintype.card A : ℝ) = Fintype.card A / N * N :=
    (div_mul_cancel₀ _ pos.ne').symm
  have collision (u v : A) (ne : v ≠ u) :
      (∑ h : Fin 2 → J → R, if multiply d h v = multiply d h u then (1:ℝ) else 0) =
        (Fintype.card (Fin 2 → J → R) : ℝ) / N := pairCollision d unit u v ne
  have bound := compressionEvent (multiply d) _ N size rfl pos
    (fun u v ne => by
      rw [← collision u v ne]
      apply sum_congr rfl
      intro h _
      by_cases eq : multiply d h v = multiply d h u <;> simp [eq]) s sp w rangeW
  rw [← size] at bound
  exact bound

theorem leakageCost {L : Type} [Fintype L] (diff count : L → ℝ)
    (s N H K : ℝ) (sp : 0 ≤ s) (hp : 0 ≤ H) (total : ∑ l, count l = K)
    (budget : Fintype.card L * (N*s^2) ≤ 2*K)
    (cell : ∀ l, 4*s * |diff l| ≤ H*(count l + N*s^2)) :
    4*s * |∑ l, diff l| ≤ 3*H*K := by
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs diff univ) (by positivity : 0 ≤ 4*s))
  rw [mul_sum]
  apply le_trans (sum_le_sum (fun l _ => cell l))
  rw [← mul_sum, sum_add_distrib, total, sum_const, card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left budget hp]

end AkitaPivots
