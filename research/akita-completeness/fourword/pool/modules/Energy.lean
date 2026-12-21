import Pool.ExactSplit
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin

namespace FourWord.Energy

abbrev Planes := Fin 8 → ℚ
abbrev Part := Fin 16 × Fin 2
abbrev Colors := Fin 16 → Position → Fin 2

def layout : (Fin 16 × Position) ≃ Fin 128 where
  toFun z := physical z.1 z.2
  invFun i := (Fin.ofNat 16 i.val, decide (i.val / 16 % 2 = 1), Fin.ofNat 4 (i.val / 32))
  left_inv := by
    rintro ⟨a,b,j⟩
    cases b <;> simp [physical, Fin.ext_iff]
    · omega
    · exact ⟨decide_eq_true (by omega), by omega⟩
  right_inv := by
    intro i
    apply Fin.ext
    simp [physical, Bool.toNat]
    split <;> omega

def weight (i : ℕ) : ℚ := if i % 4 = 0 then 1 else 2

def share (b : Part) : ℚ := weight b.1.val / 56

def total (d : Fin 128 → Planes) : Planes := ∑ i, weight i.val • d i

def subtotal (c : Colors) (d : Fin 128 → Planes) (b : Part) : Planes :=
  (56 : ℚ) • ∑ p : Position with c b.1 p = b.2, d (physical b.1 p)

theorem nonneg (b : Part) : 0 ≤ share b := by
  unfold share weight
  split <;> norm_num

theorem unit : ∑ b, share b = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ, share, weight]

theorem conserve (c : Colors) (d : Fin 128 → Planes) :
    ∑ b : Part, share b • subtotal c d b = total d := by
  unfold total
  rw [← Equiv.sum_comp layout, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [share, subtotal, smul_smul, div_mul_cancel₀ _ (by norm_num : (56 : ℚ) ≠ 0)]
  rw [← Finset.smul_sum, Finset.sum_fiberwise, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have shift : (physical a p).val % 4 = a.val % 4 := by
    simp only [physical]
    omega
  change weight a.val • d (physical a p) = weight (physical a p).val • d (physical a p)
  simp only [weight, shift]

theorem combine (c : Colors) (d : Fin 128 → Planes) (f : Planes → ℚ)
    (hf : ConvexOn ℚ Set.univ f) :
    f (total d) ≤ ∑ b : Part, share b * f (subtotal c d b) := by
  rw [← conserve c d]
  exact hf.map_sum_le (fun b _ => nonneg b) unit (fun _ _ => Set.mem_univ _)

end FourWord.Energy
