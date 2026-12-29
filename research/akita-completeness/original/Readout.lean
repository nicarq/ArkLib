import Influence
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card

open scoped Classical
open Finset PaperLib.Probability.Concentration

noncomputable section

namespace AkitaOriginal

variable {n : ℕ} {α : Type*} [Field α] [Fintype α] {β : Type*} [Fintype β]

def uniform (n : ℕ) (α : Type*) [Fintype α] (_ : Fin n) (_ : α) : ℝ :=
  (Fintype.card α : ℝ)⁻¹

omit [Field α] in
theorem uniform_sum [Nonempty α] (j : Fin n) :
    (∑ z, uniform n α j z) = 1 := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform, h]

def readout (v : Fin n → α) (x : Tape n α) : α := ∑ i, v i * x i

def avg (h : α → ℝ) : ℝ := ∑ a, (Fintype.card α : ℝ)⁻¹ * h a

def live (v : Fin n → α) : Finset (Fin n) :=
  univ.filter (fun i => v i ≠ 0)

omit [Fintype α] in
theorem readout_update (v : Fin n → α) (x : Tape n α) (j : Fin n) (a : α) :
    readout v (Function.update x j a) = v j * a + ∑ i ∈ univ.erase j, v i * x i := by
  unfold readout
  rw [← Finset.add_sum_erase _ _ (mem_univ j), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem redraw_readout (v : Fin n → α) (h : α → ℝ) (j : Fin n) (x : Tape n α) :
    redraw (uniform n α) j (fun y => h (readout v y)) x =
      if j ∈ live v then avg h else h (readout v x) := by
  unfold redraw
  by_cases hj : v j = 0
  · have hj' : j ∉ live v := by simp [live, hj]
    have e (a : α) : readout v (Function.update x j a) = readout v x := by
      simpa only [readout_update, hj, zero_mul, zero_add, Function.update_eq_self] using
        (show readout v (Function.update x j a) = readout v (Function.update x j (x j)) from by
          rw [readout_update, readout_update, hj, zero_mul, zero_mul])
    simp only [e, ite_eq_right hj', ← Finset.sum_mul, uniform_sum, one_mul]
  · have hj' : j ∈ live v := by simp [live, hj]
    rw [ite_eq_left hj', avg]
    let b := ∑ i ∈ univ.erase j, v i * x i
    let e : α ≃ α :=
      { toFun := fun z => v j * z + b
        invFun := fun z => (z - b) / v j
        left_inv := fun z => by dsimp only; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hj]
        right_inv := fun z => by dsimp only; rw [mul_div_cancel₀ _ hj, sub_add_cancel] }
    refine Fintype.sum_equiv e _ _ fun a => ?_
    dsimp only
    rw [readout_update]
    rfl

theorem marginal (v : Fin n → α) (h : α → ℝ) (hv : (live v).Nonempty) :
    finExpect (uniform n α) (fun y => h (readout v y)) = avg h := by
  obtain ⟨j,hj⟩ := hv
  rw [← redraw_mean _ j _ uniform_sum]
  have e : redraw (uniform n α) j (fun y => h (readout v y)) = fun _ => avg h := by
    funext x
    rw [redraw_readout, ite_eq_left hj]
  rw [e, finExpect_const uniform_sum]

def energy (v : β → Fin n → α) (h : β → α → ℝ) (x : Tape n α) : ℝ :=
  ∑ b, h b (readout (v b) x)

theorem degree (v : β → Fin n → α) (h : β → α → ℝ) (d : ℕ)
    (hd : ∀ b, (live (v b)).card = d) :
    cost (uniform n α) (energy v h) = d * finVar (uniform n α) (energy v h) := by
  apply cost_eq_degree_mul _ _ uniform_sum
  intro x
  have e (j : Fin n) : redraw (uniform n α) j (energy v h) x =
      ∑ b, redraw (uniform n α) j (fun y => h b (readout (v b) y)) x := by
    simp only [redraw, energy, Finset.mul_sum]
    exact Finset.sum_comm
  have m (b : β) :
      (∑ j : Fin n, (h b (readout (v b) x) -
        redraw (uniform n α) j (fun y => h b (readout (v b) y)) x)) =
      (d : ℝ) * (h b (readout (v b) x) -
        finExpect (uniform n α) (fun y => h b (readout (v b) y))) := by
    have a (j : Fin n) : (h b (readout (v b) x) -
        redraw (uniform n α) j (fun y => h b (readout (v b) y)) x) =
        if j ∈ live (v b) then h b (readout (v b) x) - avg (h b) else 0 := by
      rw [redraw_readout]
      split <;> simp
    simp only [a, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hd]
    by_cases q : d = 0
    · simp [q]
    · rw [marginal _ _ (Finset.card_pos.mp (by rw [hd]; exact Nat.pos_of_ne_zero q))]
  have total : finExpect (uniform n α) (energy v h) =
      ∑ b, finExpect (uniform n α) (fun y => h b (readout (v b) y)) :=
    finExpect_sum _ _ (fun b y => h b (readout (v b) y))
  rw [total]
  simp only [e, energy, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => m b

end AkitaOriginal
