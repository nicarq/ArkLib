import PaperLib.Probability.Concentration.FiniteDoobFreedman
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset Metric.NaorNeiman ProbabilityTheory

namespace AkitaInputs

variable {n : ℕ} {α : Type} [Fintype α]

noncomputable def total (f : Fin n → α → ℝ) (x : Fin n → α) : ℝ :=
  ∑ i, f i (x i)

theorem totalMean {w : Fin n → α → ℝ} (hw : IsProbWeight w) (f : Fin n → α → ℝ) :
    (∑ x, configWeight w x * total f x) = ∑ i, ∑ a, w i a * f i a := by
  classical
  simp only [total, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have marginal (a : α) :
      (∑ x : Fin n → α, if x i = a then configWeight w x else 0) = w i a := by
    have h := weightedPiProb_coord hw i (fun b => b = a)
    rw [weightedPiProb_eq] at h
    simpa using h
  calc
    _ = ∑ x : Fin n → α, ∑ a, (if x i = a then configWeight w x else 0) * f i a := by
      simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => by rw [← sum_mul, marginal]

omit [Fintype α] in
theorem totalChange (f : Fin n → α → ℝ) {b : ℝ}
    (bounded : ∀ i a, 0 ≤ f i a ∧ f i a ≤ b)
    (i : Fin n) (x : Fin n → α) (u v : α) :
    |total f (Function.update x i u) - total f (Function.update x i v)| ≤ b := by
  unfold total
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [Function.update_self]
    rw [abs_le]
    constructor <;> linarith [(bounded i u).1, (bounded i u).2, (bounded i v).1, (bounded i v).2]
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

theorem lastAverage {w : Fin (n+1) → α → ℝ} (hw : IsProbWeight w)
    (f : Fin (n+1) → α → ℝ) (d : ℝ) (x : Fin n → α) :
    (∑ a, w (Fin.last n) a * (d + total f (Fin.snoc x a))) =
    d + (∑ a, w (Fin.last n) a * f (Fin.last n) a) + total (fun i => f i.castSucc) x := by
  simp only [total, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [mul_add, sum_add_distrib, ← sum_mul, hw.2]
  ring

theorem varAdd {w : Fin n → α → ℝ} (hw : IsProbWeight w)
    (f : Fin n → α → ℝ) (d : ℝ) (x : Fin n → α) :
    doobCondVar w (fun z => d + total f z) x ≤ ∑ i, ∑ a, w i a * (f i a)^2 := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    let i := Fin.last n
    let m := ∑ a, w i a * f i a
    let pre : Fin n → α := fun j => x j.castSucc
    have hpre : IsProbWeight (fun j : Fin n => w j.castSucc) :=
      ⟨fun j => hw.1 _, fun j => hw.2 _⟩
    rw [doobCondVar_succ, Fin.sum_univ_castSucc]
    simp only [lastAverage hw]
    apply add_le_add (ih hpre (fun j => f j.castSucc) (d+m) pre)
    have diff (a : α) : d + total f (Fin.snoc pre a) -
        (d + m + total (fun j : Fin n => f j.castSucc) pre) = f i a - m := by
      simp only [total, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, i]
      ring
    change (∑ a, w i a * (d + total f (Fin.snoc pre a) -
        (d + m + total (fun j : Fin n => f j.castSucc) pre))^2) ≤ ∑ a, w i a * (f i a)^2
    have expansion (a : α) : w i a * (f i a - m)^2 =
        w i a * (f i a)^2 - w i a * f i a * (2*m) + w i a * m^2 := by ring
    simp only [diff, expansion, sum_add_distrib, sum_sub_distrib, ← sum_mul, hw.2]
    change _ - m * (2*m) + 1*m^2 ≤ _
    linarith [sq_nonneg m]

theorem clippedTail {w : Fin n → α → ℝ} (hw : IsProbWeight w) (f : Fin n → α → ℝ)
    (bounded : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 43/100)
    (first : (∑ i, ∑ a, w i a * f i a) ≤ 17/2)
    (second : (∑ i, ∑ a, w i a * (f i a)^2) ≤ 2/5) :
    (∑ x ∈ univ.filter (fun x => (512:ℝ) * (54/1000) ≤ total f x), configWeight w x)
      ≤ Real.exp (-20) := by
  classical
  have h := prodDist_doob_freedman_upper_tail hw (total f)
    (b := 43/100) (V := 2/5) (u := 19)
    (totalChange f bounded) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans ?_ (h.trans (Real.exp_le_exp.mpr (by norm_num)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [totalMean hw]
      linarith [(mem_filter.mp hx).2]
    · have hvar := (varAdd hw f 0 x).trans second
      simpa using hvar
  · exact fun x _ _ => configWeight_nonneg hw x

#print axioms totalMean
#print axioms totalChange
#print axioms varAdd
#print axioms clippedTail

end AkitaInputs
