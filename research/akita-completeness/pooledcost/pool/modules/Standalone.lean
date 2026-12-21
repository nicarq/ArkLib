import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace PooledCost.Isolated

private def weights : Raw 2 where
  mass i := if i = 0 then 14 / 297 else 283 / 297
  nonneg := by intro i; split <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

private def examplePrefix : Prefix 2 where
  raw := weights
  W j := if j = 0 then 7726610880 else 0
  xD := 0
  pass _ := true
  C i j := if j = 0 then if i = 0 then 13265443844 else 0 else 0

private def single : Reached 1 2 where
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp
  history _ := examplePrefix

private def cost (i : Fin 2) : ℚ := if i = 0 then 1794119046336 / 193 else 0

private theorem value : V examplePrefix = 7726610880 := by
  simp [V, examplePrefix, apply_ite Nat.cast]

private theorem bills (i : Fin 2) : bill examplePrefix i =
    if i = 0 then 13265443844 else 0 := by
  simp [bill, examplePrefix, apply_ite Nat.cast]

private theorem avg (f : Fin 2 → ℚ) :
    mean examplePrefix.raw f = 14 / 297 * f 0 + 283 / 297 * f 1 := by
  norm_num [mean, examplePrefix, weights, Fin.sum_univ_two]

private theorem validCost : Valid examplePrefix cost := by
  constructor
  · intro i
    unfold cost
    split <;> norm_num
  · norm_num [avg, allowance, value, alpha, cost]

theorem impossible_of_le (k : ℕ) (hk : k ≤ 225199388) : ¬ Goal k := by
  intro h
  have bound : response examplePrefix ≤ charge k examplePrefix cost := by
    simpa [single, expected] using h single (fun _ => cost) (fun _ => validCost)
  have passed (i : Fin 2) : examplePrefix.pass i = true := rfl
  have centered : examplePrefix.xD = 0 := rfl
  norm_num [response, charge, variance, avg, proposal, pooled, bills, passed, centered,
    allowance, credit, value, cutoff, gap, scale, alpha, beta, gamma, multiplier,
    cost, min_def, max_def] at bound

  have upper : (k : ℚ) ≤ 225199388 := by exact_mod_cast hk
  linarith only [upper, bound]

theorem impossible_225199388 : ¬ Goal 225199388 :=
  impossible_of_le 225199388 le_rfl

end PooledCost.Isolated
