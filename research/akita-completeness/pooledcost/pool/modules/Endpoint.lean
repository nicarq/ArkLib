import Pool.Standalone
import Pool.AbsoluteCeiling
import Mathlib.Algebra.BigOperators.Fin

namespace PooledCost.Referee

private def atom : Prefix 1 where
  raw := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  W j := if j = 0 then 7726610880 else 0
  xD := 4 / 5
  pass _ := true
  C _ j := if j = 0 then 512000000000 else 0

private def law : Reached 1 1 where
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp
  history _ := atom

private theorem floor_value : V atom = 7726610880 := by
  simp [V, atom, apply_ite Nat.cast]

private theorem full (i : Fin 1) : bill atom i = scale := by
  simp [bill, atom, apply_ite Nat.cast]
  norm_num [scale]

theorem ceiling_threshold (k : ℕ) : Ceiling k ↔ 12374771870 ≤ k := by
  constructor
  · intro h
    have limit : 10 ^ 9 * response atom ≤ (k : ℚ) := by
      simpa [law, expected] using h law (fun _ => floor_value.ge)
    have enter (i : Fin 1) : atom.pass i = true := rfl
    have value : atom.xD = 4 / 5 := rfl
    have mass (i : Fin 1) : atom.raw.mass i = 1 := rfl
    norm_num [response, proposal, mean, enter, value, mass, full, allowance, credit, floor_value,
      cutoff, gap, scale, alpha, beta, gamma, multiplier, min_def, max_def] at limit
    by_contra! small
    have step : k ≤ 12374771869 := Nat.le_of_lt_succ small
    have hi : (k : ℚ) ≤ 12374771869 := by exact_mod_cast step
    linarith only [hi, limit]
  · intro hk m n d hv
    exact le_trans (Absolute.ceiling d hv) (by exact_mod_cast hk)

end PooledCost.Referee
