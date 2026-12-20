import Tariff

open AkitaMajorization Finset

private def k (j : Bool) : ℝ := if j then 7 else 5
private def c (j : Bool) : ℝ := if j then 2 else 1
private def x (i : ℕ) : ℝ := if i = 0 then 3 else 2
private def y (i : ℕ) : ℝ := if i = 0 then 4 else 1

example :
    (∑ i ∈ range 2, max 0 ((x i * tariff k c (x i)) ^ 4 - 1)) ≤
      ∑ i ∈ range 2, max 0 ((y i * tariff k c (y i)) ^ 4 - 1) := by
  have dom : ∀ m ≤ 2, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i := by
    intro m hm
    interval_cases m <;> norm_num [sum_range_succ, x, y]
  have dx : AntitoneOn x (Set.Iio 2) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    interval_cases i <;> interval_cases j <;> norm_num [x] at *
  have dy : AntitoneOn y (Set.Iio 2) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    interval_cases i <;> interval_cases j <;> norm_num [y] at *
  refine sum_tariff_excess ?_ dom dom dx dy dx ?_ ?_ ?_ ?_
  · intro j
    cases j <;> norm_num [c]
  · intro i hi
    interval_cases i <;> norm_num [x]
  · intro i hi
    interval_cases i <;> norm_num [y]
  · intro i hi j
    interval_cases i <;> cases j <;> norm_num [x, k]
  · intro i hi j
    interval_cases i <;> cases j <;> norm_num [y, k]

private theorem two_branches (u : ℝ) :
    tariff k c u = max (1 / (5 - u)) (2 / (7 - u)) := by
  apply le_antisymm
  · refine sup'_le _ _ fun j _ => ?_
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' (fun j => c j / (k j - u)) (mem_univ false))
      (le_sup' (fun j => c j / (k j - u)) (mem_univ true))

example :
    tariff k c 2 = 2 / 5 ∧ tariff k c 3 = 1 / 2 ∧ tariff k c 4 = 1 ∧
    (∑ i ∈ range 2, max 0 ((x i * tariff k c (x i)) ^ 4 - 1)) = 65 / 16 ∧
    (∑ i ∈ range 2, max 0 ((y i * tariff k c (y i)) ^ 4 - 1)) = 255 := by
  norm_num [sum_range_succ, x, y, two_branches, max_def]
