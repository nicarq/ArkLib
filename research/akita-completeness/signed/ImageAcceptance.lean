import ImageTariff

open AkitaMajorization Finset

private def k (j : Bool) : ℝ := if j then 8 else 6
private def c (j : Bool) : ℝ := if j then 7 else 4
private def x (i : ℕ) : ℝ := if i = 0 then 4 else 2
private def y (i : ℕ) : ℝ := if i = 0 then 5 else 1

example :
    (∑ i ∈ range 2, (x i * tariff k c (x i)) ^ 4 * (x i * y i)) ≤
      ∑ i ∈ range 2, (y i * tariff k c (y i)) ^ 4 * (x i * y i) := by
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
  have nx : ∀ i < 2, 0 ≤ x i := by intro i _; unfold x; split <;> norm_num
  have ny : ∀ i < 2, 0 ≤ y i := by intro i _; unfold y; split <;> norm_num
  refine charge_with_prices ?_ nx ny dx dy
  intro m hm
  have sub : Set.Iio m ⊆ Set.Iio 2 := Set.Iio_subset_Iio hm
  refine sum_tariff_fourth ?_ (fun t ht => dom t (ht.trans hm))
    (fun t ht => dom t (ht.trans hm)) (dx.mono sub) (dy.mono sub)
    (dx.mono sub) (fun i hi => nx i (hi.trans_le hm))
    (fun i hi => ny i (hi.trans_le hm)) ?_ ?_
  · intro j
    cases j <;> norm_num [c]
  · intro i _ j
    cases j <;> unfold x <;> split <;> norm_num [k]
  · intro i _ j
    cases j <;> unfold y <;> split <;> norm_num [k]
