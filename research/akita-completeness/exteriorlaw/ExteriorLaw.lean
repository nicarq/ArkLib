import Mathlib

open Finset

namespace AkitaExteriorLaw

variable {I J : Type*} [Fintype I] [Fintype J]

theorem lastTest (cost limit : ℝ → ℝ) (centers : Set ℝ) (r : ℝ)
    (mem : r ∈ centers) (greatest : ∀ x ∈ centers, x ≤ r)
    (a : Antitone cost) (b : Monotone limit) :
    (∀ x ∈ centers, limit x < cost x) ↔ limit r < cost r := by
  constructor
  · exact fun h => h r mem
  · intro h x hx
    exact lt_of_le_of_lt (b (greatest x hx)) (lt_of_lt_of_le h (a (greatest x hx)))

theorem columnAntitone (f : ℝ → ℝ) (inc : Monotone f) (e m : ℝ)
    (lo : 0 ≤ m) (hi : m < 6) :
    Antitone (fun r : ℝ => (6-m)*f ((6*e-m*r)/(6-m))) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (inc (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hab lo) _) (by linarith))) (by linarith)

theorem clippedSum (a : I → ℝ) (k : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hk : 0 ≤ k) (high : k ≤ ∑ i, a i) :
    k ≤ ∑ i, min k (a i) := by
  by_cases h : ∀ i, a i ≤ k
  · simpa only [min_eq_right (h _)] using high
  push Not at h
  obtain ⟨i, hi⟩ := h
  have one := single_le_sum (f := fun j => min k (a j))
    (fun j _ => le_min hk (ha j)) (mem_univ i)
  rwa [min_eq_left hi.le] at one

theorem budgetClip (a b : I → ℝ) (k : ℝ)
    (gap : ∑ i, b i < k) (bad : k ≤ ∑ i, a i) :
    k - ∑ i, b i ≤ ∑ i, min (k - ∑ j, b j) (max 0 (a i-b i)) := by
  refine clippedSum _ _ (fun _ => le_max_left _ _) (by linarith) ?_
  have h := sum_le_sum (s := univ) fun i _ => le_max_right (0:ℝ) (a i-b i)
  rw [sum_sub_distrib] at h
  linarith

theorem conditionalEnvelope (u x y : I → ℝ) (f : ℝ → ℝ)
    (conc : ConcaveOn ℝ Set.univ f) (mono : Monotone f)
    (mass : ∑ i, u i = 1) (pos : ∀ i, 0 ≤ u i)
    (cover : ∀ i, y i ≤ f (x i)) (budget : ℝ) (h : ∑ i, u i*x i ≤ budget) :
    ∑ i, u i*y i ≤ f budget := by
  have hs := conc.le_map_sum (t := univ) (w := u) (p := x)
    (fun i _ => pos i) mass (by simp)
  simp only [smul_eq_mul] at hs
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cover i) (pos i)).trans
    (hs.trans (mono h))

theorem groupPrice (u x : I → ℝ) (f : ℝ → ℝ)
    (conv : ConvexOn ℝ Set.univ f) (strict : StrictMono f)
    (mass : ∑ i, u i = 1) (pos : ∀ i, 0 ≤ u i)
    (cap : ℝ) (h : ∑ i, u i*f (x i) ≤ f cap) :
    ∑ i, u i*x i ≤ cap := by
  have hs := conv.map_sum_le (t := univ) (w := u) (p := x)
    (fun i _ => pos i) mass (by simp)
  simp only [smul_eq_mul] at hs
  exact strict.le_iff_le.mp (hs.trans h)

theorem familyContradiction (x y z : I → ℝ) (u v w k : ℝ)
    (bad : k < ∑ i, (x i + y i + z i)) (hx : ∑ i, x i ≤ u)
    (hy : ∑ i, y i ≤ v) (hz : ∑ i, z i ≤ w) (budget : u + v + w ≤ k) :
    False := by
  simp only [sum_add_distrib] at bad
  linarith

def avg (w x : I → ℝ) : ℝ := ∑ i, w i * x i

def cov (w x y : I → ℝ) : ℝ :=
  avg w (fun i => x i*y i) - avg w x * avg w y

theorem replicas (w x y : I → ℝ) (mass : ∑ i, w i = 1) :
    (∑ i, w i * ∑ l, w l * ((x i-x l)*(y i-y l))) = 2*cov w x y := by
  have inner (i : I) :
      (∑ l, w l * ((x i-x l)*(y i-y l))) =
      (x i*y i - x i*avg w y) - (y i*avg w x - avg w (fun l => x l*y l)) := by
    calc
      _ = ∑ l, ((w l*(x i*y i) - x i*(w l*y l)) -
          (y i*(w l*x l) - w l*(x l*y l))) := sum_congr rfl (fun _ _ => by ring)
      _ = _ := by simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, mass, one_mul, avg]
  simp_rw [inner]
  unfold cov avg
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, mass, one_mul]
  ring

theorem centered (w x : I → ℝ) (mass : ∑ i, w i = 1) :
    avg w (fun i => (x i-avg w x)^2) = cov w x x := by
  have point (i : I) : w i*(x i-avg w x)^2 =
      w i*(x i*x i) - 2*(w i*x i)*avg w x + w i*(avg w x)^2 := by ring
  unfold cov
  rw [avg]
  simp_rw [point]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, mass, one_mul, avg]
  ring

theorem covarianceOfSum (w : I → ℝ) (z : J → I → ℝ) :
    cov w (fun i => ∑ j, z j i) (fun i => ∑ j, z j i) =
      ∑ j, ∑ k, cov w (z j) (z k) := by
  have add (x : J → I → ℝ) : avg w (fun i => ∑ j, x j i) = ∑ j, avg w (x j) := by
    simp only [avg, mul_sum]
    exact sum_comm
  have expand (i : I) :
      (∑ j, z j i)*(∑ k, z k i) = ∑ j, ∑ k, z j i*z k i := by
    rw [sum_mul]
    simp only [mul_sum]
  unfold cov
  simp_rw [expand]
  rw [add (fun j i => ∑ k, z j i*z k i), add z]
  simp_rw [show ∀ j, avg w (fun i => ∑ k, z j i*z k i) =
    ∑ k, avg w (fun i => z j i*z k i) from fun j => add (fun k i => z j i*z k i)]
  rw [sum_mul]
  simp only [sum_sub_distrib, mul_sum]

theorem diagonal (w x : I → ℝ) (s : ℝ)
    (second : avg w (fun i => (x i)^2) ≤ s) :
    cov w x x ≤ s := by
  simp only [cov, ← sq]
  exact (sub_le_self _ (sq_nonneg _)).trans second

theorem pairBudget [DecidableEq J] (w : I → ℝ) (z : J → I → ℝ) (d : J → ℝ)
    (cross : ℝ) (each : ∀ j, avg w (fun i => (z j i)^2) ≤ d j)
    (rest : ∑ j, ∑ k ∈ univ.erase j, cov w (z j) (z k) ≤ cross) :
    cov w (fun i => ∑ j, z j i) (fun i => ∑ j, z j i) ≤ (∑ j, d j) + cross := by
  rw [covarianceOfSum]
  have h (j : J) := add_sum_erase univ (fun k => cov w (z j) (z k)) (mem_univ j)
  calc
    _ = ∑ j, (cov w (z j) (z j) + ∑ k ∈ univ.erase j, cov w (z j) (z k)) :=
      sum_congr rfl (fun j _ => (h j).symm)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum fun j _ => diagonal w (z j) (d j) (each j)) rest

theorem tail (w x : I → ℝ) (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (k u : ℝ) (mean : avg w x ≤ u) (gap : u < k) :
    (∑ i, if k ≤ x i then w i else 0)*(k-u)^2 ≤ cov w x x := by
  rw [← centered w x mass, avg, sum_mul]
  apply sum_le_sum
  intro i _
  split
  next h =>
    apply mul_le_mul_of_nonneg_left _ (pos i)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  next => rw [zero_mul]; exact mul_nonneg (pos i) (sq_nonneg _)

theorem columnPairTail [DecidableEq J] (w : I → ℝ) (z : J → I → ℝ) (d : J → ℝ)
    (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (k u cross : ℝ) (each : ∀ j, avg w (fun i => (z j i)^2) ≤ d j)
    (mean : avg w (fun i => ∑ j, z j i) ≤ u) (gap : u < k)
    (rest : ∑ j, ∑ l ∈ univ.erase j, cov w (z j) (z l) ≤ cross) :
    (∑ i, if k ≤ ∑ j, z j i then w i else 0)*(k-u)^2 ≤ (∑ j, d j) + cross :=
  (tail w _ pos mass k u mean gap).trans (pairBudget w z d cross each rest)

theorem averagedGoal (bad raw joint : ℝ)
    (outside : bad ≤ 4/10000) (variance : raw * (63/100)^2 ≤ 51/100000 + 9/10000)
    (transfer : joint ≤ bad + (200/199)*raw) :
    joint < 4/1000 := by linarith

theorem spreadTail (p : ℝ)
    (grid : p*(1 - 300*128*99/2^32)*(1-325840/1000000)^2 ≤ 14356/10^9) :
    p < 32/1000000 := by linarith

theorem fixedMomentObstruction :
    (11:ℝ)/2500 * 6100^4 < 6261051968431 ∧
      (11:ℝ)/2500*(1-18563/1000000-514/1000000) > 4316/1000000 := by norm_num

theorem adaptiveMomentObstruction :
    (1:ℝ)/200 * 6800^4 < 12*10^12 ∧
      (1:ℝ)/200*(1-(86^2*8*104*1513)/281856^2-210*128*99/2^32) > 4410/1000000 :=
  by norm_num

end AkitaExteriorLaw
