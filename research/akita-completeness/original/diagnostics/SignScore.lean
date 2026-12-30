import EntropyLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Overflow

private def splitFee (x : ℝ) := min |x| (x ^ 2 / 2)

private theorem branch_exp (a x : ℝ) :
    (Real.exp (a + x - splitFee x) + Real.exp (a - x - splitFee x)) / 2 ≤
      Real.exp a := by
  have h : Real.cosh x ≤ Real.exp (splitFee x) := by
    rw [splitFee, Monotone.map_min Real.exp_monotone]
    apply le_min _ (Real.cosh_le_exp_half_sq x)
    rw [Real.cosh_eq]
    linarith only [Real.exp_le_exp.mpr (le_abs_self x),
      Real.exp_le_exp.mpr (neg_le_abs x)]
  calc
    _ = Real.exp (a - splitFee x) * Real.cosh x := by
      rw [show a + x - splitFee x = a - splitFee x + x by ring,
        show a - x - splitFee x = a - splitFee x + -x by ring,
        Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    _ ≤ Real.exp (a - splitFee x) * Real.exp (splitFee x) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

private def branchMean (f : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, p => f p
  | n + 1, p => (branchMean f n (true :: p) + branchMean f n (false :: p)) / 2

private theorem tree_pay {I : Type} [Fintype I] (gap : List Bool → ℝ)
    (limit : ℝ) (hLimit : 0 ≤ limit)
    (score : I → List Bool → ℝ) (incr : I → List Bool → ℝ)
    (plus : ∀ i p, score i (true :: p) = score i p + incr i p - splitFee (incr i p))
    (minus : ∀ i p, score i (false :: p) = score i p - incr i p - splitFee (incr i p))
    (n : ℕ) (p : List Bool)
    (cap : ∀ l, l.length = p.length + n → gap l ≤ limit)
    (hit : ∀ l, l.length = p.length + n → 0 < gap l → ∃ i, 129 ≤ score i l) :
    branchMean gap n p ≤ (limit / 2^186) * ∑ i, Real.exp (score i p) := by
  induction n generalizing p with
  | zero =>
    rw [branchMean]
    by_cases h : 0 < gap p
    · obtain ⟨i, hi⟩ := hit p rfl h
      have he : (2 : ℝ)^186 ≤ Real.exp (score i p) := by
        rw [← Real.exp_log (by positivity : 0 < (2 : ℝ)), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        linarith only [Real.log_two_lt_d9, hi]
      have hl := he.trans (single_le_sum (f := fun j => Real.exp (score j p))
        (fun j _ => (Real.exp_pos _).le) (mem_univ i))
      refine (cap p rfl).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    exact (le_of_not_gt h).trans (by positivity)
  | succ n ih =>
    rw [branchMean]
    have aux (b : Bool) := ih (b :: p)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cap)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hit)
    refine (div_le_div_of_nonneg_right (add_le_add (aux true) (aux false))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_add, mul_div_assoc, ← sum_add_distrib, Finset.sum_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro i _
    rw [plus, minus]
    exact branch_exp _ _

#print axioms tree_pay

private theorem score_center (w μ e : Fin 512 → ℝ) (m L : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 ≤ m) (cap : ∀ i, w i ≤ m)
    (he : ∀ i, 0 ≤ e i) (total : ∑ i, e i ≤ L)
    (init : ∀ i, μ i ≤ 23196 + e i) :
    ∑ i, w i * (μ i - 23196) ≤ m * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total hm)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (by linarith only [init i] : μ i - 23196 ≤ e i)
    (hw i)).trans (mul_le_mul_of_nonneg_right (cap i) (he i))

private theorem score_detect {u x μ b fee q : ℝ} (miss : 499200000000 < u)
    (center : μ ≤ b) (tilt : 0 < q)
    (fits : u - x + b + (129 + fee) / q ≤ 499200000000) :
    129 ≤ q * (x - μ) - fee := by
  have h : (129 + fee) / q ≤ x - μ := by linarith only [miss, center, fits]
  rw [div_le_iff₀' tilt] at h
  linarith only [h]

set_option maxRecDepth 4096 in
private theorem score_budget {cost remain early later peeled : ℝ}
    (part : cost ≤ remain + 512 * 511 * early + later + peeled)
    (before : early ≤ 1 / 2^173)
    (after : later ≤ 512 * 511 / 2^186 * 4096)
    (exclusions : peeled ≤ 4938 / (1000 * 2^150))
    (rest : remain ≤ 4056 / 2^150) :
    cost < 4061 / 2^150 := by
  have top := add_le_add (add_le_add rest (mul_le_mul_of_nonneg_left before
    (by norm_num : (0 : ℝ) ≤ 512 * 511))) after
  exact lt_of_le_of_lt (part.trans (add_le_add top exclusions)) (by norm_num)

#print axioms score_center
#print axioms score_detect
#print axioms score_budget

private theorem edge_detect {x μ a b fee q : ℝ} (hit : 58302 ≤ x)
    (init : μ ≤ 46392 + a + b) (tilt : 0 < q)
    (unpaid : q * (x - μ) - fee < 129) :
    11910 - (129 + fee) / q < a + b := by
  have h : x - μ < (129 + fee) / q := by
    rw [lt_div_iff₀' tilt]
    linarith only [unpaid]
  linarith only [hit, init, h]

private theorem edge_capacity {I : Type} [Fintype I]
    (left right : I → Fin 512) (w demand : I → ℝ) (e : Fin 512 → ℝ) (L : ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ j, 0 ≤ e j) (total : ∑ j, e j ≤ L)
    (load : ∀ j, ∑ i, ((if left i = j then w i else 0) +
      (if right i = j then w i else 0)) ≤ 1)
    (need : ∀ i, demand i ≤ e (left i) + e (right i)) :
    ∑ i, w i * demand i ≤ L := by
  let paid (i : I) (j : Fin 512) :=
    ((if left i = j then w i else 0) + (if right i = j then w i else 0)) * e j
  calc
    _ ≤ ∑ i, ∑ j, paid i j := by
      apply sum_le_sum
      intro i _
      simpa [paid, add_mul, ite_mul, sum_add_distrib, mul_add] using
        mul_le_mul_of_nonneg_left (need i) (hw i)
    _ = ∑ j, ∑ i, paid i j := sum_comm
    _ ≤ ∑ j, e j := by
      apply sum_le_sum
      intro j _
      unfold paid
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (load j) (he j)).trans (one_mul _).le
    _ ≤ L := total

private theorem edge_limit (n : ℕ) (limit : (n : ℝ) * 11910 ≤ 511 * (9 * 8400)) :
    n ≤ 3243 := by
  by_contra! h
  have hn : (3244 : ℝ) ≤ n := by exact_mod_cast (show 3244 ≤ n by omega)
  linarith only [hn, limit]

#print axioms edge_detect
#print axioms edge_capacity
#print axioms edge_limit

private def halfMove (p : List Bool → ℝ) (w : List Bool) :=
  (p (true :: w) - p (false :: w)) / 2

private def accumulatedCost (p : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | _ :: w => accumulatedCost p w + ((p (true :: w) + p (false :: w)) / 2 - p w) +
      splitFee (halfMove p w)

private def priceScore (p : List Bool → ℝ) (w : List Bool) :=
  p w - p [] - accumulatedCost p w

private theorem price_split (p : List Bool → ℝ) (w : List Bool) (b : Bool) :
    priceScore p (b :: w) = priceScore p w +
      (if b then halfMove p w else -halfMove p w) - splitFee (halfMove p w) := by
  cases b <;> simp only [priceScore, accumulatedCost, halfMove, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem score_capacity (p : List Bool → ℝ) (rest w : List Bool) :
    priceScore p (rest ++ w) ≤ priceScore p w + (rest.length : ℝ) / 2 := by
  induction rest with
  | nil => simp
  | cons b rest ih =>
    have h (x : ℝ) : (if b then x else -x) - splitFee x ≤ 1 / 2 := by
      rw [splitFee, sub_le_iff_le_add, add_min]
      refine le_min ?_ ?_
      · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          linarith only [le_abs_self x, neg_le_abs x]
      · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          linarith only [sq_nonneg (x-1), sq_nonneg (x+1)]
    rw [List.cons_append, price_split, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, h (halfMove p (rest ++ w))]

#print axioms score_capacity

private def stoppedPrice (p : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | b :: w => if 129 ≤ stoppedPrice p w then stoppedPrice p w else priceScore p (b :: w)

private theorem price_stays (p : List Bool → ℝ) (rest w : List Bool)
    (h : 129 ≤ priceScore p w) : 129 ≤ stoppedPrice p (rest ++ w) := by
  induction rest with
  | nil =>
    cases w with
    | nil => simpa [priceScore, accumulatedCost, stoppedPrice] using h
    | cons b w =>
      simp only [List.nil_append, stoppedPrice]
      split <;> assumption
  | cons b rest ih =>
    rw [List.cons_append, stoppedPrice, ite_eq_left ih]
    exact ih

private theorem stopped_split (p : List Bool → ℝ) (w : List Bool) :
    129 ≤ stoppedPrice p w ∨ stoppedPrice p w = priceScore p w := by
  cases w with
  | nil => simp [priceScore, accumulatedCost, stoppedPrice]
  | cons b w =>
    rw [stoppedPrice]
    split
    · exact Or.inl (by assumption)
    · exact Or.inr rfl

private theorem moving_price_pay {I : Type} [Fintype I] (p : I → List Bool → ℝ)
    (cost : List Bool → ℝ) (limit : ℝ) (hlimit : 0 ≤ limit)
    (cap : ∀ w, w.length = 930 → cost w ≤ limit)
    (hit : ∀ w, w.length = 930 → 0 < cost w →
      ∃ i a b, w = a ++ b ∧ 129 + accumulatedCost (p i) b ≤ p i b - p i []) :
    branchMean cost 930 [] ≤ (limit / 2^186) * Fintype.card I := by
  let d (i : I) (w : List Bool) := if 129 ≤ stoppedPrice (p i) w then 0 else halfMove (p i) w
  have step (i : I) (w : List Bool) (b : Bool) :
      stoppedPrice (p i) (b :: w) = stoppedPrice (p i) w +
        (if b then d i w else -d i w) - splitFee (d i w) := by
    by_cases h : 129 ≤ stoppedPrice (p i) w
    · simp [stoppedPrice, h, d, splitFee]
    · rw [stoppedPrice, ite_eq_right h, price_split]
      simp only [d, ite_eq_right h, (stopped_split (p i) w).resolve_left h]
  have hp := tree_pay cost limit hlimit (fun i ↦ stoppedPrice (p i)) d
    (fun i w ↦ by simpa using step i w true)
    (fun i w ↦ by simpa [sub_eq_add_neg] using step i w false) 930 []
    (fun w hw ↦ cap w hw) (by
      intro w hw hc
      obtain ⟨i,a,b,rfl,hb⟩ := hit w hw hc
      exact ⟨i, price_stays (p i) a b (by unfold priceScore; linarith only [hb])⟩)
  simpa [stoppedPrice] using hp

#print axioms moving_price_pay

private theorem additive_floor {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (f : Ω → ℝ) (a : ℝ) (d c : I → Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x) (decomp : ∀ x, f x = a + ∑ i, d i x)
    (center : ∀ i, ∑ x, w x * c i x = 0)
    (limit : ∀ i x, c i x ≤ 7) (z : Ω)
    (mean : ∀ i, ∑ x, w x * d i x = 0)
    (cross : ∀ i j, ∑ x, w x * c i x * d j x = if i = j then d i z else 0) :
    f z ≤ (1 + 7 * Fintype.card I) * ∑ x, w x * f x := by
  have distribute (v : Ω → ℝ) :
      ∑ x, v x * f x = (∑ x, v x) * a + ∑ j, ∑ x, v x * d j x := by
    simp_rw [decomp, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
  have ha : ∑ x, w x * f x = a := by simp [distribute, mass, mean]
  have bound (i : I) : d i z ≤ 7 * a := by
    calc
      d i z = ∑ x, w x * c i x * f x := by
        have h := distribute (fun x ↦ w x * c i x)
        simpa [center, cross] using h.symm
      _ ≤ ∑ x, 7 * (w x * f x) := by
        apply Finset.sum_le_sum
        intro x _
        rw [mul_left_comm 7, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (limit i x) (hf x)) (hw x)
      _ = 7 * a := by rw [← Finset.mul_sum, ha]
  rw [ha, decomp]
  refine (add_le_add le_rfl (Finset.sum_le_sum (fun i _ ↦ bound i))).trans ?_
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms additive_floor

private theorem leaf_capacity (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x)
    (p t : List Bool) :
    f (t ++ p) ≤ 2^t.length * branchMean f t.length p := by
  have nonneg (n : ℕ) (x : List Bool) : 0 ≤ branchMean f n x := by
    induction n generalizing x with
    | zero => exact hf x
    | succ n ih => exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
  induction t using List.reverseRecOn generalizing p with
  | nil => simp [branchMean]
  | append_singleton t b ih =>
    rw [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton, pow_succ, branchMean]
    refine (ih (b :: p)).trans ?_
    rw [mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases b
    · exact le_add_of_nonneg_left (nonneg _ _)
    · exact le_add_of_nonneg_right (nonneg _ _)

#print axioms leaf_capacity

private theorem compare_bound (a : ℝ) (h : 1 ≤ (2 : ℝ) ^ (124 : ℕ) * a) : (4054 : ℝ) / 2^150 < a := by
  norm_num at h ⊢
  linarith only [h]

#print axioms compare_bound

private theorem pair_floor (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x)
    (p t : List Bool) (n : ℕ) (ht : t.length = n)
    (a : ℝ) (flat : branchMean f n p = a)
    (hit : 1 ≤ f (t ++ p)) :
    1 ≤ (2 : ℝ) ^ n * a := by
  have h := hit.trans (leaf_capacity f hf p t)
  rw [ht, flat] at h
  exact h

#print axioms pair_floor

private theorem price_budget (oldBad paid remaining total : ℝ)
    (earlier : oldBad ≤ (512 * 511) * ((1/2^168 : ℝ) + (65 * 44)/2^40958 + 1/2^320 +
      229/2^181 + 512/2^178 + 9/2^174 + 36/2^177 + 2^17/2^188))
    (price : paid ≤ (512 * 511 / 2^186) * 32768)
    (rest : remaining ≤ 4054 / 2^150)
    (split : total ≤ oldBad + paid + remaining) : total ≤ 4056 / 2^150 := by
  have h : (65 * 44 : ℝ) / 2^40958 ≤ 1 / 2^200 := by
    have t : (2 : ℝ)^212 ≤ 2^40958 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 65 * 44) (by positivity) t).trans
      (by norm_num)
  have ht : (2 : ℝ)^200 ≤ 2^320 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hb : oldBad ≤ (512 * 511) * ((1/2^168 : ℝ) + 1/2^200 + 1/2^200 +
      229/2^181 + 512/2^178 + 9/2^174 + 36/2^177 + 2^17/2^188) := by
    refine earlier.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    iterate 5 refine add_le_add ?_ le_rfl
    exact add_le_add (add_le_add le_rfl h) (one_div_le_one_div_of_le (by positivity) ht)
  exact split.trans ((add_le_add (add_le_add hb price) rest).trans (by norm_num))

#print axioms price_budget

end AkitaOriginal.Stock.Overflow
