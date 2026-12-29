import Principal

open Finset

noncomputable section

namespace AkitaOriginal.Stock

theorem negative_corner (a x w r : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    2 * (x - 2 * a * w) * r ≤
      x ^ 2 + r ^ 2 + if r < 0 then 4 * a ^ 2 else 0 := by
  split
  next hr =>
    have h := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha (sub_nonneg.mpr hw')) hr.le
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos hx hr.le, sq_nonneg x,
      sq_nonneg (2 * a + r)]
  next hr =>
    have h := mul_nonneg (mul_nonneg ha hw) (le_of_not_gt hr)
    linarith only [h, sq_nonneg (x - r)]

variable {I : Type} [Fintype I]

def rowLengthSq (R : I → I → ℝ) (i : I) : ℝ := ∑ j, R i j ^ 2

def gramLoss (p : I → Bool) (R : I → I → ℝ) : ℝ :=
  ∑ i, if p i then ∑ j, (if p j then R i j else 2 * R i j) ^ 2 else R i i ^ 2

def signCorrection (a : ℝ) (X W : I → I → ℝ) (i j : I) : ℝ :=
  X i j - 2 * a * W i j

theorem upper_rows (p : I → Bool) (R S : I → I → ℝ)
    (hR : ∀ i j, R i j = R j i) (hS : ∀ i j, S i j = S j i)
    (hQ : ∀ i j, p i = false → p j = false → i ≠ j → R i j = 0) :
    ∑ i, ∑ j, S i j * R i j =
      ∑ i, if p i then ∑ j, S i j * (if p j then R i j else 2 * R i j)
        else S i i * R i i := by
  classical
  let f := fun i j => if p i then (0 : ℝ) else if p j then S i j * R i j else 0
  have swap : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := Finset.sum_comm
  have e (i j : I) :
      S i j * R i j - f i j + f j i =
        if p i then S i j * (if p j then R i j else 2 * R i j)
        else if j = i then S i i * R i i else 0 := by
    cases hi : p i <;> cases hj : p j
    · by_cases h : j = i
      · subst j
        simp [f, hi]
      · simp [f, hi, hj, h, hQ i j hi hj (Ne.symm h)]
    · have h : j ≠ i := fun he => by
        rw [he, hi] at hj
        contradiction
      simp [f, hi, hj, h]
    · simp [f, hi, hj, hS j i, hR j i]
      ring
    · simp [f, hi, hj]
  have k := Finset.sum_congr (s₁ := (univ : Finset I)) rfl fun i _ =>
    Finset.sum_congr (s₁ := (univ : Finset I)) rfl fun j _ => e i j
  rw [show (∑ i, ∑ j, S i j * R i j) =
      ∑ i, ∑ j, (S i j * R i j - f i j + f j i) by
        simp only [sum_add_distrib, sum_sub_distrib, ← swap, sub_add_cancel]]
  rw [k]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : p i <;> simp

def cornerLoss (p : I → Bool) (R : I → I → ℝ) : ℝ :=
  ∑ i, if p i then 0 else if R i i < 0 then 1 else 0

theorem joint_gram (a : ℝ) (ha : 0 ≤ a) (p : I → Bool)
    (R X W : I → I → ℝ) (y : I → ℝ)
    (hR : ∀ i j, R i j = R j i)
    (hQ : ∀ i j, p i = false → p j = false → i ≠ j → R i j = 0)
    (hS : ∀ i j, signCorrection a X W i j = signCorrection a X W j i)
    (hx : ∀ i, 0 ≤ X i i) (hw : ∀ i, 0 ≤ W i i) (hw' : ∀ i, W i i ≤ 1)
    (hsq : ∀ i, rowLengthSq (signCorrection a X W) i =
      rowLengthSq X i + 4 * a ^ 2 * W i i)
    (hrow : ∀ i, rowLengthSq X i + 2 * a * y i +
      (if p i then 2 * a ^ 2 * W i i else 0) ≤
        ∑ j, signCorrection a X W i j * R i j)
    (hneg : cornerLoss p R ≤ 2) :
    (∑ i, rowLengthSq X i) + 4 * a * ∑ i, y i ≤ gramLoss p R + 8 * a ^ 2 := by
  classical
  let S := signCorrection a X W
  let e := fun i => if p i then 2 * a ^ 2 * W i i else 0
  have upper : 2 * (∑ i, ∑ j, S i j * R i j) ≤
      gramLoss p R + (∑ i, rowLengthSq X i) + 2 * (∑ i, e i) +
        4 * a ^ 2 * cornerLoss p R := by
    rw [upper_rows p R S hR hS hQ]
    unfold gramLoss cornerLoss
    simp only [mul_sum, ← sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    cases hi : p i
    · simp only [e, hi, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      have d : X i i ^ 2 ≤ rowLengthSq X i :=
        Finset.single_le_sum (f := fun j => X i j ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ i)
      have h := negative_corner a (X i i) (W i i) (R i i) ha (hx i) (hw i) (hw' i)
      simp only [S, signCorrection]
      split <;> rename_i hsign <;> simp only [hsign, ↓reduceIte] at h <;> linarith
    · let u := fun j => if p j then R i j else 2 * R i j
      have h : 2 * (∑ j, S i j * u j) ≤ (∑ j, u j ^ 2) + rowLengthSq S i := by
        unfold rowLengthSq
        rw [mul_sum, ← sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by linarith only [sq_nonneg (u j - S i j)]
      rw [show rowLengthSq S i = _ from hsq i] at h
      simp only [e, hi, ↓reduceIte, mul_zero, add_zero, u] at h ⊢
      linarith only [h]
  have low : (∑ i, rowLengthSq X i) + 2 * a * ∑ i, y i + (∑ i, e i) ≤
      ∑ i, ∑ j, S i j * R i j := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hrow i
  have hfinal := mul_le_mul_of_nonneg_left hneg (sq_nonneg a)
  linarith only [low, upper, hfinal]

theorem extra_plane_price (q b v d₀ d f₀ f g c J n : ℝ)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hv : q * (5 / 28) + b ≤ v)
    (hlarge : c * n ≤ J)
    (hd : d ≤ d₀ + (5 / 28) * (J - c * n) - 2 * g * n)
    (hf : f ≤ f₀ + J - 2 * g ^ 2 * n) :
    q * d + b * f ≤ q * d₀ + b * f₀ + v * J -
      n * (v * c + 2 * q * g + b * (2 * g ^ 2 - c)) := by
  have h := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hlarge)
  linarith only [h, mul_le_mul_of_nonneg_left hd hq, mul_le_mul_of_nonneg_left hf hb]

end AkitaOriginal.Stock
