import SplitMomentLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.CoupledFloor

open SplitMoment

private def weight : ℝ := 5^61 / (6^64 * 2^160)

private theorem amplification : 1 ≤ weight * (2^103)^2 / 2097152 := by
  unfold weight
  norm_num

private theorem growth : (2 : ℝ)^103 ≤ 1.002^36000 := by
  have ha : (1.105 : ℝ) ≤ 1.002^50 := by norm_num
  have hb : (2.71 : ℝ) ≤ 1.105^10 := by norm_num
  have hc : (2 : ℝ)^103 ≤ 2.71^72 := by norm_num
  rw [show 36000 = 50 * 10 * 72 from rfl, pow_mul, pow_mul]
  exact hc.trans (pow_le_pow_left₀ (by norm_num)
    (hb.trans (pow_le_pow_left₀ (by norm_num) ha 10)) 72)

private abbrev Draw := Attempt 2 × Endpoint

private def highEvent (e : Prop) (g : Draw → Prop) (u : Draw → ℝ) (y : Draw) : ℝ :=
  flag (e ∧ g y ∧ 36000 ≤ u y)

private theorem threshold (e : Prop) (g : Draw → Prop) (u : Draw → ℝ)
    (hu : ∀ y, e → g y → u y ≤ 213024) :
    mean (fun y => flag (e ∧ g y) * u y) ≤
      36000 * mean (fun y => flag (e ∧ g y)) + 177024 * mean (highEvent e g u) := by
  rw [← mean_scale, ← mean_scale, ← mean_add]
  refine mean_mono fun y => ?_
  unfold highEvent flag
  by_cases he : e ∧ g y
  · by_cases hz : 36000 ≤ u y
    · simp only [he.1,he.2,hz,and_self,↓reduceIte,one_mul,mul_one]
      linarith only [hu y he.1 he.2]
    simp only [he.1,he.2,hz,and_self,and_false,↓reduceIte,one_mul,mul_one,mul_zero,add_zero]
    exact le_of_not_ge hz
  have hz : ¬(e ∧ g y ∧ 36000 ≤ u y) := fun h => he ⟨h.1,h.2.1⟩
  simp only [he,hz,↓reduceIte,zero_mul,mul_zero,add_zero,le_refl]

variable {I : Type} (T : Test I) (i : I)

private def product (x : Prefix) (y : Draw) : ℝ :=
  T.other x i * T.response x i y.1 * T.opening x i y.2

private theorem average (x : Prefix) : mean (product T i x) = combined T x i := by
  unfold product combined
  rw [mean_prod_left]
  simp only [mean_scale, mean_right]

private theorem one_term {x : Prefix} (hi : i ∈ T.events) {d t : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hw : d * weight ≤ T.weight x i)
    (hm : 2^103 * t ≤ combined T x i) :
    2 * 0.0089 * t - 0.0089^2 - (1-d) ≤ min 1 (integral T x (pair2 T)) := by
  have ht' : t^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht hu 2
  have hn := sq_nonneg (t - 0.0089)
  have bound : d * t^2 ≤ integral T x (pair2 T) := by
    have hc : 0 ≤ 2^103 * t := mul_nonneg (by norm_num) ht
    calc
      d * t^2 ≤ d * t^2 * (weight * (2^103)^2 / 2097152) :=
        le_mul_of_one_le_right (mul_nonneg hd (sq_nonneg _)) amplification
      _ = d * weight * ((2^103 * t)^2 / 2097152) := by ring
      _ ≤ T.weight x i * (combined T x i ^ 2 / 2097152) :=
        mul_le_mul hw (div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hm 2)
          (by norm_num)) (by positivity) (T.nonneg x i)
      _ ≤ integral T x (pair2 T) := by
        refine single_le_sum (f := fun j => T.weight x j * pair2 T x j) (fun j _ => ?_) hi
        exact mul_nonneg (T.nonneg x j) (by unfold pair2; positivity)
  refine le_min ?_ ?_
  · linarith only [ht',hn,hd₁]
  · linarith only [hn,bound,mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr ht')]

private theorem charge {x : Prefix} (hi : i ∈ T.events)
    (e : Prop) (g : Draw → Prop) (u : Draw → ℝ) (d : ℝ)
    (hd : e → 0 ≤ d ∧ d ≤ 1)
    (hw : e → d * weight ≤ T.weight x i)
    (hp : ∀ y, e → 0 ≤ product T i x y)
    (hv : ∀ y, e → g y → 36000 ≤ u y → 1.002^36000 ≤ product T i x y) :
    2 * 0.0089 * mean (highEvent e g u) - 0.0089^2 * flag e - flag e * (1-d) ≤
      min 1 (integral T x (pair2 T)) := by
  let : Nonempty Draw := ⟨zeroAttempt _,fun _ _ => ⟨0,by decide⟩⟩
  by_cases he : e
  · rw [show flag e = 1 by simp [flag,he], mul_one, one_mul]
    refine one_term T i hi (hd he).1 (hd he).2
      (avg_nonneg fun y => flag_nonneg _) (mean_bound ?_) (hw he) ?_
    · intro y
      unfold highEvent flag
      split <;> simp
    rw [← average, ← mean_scale]
    apply mean_mono
    intro y
    unfold highEvent flag
    split
    · rename_i h
      rw [mul_one]
      exact growth.trans (hv y he h.2.1 h.2.2)
    rw [mul_zero]
    exact hp y he
  have hn : 0 ≤ integral T x (pair2 T) :=
    integral_nn T x _ fun _ => by unfold pair2; positivity
  have hz : highEvent e g u = fun _ => 0 := by
    funext y
    simp [highEvent,flag,he]
  rw [hz,mean_const]
  simpa [flag,he] using le_min zero_le_one hn

private def floorCost : ℝ := 1 / 2^66
private def deletion : ℝ := 1 / 2^100

private theorem strict : floorCost < 0.0089^2*(0.925/2^52) - deletion := by
  norm_num [floorCost,deletion]

attribute [local irreducible] floorCost deletion

private theorem accounting {e g z t a b : ℝ} (start : 0.925 ≤ 2^52 * e)
    (keep : 0.995 * e ≤ g) (value : 37596 * g ≤ z)
    (top : z ≤ 36000 * g + 177024 * t)
    (lost : a ≤ deletion)
    (price : 2 * 0.0089 * t - 0.0089^2 * e - a ≤ b) :
    floorCost < b := by
  have he : 0.925 / 2^52 ≤ e :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 2^52)).mpr start
  have he' : 0 ≤ e := le_trans (by norm_num) he
  have ht : 0.0089 * e ≤ t := by linarith only [he',keep,value,top]
  have h : 0.0089^2 * e - a ≤ b := by linarith only [price,ht]
  have h' : 0.0089^2*(0.925/2^52) - deletion ≤ b := by
    exact (sub_le_sub (mul_le_mul_of_nonneg_left he (sq_nonneg (0.0089:ℝ))) lost).trans h
  exact strict.trans_le h'

attribute [local irreducible] mean

private theorem obstruction (hi : i ∈ T.events)
    (E : Prefix → Prop) (G : Prefix → Draw → Prop) (U : Prefix → Draw → ℝ)
    (d : Prefix → ℝ)
    (start : 0.925 ≤ 2^52 * mean (fun x => flag (E x)))
    (keep : 0.995 * mean (fun x => flag (E x)) ≤
      mean (fun x => mean fun y => flag (E x ∧ G x y)))
    (value : 37596 * mean (fun x => mean fun y => flag (E x ∧ G x y)) ≤
      mean (fun x => mean fun y => flag (E x ∧ G x y) * U x y))
    (top : ∀ x y, E x → G x y → U x y ≤ 213024)
    (lost : mean (fun x => flag (E x) * (1-d x)) ≤ deletion)
    (hd : ∀ x, E x → 0 ≤ d x ∧ d x ≤ 1)
    (hw : ∀ x, E x → d x * weight ≤ T.weight x i)
    (hp : ∀ x y, E x → 0 ≤ product T i x y)
    (hv : ∀ x y, E x → G x y → 36000 ≤ U x y → 1.002^36000 ≤ product T i x y) :
    floorCost < caps T (pair2 T) := by
  have ht := mean_mono fun x => threshold (E x) (G x) (U x) (top x)
  rw [mean_add, mean_scale, mean_scale] at ht
  have hc := mean_mono fun x =>
    charge T i hi (E x) (G x) (U x) (d x) (hd x) (hw x) (hp x) (hv x)
  rw [mean_sub,mean_sub,mean_scale,mean_scale] at hc
  have h := accounting (e := mean fun x => flag (E x))
    (g := mean fun x => mean fun y => flag (E x ∧ G x y))
    (z := mean fun x => mean fun y => flag (E x ∧ G x y) * U x y)
    (t := mean fun x => mean (highEvent (E x) (G x) (U x)))
    (a := mean fun x => flag (E x) * (1 - d x))
    (b := mean fun x => min 1 (integral T x (pair2 T)))
    start keep value ht lost hc
  exact h

end AkitaOriginal.Stock.CoupledFloor
