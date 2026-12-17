import Mathlib

open Finset Real

noncomputable section

namespace SignMoment

private theorem mixedPowers (x y : ℝ) (a b : ℕ) (h : Even (a+b)) :
    x^a*y^b + x^b*y^a ≤ x^(a+b)+y^(a+b) := by
  have hab : 0 ≤ (|x|^a-|y|^a)*(|x|^b-|y|^b) := by
    rcases le_total |x| |y| with l|l
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) l _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) l _))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) l _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) l _))
  have bound := add_le_add (le_abs_self (x^a*y^b)) (le_abs_self (x^b*y^a))
  simp only [abs_mul, abs_pow] at bound
  rw [← h.pow_abs x, ← h.pow_abs y, pow_add, pow_add]
  linarith

theorem difference (x y t : ℝ) (n : ℕ) (h : Even n) (delta : x-y = 2*t) :
    t*(x^(n+1)-y^(n+1)) ≤ t^2*(n+1:ℝ)*(x^n+y^n) := by
  let f := fun i : ℕ => x^i*y^(n-i)
  have H : ∑ i ∈ range (n+1), (f i+f (n+1-1-i)) ≤ ∑ _i ∈ range (n+1), (x^n+y^n) := by
    apply sum_le_sum
    intro i hi
    have le : i ≤ n := by simpa using mem_range.mp hi
    have e : i+(n-i)=n := by omega
    have b := mixedPowers x y i (n-i) (by rwa [e])
    rw [e] at b
    unfold f
    rw [Nat.add_sub_cancel, show n-(n-i)=i by omega]
    exact b
  rw [sum_add_distrib, sum_range_reflect f] at H
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at H
  rw [← geom_sum₂_mul, delta, Nat.add_sub_cancel]
  unfold f at H
  linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg t)]

def spin (b : Bool) : ℝ := if b then 1 else -1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def value (a : ι → ℝ) (s : ι → Bool) := ∑ i, a i * spin (s i)

def flip (i : ι) (s : ι → Bool) := Function.update s i (!s i)

theorem flipSum (i : ι) (f : (ι → Bool) → ℝ) : ∑ s, f (flip i s) = ∑ s, f s := by
  have inv : Function.Involutive (flip i) := by
    intro s
    funext j
    by_cases h : j = i
    · subst j
      simp [flip]
    · simp [flip,h]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ inv) f

theorem flipValue (i : ι) (a : ι → ℝ) (s : ι → Bool) :
    value a s - value a (flip i s) = 2 * (a i * spin (s i)) := by
  unfold value
  rw [← sum_sub_distrib, sum_eq_single i]
  · cases h : s i <;> simp [flip, spin,h] <;> ring
  · intro j _ h
    simp [flip,h]
  · simp

theorem singleIndex (i : ι) (a : ι → ℝ) (n : ℕ) (hn : Even n) :
    ∑ s, (a i * spin (s i) * value a s^(n+1)) ≤
      a i^2 * (n+1:ℝ) * ∑ s, value a s^n := by
  let f := fun s : ι → Bool => a i * spin (s i) * value a s^(n+1)
  let g := fun s : ι → Bool => value a s^n
  have sign (s : ι → Bool) : spin (flip i s i) = -spin (s i) := by
    cases h : s i <;> simp [spin,flip,h]
  have point (s : ι → Bool) :
      f s + f (flip i s) ≤ a i^2 * (n+1:ℝ) * (g s+g (flip i s)) := by
    have d := difference _ _ _ n hn (flipValue i a s)
    have sq : (a i * spin (s i))^2 = a i^2 := by
      cases s i <;> simp [spin]
    rw [sq] at d
    unfold f g
    rw [sign]
    linarith
  have hs := sum_le_sum (s := univ) fun s _ => point s
  rw [sum_add_distrib, flipSum, ← mul_sum, sum_add_distrib, flipSum] at hs
  unfold f g at hs
  linarith

theorem momentStep (a : ι → ℝ) (n : ℕ) (hn : Even n) :
    ∑ s, value a s^(n+2) ≤
      (∑ i, a i^2) * (n+1:ℝ) * ∑ s, value a s^n := by
  have hs := sum_le_sum (s := univ) fun i _ => singleIndex i a n hn
  rw [sum_comm] at hs
  simp only [← sum_mul] at hs
  simp_rw [show ∀ s, value a s^(n+2) = (∑ i, a i * spin (s i)) * value a s^(n+1)
    from fun s => by rw [pow_succ, mul_comm]; rfl]
  exact hs

def pairs : ℕ → ℕ
  | 0 => 1
  | p+1 => (2*p+1)*pairs p

theorem scalarMoment (a : ι → ℝ) (p : ℕ) :
    ∑ s, value a s^(2*p) ≤
      (pairs p : ℝ) * (∑ i, a i^2)^p * Fintype.card (ι → Bool) := by
  induction p with
  | zero => simp [pairs]
  | succ p ih =>
    rw [Nat.mul_succ]
    refine le_trans (momentStep a (2*p) (even_two_mul p)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
    rw [pairs, pow_succ]
    push_cast
    exact le_of_eq (by ring)

theorem ratio : (pairs 26 : ℝ) ≤ exp (-26) * 53^26 := by
  have count : pairs 26 = 2980227913743310874726229193921875 := by decide
  have upper := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 26
  have eq : exp 26 = exp 1 ^ 26 := by simp
  rw [count, Real.exp_neg, eq, inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact le_trans (mul_le_mul_of_nonneg_left upper (by positivity)) (by norm_num)

def rowSize (a : ι → ℝ) := ∑ i, a i^2

theorem normMoment (a : ι → ℝ) :
    ∑ s, (value a s^2 / rowSize a)^26 ≤
      (pairs 26 : ℝ) * Fintype.card (ι → Bool) := by
  classical
  by_cases h : rowSize a = 0
  · simp only [h, div_zero, zero_pow (by decide : 26 ≠ 0), sum_const_zero]
    positivity
  have pos : 0 < rowSize a := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h)
  simp_rw [div_pow, ← pow_mul]
  rw [← sum_div]
  apply (div_le_iff₀ (pow_pos pos _)).mpr
  unfold rowSize
  exact (scalarMoment a 26).trans (le_of_eq (by ring))

theorem mixTail {α β : Type*} [Fintype α] [Fintype β] (w : β → ℝ) (f : β → α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (hf : ∀ i s, 0 ≤ f i s)
    (bound : ∀ i, ∑ s, (f i s)^26 ≤ (pairs 26 : ℝ) * Fintype.card α) :
    ∑ s, (if 53 < ∑ i, w i * f i s then (1:ℝ) else 0) ≤ exp (-26) * Fintype.card α := by
  have j (s : α) : (if 53 < ∑ i, w i * f i s then (1:ℝ) else 0)*53^26 ≤
      ∑ i, w i*(f i s)^26 := by
    have hh := (convexOn_pow (𝕜 := ℝ) 26).map_sum_le (t := univ)
      (w := w) (p := fun i => f i s) (fun i _ => hw i) mass (fun i _ => hf i s)
    simp only [smul_eq_mul] at hh
    refine le_trans ?_ hh
    split
    · rename_i h
      rw [one_mul]
      exact pow_le_pow_left₀ (by norm_num) h.le _
    · rw [zero_mul]
      positivity
  have b := sum_le_sum (s := univ) fun s _ => j s
  rw [← sum_mul, sum_comm] at b
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 53^26)
  apply b.trans
  simp_rw [← mul_sum]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (bound i) (hw i)).trans ?_
  rw [← sum_mul, mass, one_mul]
  exact (mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

theorem vectorTail {β : Type*} [Fintype β] (w : β → ℝ) (a : β → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (T : ℝ) (ht : T = ∑ i, w i * rowSize (a i)) (pos : 0 < T) :
    ∑ s, (if 53*T < ∑ i, w i * (value (a i) s)^2 then (1:ℝ) else 0) ≤
      exp (-26) * Fintype.card (ι → Bool) := by
  let p := fun i => w i * rowSize (a i) / T
  let f := fun i s => value (a i) s^2 / rowSize (a i)
  have hn (i : β) : 0 ≤ rowSize (a i) := sum_nonneg fun _ _ => sq_nonneg _
  have hmass : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div, ← ht, div_self pos.ne']
  have hp (i : β) : 0 ≤ p i :=
    div_nonneg (mul_nonneg (hw i) (hn i)) pos.le
  have hf (i : β) (s : ι → Bool) : 0 ≤ f i s := div_nonneg (sq_nonneg _) (hn i)
  have same (s : ι → Bool) :
      ∑ i, p i * f i s = (∑ i, w i * value (a i) s^2) / T := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    unfold p f
    by_cases z : rowSize (a i) = 0
    · have all := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => (a i j)^2)
          (fun j _ => sq_nonneg _)).mp z
      have van : a i = 0 := by
        ext j
        simpa using all j (mem_univ j)
      simp [van, value]
    field_simp
  refine le_trans ?_ (mixTail p f hp hmass hf fun i => normMoment (a i))
  apply le_of_eq
  apply sum_congr rfl
  intro s _
  simp only [same, lt_div_iff₀ pos]

end SignMoment
