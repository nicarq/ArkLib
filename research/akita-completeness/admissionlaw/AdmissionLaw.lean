import Mathlib

open Finset

namespace AkitaAdmissionLaw

theorem orthogonalSigns {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]
    (s : T → I → ℝ) (v : I → ℝ)
    (orth : ∀ i j, ∑ t, s t i * s t j = if i = j then (Fintype.card T : ℝ) else 0) :
    ∑ t, (∑ i, s t i * v i)^2 = Fintype.card T * ∑ i, (v i)^2 := by
  calc
    _ = ∑ t, ∑ i, ∑ j, (s t i * s t j) * (v i * v j) := by
      apply sum_congr rfl
      intro t _
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (∑ t, s t i * s t j) * (v i * v j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = _ := by
      simp [orth, mul_sum, sq]

theorem averagedGram {U I : Type*} [Fintype U] [Fintype I] [DecidableEq I]
    (mat : U → I → I → ℝ) (x : I → ℝ) (a : ℝ)
    (h : ∀ i j, ∑ u, mat u i j = if i = j then a else 0) :
    ∑ u, ∑ i, ∑ j, mat u i j * (x i * x j) = a * ∑ i, (x i)^2 := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  simp [sq]

theorem orbitHit {T : Type*} [Fintype T] [Nonempty T] (y : T → ℝ) (cap : ℝ)
    (avg : ∑ t, y t ≤ (Fintype.card T : ℝ) * cap) :
    ∃ t, y t ≤ cap := by
  by_contra! h
  have strict : ∑ _t : T, cap < ∑ t, y t :=
    sum_lt_sum_of_nonempty univ_nonempty (fun t _ => h t)
  simp only [sum_const, card_univ, nsmul_eq_mul] at strict
  exact (not_lt_of_ge avg) strict

theorem orbitMass {T Ω : Type*} [Fintype T] [Nonempty T] [Fintype Ω]
    (move : T → Equiv.Perm Ω) (y : Ω → ℝ) (cap : ℝ)
    (avg : ∀ x, ∑ t, y (move t x) ≤ (Fintype.card T : ℝ) * cap) :
    (Fintype.card Ω : ℝ) ≤
      Fintype.card T * ∑ x, if y x ≤ cap then (1 : ℝ) else 0 := by
  let hit (x : Ω) : ℝ := if y x ≤ cap then 1 else 0
  calc
    _ = ∑ _ : Ω, (1 : ℝ) := by simp
    _ ≤ ∑ x, ∑ t, hit (move t x) := by
      apply sum_le_sum
      intro x _
      obtain ⟨u, hu⟩ := orbitHit (fun t => y (move t x)) cap (avg x)
      have hx : hit (move u x) = 1 := ite_eq_left hu
      rw [← hx]
      apply single_le_sum _ (mem_univ u)
      intro t _
      unfold hit
      split <;> norm_num
    _ = ∑ _t : T, ∑ x, hit x := by
      rw [sum_comm]
      exact sum_congr rfl (fun t _ => Equiv.sum_comp (move t) hit)
    _ = _ := by simp [hit]

theorem symmetricHinge (d x : ℝ) :
    max (d+x) 0 + max (d-x) 0 = 2 * max d 0 + max (|x| - |d|) 0 := by
  simp only [abs_eq_max_neg]
  grind

theorem hingeExcess (x a : ℝ) :
    4*a*max (|x|-a) 0 ≤ x^2 := by
  rcases le_total (|x|-a) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact sq_nonneg _
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (|x|-2*a), sq_abs x]

theorem chordCap (c h b e x : ℝ) (hc : c ≤ h) (hb : 0 < b)
    (short : e ≤ b → b*x ≤ b*c + e*(h-c)) (fixed : x ≤ h) :
    x ≤ c + e/b*(h-c) := by
  have hh : b*x ≤ b*c + e*(h-c) := by
    rcases le_total e b with h₁ | h₁
    · exact short h₁
    · nlinarith [mul_le_mul_of_nonneg_left fixed hb.le,
        mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hc)]
  field_simp
  linarith

theorem signPair (u z : ℝ) :
    2*|z| ≤ |u+z| + |u-z| := by
  have h := abs_sub (u+z) (u-z)
  rw [show u+z-(u-z) = 2*z by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact h

theorem fourthToFirst (x a : ℝ) (ha : 0 ≤ a) :
    3*a^2*x^2 ≤ x^4 + 2*a^3*|x| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x)
    (show 0 ≤ |x|+2*a by positivity)) (sq_nonneg (|x|-a))
  rw [← sq_abs x, show x^4 = |x|^4 by rw [show 4 = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  linarith

theorem cutFirst (a m v k : ℝ) (ha : 0 < a) (hk : k = a^2)
    (fourth : 3*a^2*v ≤ k*v + 2*a^3*m) : v ≤ a*m := by
  rw [hk] at fourth
  apply le_of_mul_le_mul_left _ (show 0 < 2*a^2 by positivity)
  linarith

theorem lowerSide (p m ell d v : ℝ) (hm : 0 ≤ m)
    (pair : ell ≤ 2*m+d) (cs : m^2 ≤ p*(v+d^2)) :
    (max (ell-d) 0)^2 ≤ 4*p*(v+d^2) := by
  have h : max (ell-d) 0 ≤ 2*m := max_le (by linarith) (by linarith)
  have hsq := pow_le_pow_left₀ (le_max_right (ell-d) 0) h 2
  nlinarith

theorem fourthBudget :
    (1 + (128/31-1)/(12/25 : ℝ)) *
      (1 + (31*30/(128*127*(12/25)))/(31/128)^2) < 23 := by norm_num

theorem combineTests (p e w g c : ℝ) (hg : 0 ≤ g)
    (he : c ≤ e) (gate : g*(p-c) ≤ w) : g*(p-e) ≤ w := by
  exact (mul_le_mul_of_nonneg_left (by linarith : p-e ≤ p-c) hg).trans gate

theorem gateFloor (p w : ℝ) (hit : 1/512 ≤ p)
    (one : (9927/10000)*(p - 148352/1000000000) ≤ w) :
    1791598/1000000000 ≤ w := by linarith

theorem squareStep {x u v : ℝ} {n : ℕ}
    (h : x^n ≤ u) (pos : 0 ≤ x) (step : u^2 ≤ v) : x^(n*2) ≤ v := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg pos _) h 2).trans step

theorem exhaustion (q : ℝ) (hq : 0 ≤ q) (hp : 1791598/1000000000 ≤ 1-q) :
    q^4096 ≤ 646/1000000 := by
  have h₀ : q^1 ≤ 998208402/1000000000 := by rw [pow_one]; linarith
  have h₁ := squareStep (v := 996420014/1000000000) h₀ hq (by norm_num)
  have h₂ := squareStep (v := 992852845/1000000000) h₁ hq (by norm_num)
  have h₃ := squareStep (v := 985756772/1000000000) h₂ hq (by norm_num)
  have h₄ := squareStep (v := 971716414/1000000000) h₃ hq (by norm_num)
  have h₅ := squareStep (v := 944232790/1000000000) h₄ hq (by norm_num)
  have h₆ := squareStep (v := 891575562/1000000000) h₅ hq (by norm_num)
  have h₇ := squareStep (v := 794906983/1000000000) h₆ hq (by norm_num)
  have h₈ := squareStep (v := 631877112/1000000000) h₇ hq (by norm_num)
  have h₉ := squareStep (v := 399268685/1000000000) h₈ hq (by norm_num)
  have h₁₀ := squareStep (v := 159415483/1000000000) h₉ hq (by norm_num)
  have h₁₁ := squareStep (v := 25413297/1000000000) h₁₀ hq (by norm_num)
  have h₁₂ := squareStep (v := 646/1000000) h₁₁ hq (by norm_num)
  simp only [Nat.reduceMul] at h₁₂
  exact h₁₂

theorem fixedInput (p q : ℝ) (hit : 1/512 ≤ p) (hq : 0 ≤ q)
    (one : (9927/10000)*(p - 148352/1000000000) ≤ 1-q) :
    q^4096 ≤ 646/1000000 := exhaustion q hq (gateFloor p (1-q) hit one)

theorem tilted (q s : ℝ) (hq : 0 ≤ q) (hs : s < 1) (n : ℕ) :
    q^n ≤ Real.exp (n * ((s^2-(1-q))/(1-s))) := by
  have hx : q ≤ Real.exp ((s^2-(1-q))/(1-s)) := by
    have hh : (1-s)*(1+(q-(1-s))/(1-s)) = q := by field_simp; ring
    have hl := mul_le_mul (show 1-s ≤ Real.exp (-s) by linarith [Real.add_one_le_exp (-s)])
      (Real.add_one_le_exp ((q-(1-s))/(1-s))) (by
        rw [add_comm]
        apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hs)
        exact hh.symm ▸ hq) (Real.exp_pos _).le
    rw [add_comm _ (1 : ℝ), hh, ← Real.exp_add] at hl
    convert hl using 2
    field_simp
    ring
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hq hx _

theorem geomIdentity (q : ℝ) (n : ℕ) :
    q^n + (∑ i ∈ range n, q^i)*(1-q) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

theorem tangent (q r a b : ℝ) (n : ℕ) (hq : 0 ≤ q) (hr : 0 < r) (ha : 0 ≤ a)
    (touch : a*r^n + b*(1-r) = 1) (slope : b*r = n*(a*r^n)) :
    1 ≤ a*q^n + b*(1-q) := by
  have hx : -2 ≤ q/r - 1 := by linarith [div_nonneg hq hr.le]
  have h := one_add_mul_le_pow hx n
  rw [show 1+(q/r-1) = q/r by ring, div_pow] at h
  have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ a*r^n by positivity)
  rw [show a*r^n*(q^n/r^n) = a*q^n by field_simp] at hb
  have hm : a*r^n*(1+n*(q/r-1)) = a*r^n+b*(q-r) := by
    rw [show a*r^n*(1+n*(q/r-1)) = a*r^n+n*(a*r^n)*(q/r-1) by ring, ← slope]
    field_simp
  linarith

theorem chargeSelection (q g x a b : ℝ) (n : ℕ) (hq : 0 ≤ q)
    (mass : q^n+g*(1-q) = 1) (hx : 0 ≤ x) (cap : x ≤ 1-q)
    (ha : 1 ≤ a) (line : 1 ≤ a*q^n+b*(1-q)) :
    q^n+g*x ≤ a*q^n+b*x := by
  rcases le_total g b with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h hx,
      mul_le_mul_of_nonneg_right ha (pow_nonneg hq n)]
  · linarith [mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr h)]

theorem jointLoss (q x a b r η loss : ℝ) (n : ℕ)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (cap : x ≤ 1-q)
    (hr : 0 < r) (ha : 1 ≤ a) (he : η ≤ 1)
    (touch : a*r^n + b*(1-r) = 1) (slope : b*r = n*(a*r^n))
    (localLoss : loss ≤ q^n+(∑ i ∈ range n, q^i)*(η*(1-q)+(1-η)*x)) :
    loss ≤ η+(1-η)*(a*q^n+b*x) := by
  have line := tangent q r a b n hq hr (by linarith) touch slope
  have cost := chargeSelection q _ x a b n hq (geomIdentity q n) hx cap ha line
  linarith [mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr he),
    congrArg (fun y : ℝ => η*y) (geomIdentity q n)]

theorem averageLoss {I : Type*} [Fintype I] (w u x c : I → ℝ) (a b η : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hη : 0 ≤ η) (mass : ∑ i, w i ≤ 1)
    (hc : ∀ i, c i ≤ η+(1-η)*(a*u i+b*x i)) :
    ∑ i, w i*c i ≤ η+(1-η)*(a*∑ i, w i*u i + b*∑ i, w i*x i) := by
  calc
    _ ≤ ∑ i, w i*(η+(1-η)*(a*u i+b*x i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i)
    _ = (∑ i, w i)*η+(1-η)*(a*∑ i, w i*u i + b*∑ i, w i*x i) := by
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right mass hη]

theorem gramTrace {I : Type*} [Fintype I] (e : I → ℝ)
    (he : ∀ i, 0 ≤ e i) (paired : ∀ i, 2 * e i ≤ ∑ j, e j) :
    2 * ∑ i, (e i)^2 ≤ (∑ i, e i)^2 := by
  rw [mul_sum, sq, sum_mul]
  apply sum_le_sum
  intro i _
  nlinarith [mul_le_mul_of_nonneg_left (paired i) (he i)]

theorem finiteFourth {I : Type*} [Fintype I] (w z : I → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : 0 < a)
    (bound : ∑ i, w i*(z i)^4 ≤ a^2 * ∑ i, w i*(z i)^2) :
    ∑ i, w i*(z i)^2 ≤ a * ∑ i, w i*|z i| := by
  apply cutFirst a _ _ (a^2) ha rfl
  calc
    _ ≤ (∑ i, w i*(z i)^4) + 2*a^3 * ∑ i, w i*|z i| := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      linarith [mul_le_mul_of_nonneg_left (fourthToFirst (z i) a ha.le) (hw i)]
    _ ≤ _ := by gcongr

theorem weightedCut {I : Type*} [Fintype I] (w y z : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (flip : ∑ i, w i * |y i - 2*z i| = ∑ i, w i * |y i|) :
    ∑ i, w i*|z i| ≤ ∑ i, w i*|y i| := by
  have h : 2 * ∑ i, w i*|z i| ≤
      (∑ i, w i * |y i|) + ∑ i, w i * |y i - 2*z i| := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hh := signPair (y i - z i) (z i)
    rw [sub_add_cancel, show y i - z i - z i = y i - 2*z i by ring] at hh
    linarith [mul_le_mul_of_nonneg_left hh (hw i)]
  linarith

theorem weightedHinge {I : Type*} [Fintype I] (w x : I → ℝ) (d : ℝ)
    (symm : ∑ i, w i * max (d+x i) 0 = ∑ i, w i * max (d-x i) 0)
    (total : ∑ i, w i = 1) :
    2 * ∑ i, w i * max (d+x i) 0 =
      2*max d 0 + ∑ i, w i * max (|x i|-|d|) 0 := by
  rw [two_mul, show 2*max d 0 = (∑ i, w i)*(2*max d 0) by rw [total, one_mul]]
  conv_lhs => rhs; rw [symm]
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [← mul_add, symmetricHinge, mul_add])

theorem averagedFloor {T Ω : Type*} [Fintype T] [Nonempty T] [Fintype Ω] [Nonempty Ω]
    (move : T → Equiv.Perm Ω) (y : Ω → ℝ) (cap p q : ℝ)
    (number : Fintype.card T = 512)
    (avg : ∀ x, ∑ t, y (move t x) ≤ (Fintype.card T : ℝ) * cap)
    (rate : (∑ x, if y x ≤ cap then (1 : ℝ) else 0) = Fintype.card Ω * p)
    (hq : 0 ≤ q) (one : (9927/10000)*(p - 148352/1000000000) ≤ 1-q) :
    q^4096 ≤ 646/1000000 := by
  apply fixedInput p q _ hq one
  have h := orbitMass move y cap avg
  rw [number, rate] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Ω : ℝ) by positivity)
  linarith

theorem hingeMonotone (x a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
    max (x+a) 0 + max (x-a) 0 ≤ max (x+b) 0 + max (x-b) 0 := by
  rw [symmetricHinge, symmetricHinge, abs_of_nonneg ha, abs_of_nonneg (ha.trans hb)]
  gcongr

theorem exchange (low high small large : ℝ) (more : high ≤ low) (gain : small ≤ large) :
    low*small + high*large ≤ low*large + high*small := by
  linarith [mul_nonneg (sub_nonneg.mpr more) (sub_nonneg.mpr gain)]

theorem rectangleBudget (m s : ℕ) (hm : m ≤ 4) (hs : s ≤ 103) :
    9*m*224*(6*256+4) + 192*224 + s*224*2*256 ≤ 24274432 := by omega

theorem lightColumn (m : ℕ) (hm : m ≤ 13) :
    9*6*224*(6*256+4) + 192*224 + 512*62*m^2 ≤ 24035584 := by
  have h : m^2 ≤ 13^2 := Nat.pow_le_pow_left hm 2
  omega

theorem rowCost (n L : ℕ) (hn : n ≤ L) : 2*31*n^2 ≤ 62*L*n := by
  have h := Nat.mul_le_mul_right n hn
  rw [sq, mul_assoc 62]
  omega

theorem adaptiveBudget (t z p c : ℕ)
    (h : t+z ≤ 11*1695000+1472000 ∨ t+z ≤ 12*1676400)
    (hp : p ≤ 12*224*(6*256+4)) (hc : c ≤ 192*224) :
    t + z + p + c ≤ 24300000 := by omega

theorem partitionCost {I : Type*} [Fintype I] (u t c : I → ℝ)
    (hit : ∀ i, t i + c i ≤ u i) (z : ℝ) (bound : z ≤ ∑ i, c i) :
    (∑ i, t i) + z ≤ ∑ i, u i := by
  calc
    _ ≤ (∑ i, t i) + ∑ i, c i := by gcongr
    _ = ∑ i, (t i + c i) := (sum_add_distrib).symm
    _ ≤ _ := sum_le_sum (fun i _ => hit i)

end AkitaAdmissionLaw
