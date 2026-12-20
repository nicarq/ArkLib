
import Local

open Finset

namespace AkitaGeneral

noncomputable def base (p c x : ℝ) : ℝ := p + c * (x + 4/3*x^2)

noncomputable def cubic (x : ℝ) : ℝ := (x + 19/200)*(x - 1/10)*(x - 43/200)

noncomputable def bump (x : ℝ) : ℝ := 9/5 * (cubic x)^2

noncomputable def rate (x : ℝ) : ℝ :=
  18/5 * cubic x * (3*(x-43/200)^2 + 17/20*(x-43/200) + 713/20000)

theorem base_nonneg {p c : ℝ} (hc : 0 ≤ c) (hp : c/5 ≤ p) (x : ℝ) :
    0 ≤ base p c x := by
  unfold base
  linarith only [hp, hc, mul_nonneg hc (sq_nonneg (x + 3/8))]

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := by
  unfold bump
  positivity

theorem rate_bounds {x : ℝ} (lo : 43/200 ≤ x) (hi : x ≤ 99/100) :
    0 ≤ rate x ∧ rate x ≤ 7 := by
  have ht : 0 ≤ x - 43/200 := by linarith
  have ht' : x - 43/200 ≤ 31/40 := by linarith
  have h1 : 0 ≤ x + 19/200 := by linarith
  have h2 : 0 ≤ x - 1/10 := by linarith
  have hm : 0 ≤ cubic x := mul_nonneg (mul_nonneg h1 h2) ht
  have hn : cubic x ≤ (217/200)*(89/100)*(31/40) :=
    mul_le_mul (mul_le_mul (by linarith : x + 19/200 ≤ 217/200)
      (by linarith) h2 (by norm_num)) ht' ht (by norm_num)
  unfold rate
  constructor
  · positivity
  · calc
      _ ≤ (18:ℝ)/5 * ((217/200)*(89/100)*(31/40)) *
          (3*(31/40)^2 + 17/20*(31/40) + 713/20000) := by gcongr
      _ ≤ 7 := by norm_num

theorem supporting {x : ℝ} (lo : 43/200 ≤ x) (hi : x ≤ 99/100) (u : ℝ) :
    bump x + rate x * (u-x) ≤ bump u := by
  have t (z : ℝ) (hz : 43/200 ≤ z) :
      bump x + rate x * (z-x) ≤ bump z := by
    have nonneg : 0 ≤ cubic x := by
      unfold cubic
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hz' : 0 ≤ z + 2*x - 11/50 := by linarith
    unfold bump rate
    have h := mul_nonneg nonneg (mul_nonneg (sq_nonneg (z-x)) hz')
    have k := sq_nonneg (cubic z - cubic x)
    unfold cubic at *
    linarith only [h,k]
  rcases le_total (43/200) u with hau|hau
  · exact t u hau
  have zero : bump (43/200) = 0 := by norm_num [bump, cubic]
  linarith only [t _ le_rfl, zero, bump_nonneg u,
    mul_le_mul_of_nonneg_left hau (rate_bounds lo hi).1]

theorem full_supporting {x : ℝ} (lo : 43/200 ≤ x) (hi : x ≤ 99/100) (u : ℝ) :
    bump x + rate x * (u-x) ≤ 5/2 * u^8 := by
  rcases le_total u (43/200) with h|h
  · have z' : bump (43/200) = 0 := by norm_num [bump,cubic]
    linarith only [z', supporting lo hi (43/200), mul_le_mul_of_nonneg_left h
      (rate_bounds lo hi).1, show 0 ≤ u^8 by positivity]
  have h1 : 0 ≤ u+19/200 := by linarith
  have h2 : 0 ≤ u-1/10 := by linarith
  have h3 : 0 ≤ u-43/200 := by linarith
  have h4 : (u+19/200)*(u-1/10) ≤ u^2 := by linarith
  have h5 : u-43/200 ≤ 50/43*u^2 := by linarith only [sq_nonneg (u-43/100)]
  have h6 : 0 ≤ cubic u := mul_nonneg (mul_nonneg h1 h2) h3
  have h7 : cubic u ≤ u^2*(50/43*u^2) := mul_le_mul h4 h5 h3 (sq_nonneg _)
  refine (supporting lo hi u).trans ?_
  unfold bump
  linarith only [pow_le_pow_left₀ h6 h7 2, show 0 ≤ u^8 by positivity]

theorem reserve {c x : ℝ} (hc : 0 ≤ c) (cap : c ≤ 13/2000) (hi : x ≤ 6/7) :
    c*x^2*(4*x-1)/3 ≤ (1-x)*bump x := by
  rcases le_total x (1/4) with small|big
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by norm_num))
      (mul_nonneg (by linarith) (bump_nonneg x))
  have h := mul_le_mul_of_nonneg_right cap
    (mul_nonneg (sq_nonneg x) (show 0 ≤ 4*x-1 by linarith))
  rcases le_total x (3/10) with first|first
  · have g := mul_le_mul_of_nonneg_right first (bump_nonneg x)
    have r (n : ℕ) := pow_nonneg (sub_nonneg.mpr big) n
    unfold bump cubic at g ⊢
    linarith only [g,h,r 1,r 2,r 3,r 4,r 5,r 6,sq_nonneg (x-139/500)]
  rcases le_total x (1/2) with second|second
  · have g := mul_le_mul_of_nonneg_right second (bump_nonneg x)
    have r (n : ℕ) := pow_nonneg (sub_nonneg.mpr first) n
    unfold bump cubic at g ⊢
    linarith only [g,h,r 1,r 2,r 3,r 4,r 5,r 6]
  have g := mul_le_mul_of_nonneg_right hi (bump_nonneg x)
  have r (n : ℕ) := pow_nonneg (sub_nonneg.mpr second) n
  unfold bump cubic at g ⊢
  linarith only [g,h,r 1,r 2,r 3,r 4,r 5,r 6]

theorem upper_line {x c : ℝ} (lo : 6/7 ≤ x) (hi : x ≤ 99/100) (cap : c ≤ 13/2000) :
    1-7*(1-x)+7*c*x ≤ bump x := by
  have h := supporting (x := 99/100) (by norm_num) le_rfl x
  norm_num [rate, bump, cubic] at h
  unfold bump cubic
  linarith only [h, hi, mul_le_mul_of_nonneg_right cap (show 0 ≤ x by linarith)]

theorem tail_charge {p c x y u : ℝ} (hc : 0 ≤ c) (cap : c ≤ 13/2000)
    (hp : c/5 ≤ p) (hy : y ≤ 1) (hu : 0 ≤ u)
    (line : (1-x)*(y-p) ≤ c*x+u) :
    ∃ t : ℝ, 43/200 ≤ t ∧ t ≤ 99/100 ∧
      y ≤ base p c x + bump t + rate t*(x-t) + 7*u := by
  rcases le_total x (43/200) with low|lo
  · refine ⟨43/200, le_rfl, by norm_num, ?_⟩
    have z : bump (43/200) = 0 := by norm_num [bump,cubic]
    have z' : rate (43/200) = 0 := by norm_num [rate,cubic]
    rw [z,z',zero_mul,add_zero,add_zero]
    unfold base
    apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
    linarith only [line,mul_le_mul_of_nonneg_right low hu,
      mul_nonneg hc (sq_nonneg x),mul_le_mul_of_nonneg_right low (mul_nonneg hc (sq_nonneg x)),hu]
  rcases le_total x (99/100) with hi|high
  · refine ⟨x,lo,hi,?_⟩
    rw [sub_self,mul_zero,add_zero]
    unfold base
    rcases le_total x (6/7) with small|big
    · apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
      linarith only [line,reserve hc cap small,mul_le_mul_of_nonneg_right small hu]
    have room : y-p ≤ 1 := by linarith
    have hx : 0 ≤ x := by linarith
    linarith only [line,upper_line big hi cap,mul_le_mul_of_nonneg_left room
      (sub_nonneg.mpr big),mul_nonneg hc (show 0 ≤ x+4/3*x^2 by positivity)]
  refine ⟨99/100,by norm_num,le_rfl,?_⟩
  have h : 1 ≤ bump (99/100) := by norm_num [bump,cubic]
  linarith only [h,hy,hu,base_nonneg hc hp x,mul_nonneg
    (rate_bounds (x:=99/100) (by norm_num) le_rfl).1 (sub_nonneg.mpr high)]

theorem corrected {v a e t : ℝ} (hv : v ≤ a+e) (he : 0 ≤ e)
    (lo : 43/200 ≤ t) (hi : t ≤ 99/100) :
    bump t + rate t * (v-t) ≤ bump a + 7*e := by
  have h := rate_bounds lo hi
  linarith only [supporting lo hi a, mul_le_mul_of_nonneg_left hv h.1,
    mul_le_mul_of_nonneg_right h.2 he]

theorem sum_correction {ι : Type*} [Fintype ι] {v a e : ι → ℝ} {t : ℝ}
    (hv : ∀ i, v i ≤ a i + e i) (he : ∀ i, 0 ≤ e i)
    (lo : 43/200 ≤ t) (hi : t ≤ 99/100) :
    bump t + rate t * ((∑ i, v i)-t) ≤ bump (∑ i, a i) + 7*(∑ i, e i) :=
  corrected (by simpa only [sum_add_distrib] using sum_le_sum (s:=univ) fun i _ => hv i)
    (sum_nonneg fun i _ => he i) lo hi

theorem combine {ι : Type*} [Fintype ι] (p c y u : ℝ) (w v g : ι → ℝ)
    (hc : 0 ≤ c) (cap : c ≤ 13/2000) (hp : c/5 ≤ p) (hy : y ≤ 1) (hu : 0 ≤ u)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (cost : ∀ i t, 43/200 ≤ t → t ≤ 99/100 → bump t + rate t * (v i-t) ≤ g i)
    (line : (1-∑ i, w i*v i)*(y-p) ≤ c*(∑ i, w i*v i)+u) :
    y ≤ (∑ i, w i*(base p c (v i) + g i)) + 7*u := by
  obtain ⟨t,lo,hi,h⟩ := tail_charge hc cap hp hy hu line
  have h2 := Real.pow_arith_mean_le_arith_mean_pow_of_even univ w v
    (fun i _ => hw i) hs (show Even 2 by decide)
  refine h.trans (add_le_add_left ?_ _)
  calc
    _ ≤ p+c*((∑ i, w i*v i)+4/3*(∑ i, w i*(v i)^2))+bump t+
        rate t*((∑ i, w i*v i)-t) := by
      unfold base
      linarith only [mul_le_mul_of_nonneg_left h2 hc]
    _ = ∑ i, w i * (base p c (v i) + (bump t + rate t*(v i-t))) := by
      conv_lhs =>
        lhs
        lhs
        lhs
        rw [← one_mul p, ← hs]
      conv_lhs =>
        lhs
        rhs
        rw [← one_mul (bump t), ← hs]
      conv_lhs =>
        rhs
        rhs
        rhs
        rw [← one_mul t, ← hs]
      simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl (fun _ _ => by unfold base; ring)
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (add_le_add_right (cost i t lo hi) _) (hw i)

theorem trial {ι : Type*} [Fintype ι] (k a b m v y u : ℝ) (w z g : ι → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hu : 0 ≤ u)
    (gap : 0 < k-a*m) (hc : 0 ≤ b*k/(a*(k-a*m)))
    (cap : b*k/(a*(k-a*m)) ≤ 13/2000)
    (base_floor : b*k/(a*(k-a*m))/5 ≤ b*m/(k-a*m))
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (cost : ∀ i t, 43/200 ≤ t → t ≤ 99/100 →
      bump t + rate t * (a*z i/(k-a*m)/w i-t) ≤ g i)
    (costs : v ≤ m + ∑ i, z i) (line : (k-a*v)*y ≤ b*v+u) :
    y ≤ (∑ i, w i * (base (b*m/(k-a*m)) (b*k/(a*(k-a*m)))
      (a*z i/(k-a*m)/w i) + g i)) + 7*(u/(k-a*m)) := by
  have h := AkitaHalfRows.normalizeMark k a b m _ v y u ha hb hy gap costs line
  have eq : a*(∑ i, z i)/(k-a*m) = ∑ i, w i*(a*z i/(k-a*m)/w i) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    have := hw i
    field_simp
  rw [eq] at h
  exact combine _ _ _ _ w _ g hc cap base_floor hy1 (div_nonneg hu gap.le)
    (fun i => (hw i).le) hs cost h

theorem proposal {ι : Type*} [Fintype ι] (price cost : ι → ℝ) (s q t a : ℝ)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (bound : s*q ≤ ∑ i, cost i) :
    (s*t - a*∑ i, price i) * max 0 (q^4096 - t^4096) ≤
      ∑ i, max 0 (cost i - a*price i) := by
  have he : 0 ≤ ∑ i, max 0 (cost i - a*price i) :=
    sum_nonneg fun i _ => le_max_left _ _
  rcases le_total q t with h|h
  · rw [max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hq h 4096)),mul_zero]
    exact he
  have hy : max 0 (q^4096 - t^4096) ≤ 1 :=
    max_le zero_le_one ((sub_le_self _ (by positivity)).trans (pow_le_one₀ hq hq1))
  have hcost : s*t - a*∑ i, price i ≤ ∑ i, max 0 (cost i - a*price i) := by
    refine (sub_le_sub ((mul_le_mul_of_nonneg_left h hs).trans bound) le_rfl).trans ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  exact (mul_le_mul_of_nonneg_right hcost (le_max_left _ _)).trans (mul_le_of_le_one_right he hy)

theorem raw_debit {ι : Type*} [Fintype ι] (mass price : ι → ℝ)
    (b k v a y d : ℝ) (hm : ∀ i, 0 ≤ mass i) (hs : ∑ i, mass i ≤ 1)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (charge : (k-a*v)*y ≤ d * (∑ i, mass i * price i)) :
    (k-a*v)*y ≤ d*b*v + d * (∑ i, mass i * max 0 (price i - b*v)) := by
  have step : ∑ i, mass i * price i ≤ b*v + ∑ i, mass i * max 0 (price i - b*v) := by
    calc
      _ ≤ ∑ i, mass i * (b*v + max 0 (price i - b*v)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (by linarith only [le_max_right (0:ℝ) (price i-b*v)]) (hm i)
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul]
        exact add_le_add_left (mul_le_of_le_one_left (mul_nonneg hb hv) hs) _
  rw [mul_assoc d b, ← mul_add]
  exact charge.trans (mul_le_mul_of_nonneg_left step hd)

theorem fallback {a b y t d : ℝ} (h : y ≤ a+d) (ht : y ≤ t) (hb : b ≤ a) :
    y ≤ a + min d (max 0 (t-b)) := by
  rw [← min_add_add_left]
  exact le_min h (by linarith only [ht,hb,le_max_right (0:ℝ) (t-b)])

open AkitaCollective

variable {I A : Type*}

theorem polynomial {m : ℕ} {f : (I → A) → ℝ} (hf : Test 1 f) (a : ℕ → ℝ) :
    Test m (fun x => ∑ i ∈ range (m+1), a i * (f x)^i) := by
  apply Test.sum (range (m+1)) (fun i x => a i * (f x)^i)
  intro i hi
  exact Test.scale _ ((hf.power i).raise (by have := mem_range.mp hi; omega))

theorem local_part {v a e : (I → A) → ℝ} (hv : Test 4 v) (ha : Test 2 a)
    (he : Test 12 e) (p c : ℝ) :
    Test 12 (fun x => base p c (v x) + (bump (a x) + 7*e x)) := by
  have offset (b : ℝ) : Test 2 (fun x => a x - b) := by
    simp only [sub_eq_add_neg]
    exact ha.add (Test.const (-b))
  have prod : Test 6 (fun x => cubic (a x)) :=
    ((ha.add (Test.const (19/200))).mul (offset (1/10))).mul (offset (43/200))
  have hv' : Test 12 (fun x => base p c (v x)) :=
    Test.add (Test.const p) (Test.scale c
      ((hv.raise (by decide)).add (Test.scale _ ((hv.power 2).raise (by decide)))))
  exact hv'.add ((Test.scale (9/5) (prod.power 2)).add (Test.scale 7 he))

theorem image [Fintype I] (p c : ℝ) (offset : Fin 8 → ℝ) (term : Fin 8 → I → A → ℝ)
    (a b d : Fin 8 → ℕ → ℝ) :
    let scalar := fun j x => offset j + ∑ i, term j i (x i)
    let poly := fun (m : ℕ) (f : Fin 8 → ℕ → ℝ) (x : I → A) =>
      ∑ j, ∑ i ∈ range (m+1), f j i * (scalar j x)^i
    Test 12 (fun x => base p c (poly 4 a x) + (bump (poly 2 b x) + 7*poly 12 d x)) := by
  intro scalar poly
  have test (m : ℕ) (f : Fin 8 → ℕ → ℝ) : Test m (poly m f) :=
    Test.sum univ _ fun j _ => polynomial (Test.plane (offset j) (term j)) (f j)
  exact local_part (test 4 a) (test 2 b) (test 12 d) p c

theorem integrate {ι : Type*} [Fintype ι]
    (mass y known other debt : ι → ℝ) (baseCost knownBudget otherBudget excess unpaid : ℝ)
    (hm : ∀ i, 0 ≤ mass i)
    (step : ∀ i, y i ≤ known i + other i + debt i)
    (hg : ∑ i, mass i * known i ≤ knownBudget)
    (hr : ∑ i, mass i * other i ≤ otherBudget + excess)
    (hd : ∑ i, mass i * debt i ≤ unpaid) :
    baseCost + ∑ i, mass i * y i ≤
      baseCost + knownBudget + otherBudget + excess + unpaid := by
  have hp := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (step i) (hm i)
  simp only [mul_add, sum_add_distrib] at hp
  linarith only [hp,hg,hr,hd]

theorem clipped_comparison {m r l s b : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (size : l ≤ m^4)
    (cap : b ≤ 1) (bias : b ≤ r*l*s^4) :
    b ≤ (1+r)*m*s := by
  rcases le_total 1 (m*s) with big|small
  · linarith only [big,cap,mul_nonneg hr (mul_nonneg hm hs)]
  have h : l*s^4 ≤ m*s := calc
    _ ≤ m^4*s^4 := by gcongr
    _ = (m*s)^4 := (mul_pow _ _ _).symm
    _ ≤ m*s := pow_le_of_le_one (mul_nonneg hm hs) small (by decide)
  linarith only [bias,mul_le_mul_of_nonneg_left h hr,mul_nonneg hm hs]

theorem pooled {ι : Type*} [Fintype ι] (price cost : ι → ℝ) (a b : ℝ)
    (hp : ∀ i, 0 ≤ price i) (hb : 0 ≤ b) :
    max 0 ((∑ i, max 0 (cost i-a*price i)) - b*(∑ i, price i)) ≤
      ∑ i, max 0 (cost i-(a+b)*price i) := by
  rw [mul_sum, ← sum_sub_distrib]
  refine max_le (sum_nonneg fun _ _ => le_max_left _ _) (sum_le_sum fun i _ => ?_)
  rcases le_total (cost i-a*price i) 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (sub_nonpos.mpr (mul_nonneg hb (hp i))) (le_max_left _ _)
  rw [max_eq_right h]
  linarith only [le_max_right (0:ℝ) (cost i-(a+b)*price i)]

theorem target {fail extra debt : ℝ}
    (bill : fail ≤ 3941497/10^9 + extra + debt)
    (room : extra + debt ≤ 58503/10^9) :
    fail ≤ 1/250 := by linarith

end AkitaGeneral
