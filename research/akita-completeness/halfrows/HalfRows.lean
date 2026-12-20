import AdmissionLaw
import Binary
import Direct
import Uniform

open Finset

namespace AkitaHalfRows

theorem selectRow {ι : Type*} (rows : Finset ι) (w : ι → ℕ) (D : ℕ)
    (hr : 0 < rows.card) (hs : ∑ i ∈ rows, w i ≤ D) :
    ∃ i ∈ rows, w i ≤ D / rows.card := by
  by_contra! h
  have hd : D < (D / rows.card + 1) * rows.card :=
    (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have hm : ∑ _i ∈ rows, (D / rows.card + 1) ≤ ∑ i ∈ rows, w i :=
    sum_le_sum fun i hi => h i hi
  rw [sum_const, smul_eq_mul, mul_comm] at hm
  exact (not_lt.mpr (hm.trans hs)) hd

theorem rowDimensions {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype ι] [DecidableEq ι]
    (L : Submodule K V) (P : ι → Submodule K V) (cut : ι → V →ₗ[K] V)
    (inside : ∀ i, P i ≤ L)
    (rows : ∀ i j v, v ∈ P j → cut i v = if j = i then v else 0) :
    ∑ i, Module.finrank K (P i) ≤ Module.finrank K L := by
  let f : ((i : ι) → P i) →ₗ[K] V := {
    toFun := fun v => ∑ i, (v i).val
    map_add' := by intros; simp [sum_add_distrib]
    map_smul' := by intros; simp [smul_sum]
  }
  have readRow (v : (i : ι) → P i) (i : ι) : cut i (f v) = (v i).val := by
    change cut i (∑ j, (v j).val) = _
    rw [map_sum]
    simp_rw [fun j => rows i j (v j).val (v j).property]
    simp
  let g := f.codRestrict L (fun v => L.sum_mem (fun i _ => inside i (v i).property))
  have inj : Function.Injective g := by
    intro x y h
    have eq : f x = f y := congrArg Subtype.val h
    funext i
    apply Subtype.ext
    rw [← readRow, ← readRow, eq]
  simpa only [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj

theorem bothSigns {K : Type*} [Field K] (x y s : K) (hs : s ≠ 0)
    (half : x = 0 ∨ y = 0) (nz : x ≠ 0 ∨ y ≠ 0) :
    x+s*y ≠ 0 ∧ x-s*y ≠ 0 := by
  rcases half with rfl|rfl <;> simp_all

section
variable {K V Z H : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  [AddCommGroup H] [Module K H]
  (obs : V →ₗ[K] Z) (out : V →ₗ[K] H)

theorem freeOnKernel
    (clean : ∀ f : Module.Dual K H, out.dualMap f ∈ LinearMap.range obs.dualMap → f = 0)
    (w : H) : ∃ v, obs v = 0 ∧ out v = w := by
  have surj : Function.Surjective (out.domRestrict (LinearMap.ker obs)) := by
    apply LinearMap.dualMap_injective_iff.mp
    intro f g h
    apply sub_eq_zero.mp
    apply clean
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro v hv
    exact sub_eq_zero.mpr (DFunLike.congr_fun h (⟨v,hv⟩ : LinearMap.ker obs))
  obtain ⟨v,hv⟩ := surj w
  exact ⟨v.val,v.property,hv⟩

theorem halfUniform [Fintype V] [Fintype H] [DecidableEq Z] (a : Z)
    (clean : ∀ f : Module.Dual K H, out.dualMap f ∈ LinearMap.range obs.dualMap → f = 0)
    (cost : H → ℝ) :
    (Fintype.card H : ℝ)*(∑ v : {v // obs v = a}, cost (out v.val)) =
      Fintype.card {v // obs v = a} * (∑ z, cost z) := by
  have acts (t : H) : ∃ e : {v // obs v = a} ≃ {v // obs v = a},
      ∀ v, (1:ℝ) = 1 ∧ out (e v).val = out v.val + t := by
    obtain ⟨e,he⟩ := EarlierSetup.liftToFiber obs.toAddMonoidHom out.toAddMonoidHom
      a (freeOnKernel obs out clean) t
    exact ⟨e,fun v => ⟨rfl,he v⟩⟩
  simpa using EarlierSetup.uniformGroup (fun v : {v // obs v = a} => out v.val)
    (fun _ => 1) acts cost
end

noncomputable def selected (q x : ℝ) (n : ℕ) : ℝ :=
  q^n + (∑ i ∈ range n, q^i)*x

theorem selectedCap (q x : ℝ) (n : ℕ) (hq : 0 ≤ q) (cap : x ≤ 1-q) :
    selected q x n ≤ 1 := by
  unfold selected
  exact (add_le_add_right (mul_le_mul_of_nonneg_left cap (by positivity :
    0 ≤ ∑ i ∈ range n, q^i)) _).trans_eq (AkitaAdmissionLaw.geomIdentity q n)

theorem selectedChord (n : ℕ) (q a x : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 ≤ x) (cap : x ≤ 1-q) :
    (1-a)*(selected q x n-a^n) ≤ max 0 (q-a)+x := by
  let g := ∑ i ∈ range n, q^i
  have eq : selected q x n = q^n+g*x := rfl
  rw [eq]
  rcases le_total ((1-a)*g) 1 with h|h
  · linarith only [AkitaDirect.exhaustionChord n q a hq h1 ha ha1,
      mul_le_mul_of_nonneg_right h hx]
  · have mass : q^n+g*(1-q) = 1 := AkitaAdmissionLaw.geomIdentity q n
    linarith only [mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr h),
      congrArg (fun b => (1-a)*b) mass, le_max_right (0:ℝ) (q-a),
      mul_nonneg (sub_nonneg.mpr ha1) (pow_nonneg ha n)]

theorem truncatedMark (q x t : ℝ) (n : ℕ) (hq : 0 ≤ q) (hx : 0 ≤ x) (ht : t ≤ 1) :
    (t-q)*max 0 (selected q x n-t^n) ≤ x := by
  let g := ∑ i ∈ range n, q^i
  have hg : 0 ≤ g := by unfold g; positivity
  rcases le_total t q with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (le_max_left _ _)).trans hx
  have step : max 0 (selected q x n-t^n) ≤ g*x :=
    max_le (mul_nonneg hg hx) (by unfold selected; unfold g; linarith [pow_le_pow_left₀ hq h n])
  have mass : q^n+g*(1-q) = 1 := AkitaAdmissionLaw.geomIdentity q n
  linarith only [mul_le_mul_of_nonneg_left step (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hg hx),
    congrArg (fun b => b*x) mass, mul_nonneg (pow_nonneg hq n) hx]

theorem reachedLaw {ι : Type*} (s : Finset ι) (w q x : ι → ℝ)
    (a bill marks : ℝ) (n : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i ≤ 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (cap : ∀ i ∈ s, x i ≤ 1-q i) (ha : 0 ≤ a) (ha1 : a < 1)
    (debit : ∑ i ∈ s, w i * max 0 (q i-a) ≤ bill)
    (cost : ∑ i ∈ s, w i * x i ≤ marks) :
    ∑ i ∈ s, w i * selected (q i) (x i) n ≤ a^n + (bill+marks)/(1-a) := by
  rw [div_eq_inv_mul]
  refine AkitaDirect.preselection s w _ (fun i => max 0 (q i-a)+x i) hw hm
    (pow_nonneg ha n) (inv_nonneg.mpr (sub_nonneg.mpr ha1.le)) ?_ ?_
  · intro i hi
    rw [← sub_le_iff_le_add', le_inv_mul_iff₀ (sub_pos.mpr ha1)]
    exact selectedChord _ _ _ _ (hq i hi) (by linarith [hx i hi,cap i hi])
      ha ha1.le (hx i hi) (cap i hi)
  · simp_rw [mul_add, sum_add_distrib]
    exact add_le_add debit cost

theorem proposalCost (q x t scale intercept penalty y : ℝ) (n : ℕ)
    (hq : 0 ≤ q) (hx : 0 ≤ x) (ht : t ≤ 1) (hs : 0 ≤ scale)
    (hn : 0 ≤ penalty) (price : scale*q ≤ intercept+penalty)
    (defy : y = max 0 (selected q x n-t^n)) (cap : y ≤ 1) :
    (scale*t-intercept)*y ≤ penalty+scale*x := by
  have h := truncatedMark q x t n hq hx ht
  rw [← defy] at h
  have y0 : 0 ≤ y := defy.symm ▸ le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_right price y0,
    mul_le_mul_of_nonneg_left cap hn]

theorem normalizeMark (k a b m del w p u : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hg : 0 < k-a*m) (hw : w ≤ m+del)
    (h : (k-a*w)*p ≤ b*w+u) :
    (1-a*del/(k-a*m))*(p-b*m/(k-a*m)) ≤
      b*k/(a*(k-a*m)) * (a*del/(k-a*m)) + u/(k-a*m) := by
  have bound : (k-a*(m+del))*p ≤ b*(m+del)+u := by
    linarith only [h,mul_le_mul_of_nonneg_left hw hb,
      mul_le_mul_of_nonneg_left hw (mul_nonneg ha.le hp)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right bound hg.le]

noncomputable def major (p c L d : ℝ) := AkitaBinary.major p c d + (L-5/4)*d^6

theorem sixthBound (d r : ℝ) (hr : 0 < r) (hd : r ≤ d) :
    d-r ≤ 3125/(46656*r^5)*d^6 := by
  have pos := hr.trans_le hd
  have h := one_add_mul_le_pow (show -2 ≤ 5*d/(6*r)-1 by
    linarith [show 0 < 5*d/(6*r) by positivity]) 6
  rw [show 1+(5*d/(6*r)-1) = 5*d/(6*r) by ring, div_pow] at h
  field_simp at h ⊢
  norm_num at h
  linarith only [h]

theorem charge (p c L d z r u : ℝ) (hp : c/5 ≤ p) (hc : 0 ≤ c) (hu : c ≤ 7/500)
    (hz : z ≤ 1) (hr : 0 < r) (hr1 : r < 1) (hL : 5/4 ≤ L)
    (rate : 507/500*(3125/(46656*r^5)) ≤ (1-r)*(L-5/4))
    (hu0 : 0 ≤ u) (h : (1-d)*(z-p) ≤ c*d+u) :
    z ≤ major p c L d + u/(1-r) := by
  have gap : 0 < 1-r := sub_pos.mpr hr1
  have more := div_nonneg hu0 gap.le
  rcases le_total d r with small|big
  · have shift : u ≤ (1-d)*(u/(1-r)) := by
      calc
        _ = (1-r)*(u/(1-r)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [small]) more
    have bound := AkitaBinary.reciprocal p c d (z-u/(1-r)) hp hc hu
      (by linarith only [hz, more]) (by linarith only [h,shift])
    unfold major
    linarith only [bound, mul_nonneg (sub_nonneg.mpr hL) (by positivity : 0 ≤ d^6)]
  · have rem : 507/500*(d-r) ≤ (1-r)*((L-5/4)*d^6) := by
      linarith only [sixthBound d r hr big,
        mul_le_mul_of_nonneg_right rate (by positivity : 0 ≤ d^6)]
    have base := AkitaBinary.reciprocal p c r (z-u/(1-r)-(L-5/4)*d^6) hp hc hu
      (by linarith only [hz,more,mul_nonneg (sub_nonneg.mpr hL) (by positivity : 0 ≤ d^6)])
      (by
        have back : (1-r)*(u/(1-r)) = u := by field_simp
        have coeff : z-p+c ≤ 507/500 := by linarith only [hz,hu,hp,hc]
        linarith only [h,back,rem,mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr big)])
    unfold major AkitaBinary.major
    unfold AkitaBinary.major at base
    linarith only [base, mul_le_mul_of_nonneg_left big hc,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le big 2) hc,
      pow_le_pow_left₀ hr.le big 6]

theorem average {ι : Type*} [Fintype ι] (p c L : ℝ) (w d : ι → ℝ)
    (hc : 0 ≤ c) (hL : 5/4 ≤ L) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    major p c L (∑ i, w i*d i) ≤ ∑ i, w i*major p c L (d i) := by
  have powers : (∑ i, w i*d i)^6 ≤ ∑ i, w i*(d i)^6 := by
    have h := AkitaBinary.average 0 0 w d le_rfl hw hs
    simp only [AkitaBinary.major, zero_mul, zero_add] at h
    rw [show (∑ i, w i*(5/4*(d i)^6)) = 5/4 * ∑ i, w i*(d i)^6 from by
      rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)] at h
    linarith only [h]
  unfold major
  simp only [mul_add, sum_add_distrib]
  refine add_le_add (AkitaBinary.average p c w d hc hw hs) ?_
  have h := mul_le_mul_of_nonneg_left powers (sub_nonneg.mpr hL)
  rw [mul_sum] at h
  exact h.trans_eq (sum_congr rfl (fun _ _ => by ring))

theorem prefixMark {ι : Type*} [Fintype ι] (k a b m w p r L u : ℝ) (weight d : ι → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 < k-a*m) (hc : 0 ≤ b*k/(a*(k-a*m))) (hu : b*k/(a*(k-a*m)) ≤ 7/500)
    (hbase : b*k/(a*(k-a*m))/5 ≤ b*m/(k-a*m))
    (hr : 0 < r) (hr1 : r < 1) (hL : 5/4 ≤ L)
    (rate : 507/500*(3125/(46656*r^5)) ≤ (1-r)*(L-5/4)) (hu0 : 0 ≤ u)
    (hw : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (hcost : w ≤ m+∑ i, weight i*d i)
    (h : (k-a*w)*p ≤ b*w+u) :
    p ≤ (∑ i, weight i*major (b*m/(k-a*m)) (b*k/(a*(k-a*m))) L (a*d i/(k-a*m))) +
      u/(k-a*m)/(1-r) := by
  have bound := charge _ _ L _ _ r _ hbase hc hu hp' hr hr1 hL rate
    (div_nonneg hu0 hg.le) (normalizeMark k a b m _ w p u ha hb hp hg hcost h)
  have eq : a*(∑ i, weight i*d i)/(k-a*m) =
      ∑ i, weight i*(a*d i/(k-a*m)) := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [eq] at bound
  exact bound.trans (add_le_add_left (average _ _ L weight (fun i => a*d i/(k-a*m)) hc hL hw hs) _)

theorem joint {ι : Type*} (s : Finset ι) (w q x loss : ι → ℝ)
    (a bill marks η : ℝ) (n : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i ≤ 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (cap : ∀ i ∈ s, x i ≤ 1-q i) (ha : 0 ≤ a) (ha1 : a < 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (debit : ∑ i ∈ s, w i * max 0 (q i-a) ≤ bill)
    (cost : ∑ i ∈ s, w i * x i ≤ marks)
    (hnext : ∀ i ∈ s, loss i ≤ (q i)^n +
      (∑ j ∈ range n, (q i)^j)*(η*(1-q i)+(1-η)*x i)) :
    ∑ i ∈ s, w i * loss i ≤ η+(1-η)*(a^n+(bill+marks)/(1-a)) := by
  refine AkitaDirect.preselection s w loss _ hw hm hη (sub_nonneg.mpr hη1) ?_
    (reachedLaw s w q x a bill marks n hw hm hq hx cap ha ha1 debit cost)
  intro i hi
  unfold selected
  linarith only [hnext i hi, congrArg (fun b => η*b) (AkitaAdmissionLaw.geomIdentity (q i) n)]

section Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def debit (n : ℕ) (q a : ℝ) : ℝ := a^n + max 0 (q-a)/(1-a)

noncomputable def forward (w a : ι → ℝ) (raw : ι → κ → ℝ) (j : κ) : ℝ :=
  ∑ i, w i/(1-a i)*raw i j

theorem transport (n : ℕ) (q a w loss : ι → ℝ) (next : κ → ℝ) (raw : ι → κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, 0 ≤ a i ∧ a i < 1)
    (hr : ∀ i j, 0 ≤ raw i j) (mass : ∀ i, ∑ j, raw i j ≤ 1-q i)
    (cost : ∀ j, 0 ≤ next j ∧ next j ≤ 1)
    (step : ∀ i, loss i ≤ selected (q i) (∑ j, raw i j * next j) n) :
    ∑ i, w i * loss i ≤ (∑ i, w i * debit n (q i) (a i)) +
      ∑ j, forward w a raw j * next j := by
  have swap : ∑ j, forward w a raw j * next j =
      ∑ i, w i/(1-a i)*(∑ j, raw i j*next j) := by
    unfold forward
    simp only [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [swap, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let x := ∑ j, raw i j * next j
  have x0 : 0 ≤ x := sum_nonneg fun j _ => mul_nonneg (hr i j) (cost j).1
  have cap : x ≤ 1-q i := (sum_le_sum (s := univ) (fun j _ =>
    mul_le_of_le_one_right (hr i j) (cost j).2)).trans (mass i)
  have gap := sub_pos.mpr (ha i).2
  have h := selectedChord n (q i) (a i) x (hq i) (by linarith only [x0,cap])
    (ha i).1 (ha i).2.le x0 cap
  have line : loss i ≤ debit n (q i) (a i)+x/(1-a i) := by
    unfold debit
    rw [add_assoc, ← add_div, ← sub_le_iff_le_add', le_div_iff₀ gap]
    have st : loss i ≤ selected (q i) x n := step i
    linarith only [h, mul_le_mul_of_nonneg_left st gap.le]
  refine (mul_le_mul_of_nonneg_left line (hw i)).trans_eq ?_
  change _ = _ + w i/(1-a i)*x
  ring

theorem chain (steps : ℕ) (tries : ℕ → ℕ) (q a w loss : ℕ → ι → ℝ)
    (raw : ℕ → ι → ι → ℝ)
    (hw : ∀ t < steps, ∀ i, 0 ≤ w t i) (hq : ∀ t < steps, ∀ i, 0 ≤ q t i)
    (ha : ∀ t < steps, ∀ i, 0 ≤ a t i ∧ a t i < 1)
    (hr : ∀ t < steps, ∀ i j, 0 ≤ raw t i j)
    (mass : ∀ t < steps, ∀ i, ∑ j, raw t i j ≤ 1-q t i)
    (cost : ∀ t < steps, ∀ j, 0 ≤ loss (t+1) j ∧ loss (t+1) j ≤ 1)
    (flow : ∀ t < steps, w (t+1) = forward (w t) (a t) (raw t))
    (step : ∀ t < steps, ∀ i, loss t i ≤
      selected (q t i) (∑ j, raw t i j * loss (t+1) j) (tries t)) :
    ∑ i, w 0 i * loss 0 i ≤
      (∑ t ∈ range steps, ∑ i, w t i * debit (tries t) (q t i) (a t i)) +
      ∑ j, w steps j * loss steps j := by
  let risk := fun t => ∑ i, w t i * loss t i
  have bound : ∑ t ∈ range steps, (risk t-risk (t+1)) ≤
      ∑ t ∈ range steps, ∑ i, w t i * debit (tries t) (q t i) (a t i) := by
    refine sum_le_sum (fun t ht => ?_)
    have h := mem_range.mp ht
    have hstep := transport (tries t) (q t) (a t) (w t) (loss t) (loss (t+1)) (raw t)
      (hw t h) (hq t h) (ha t h) (hr t h) (mass t h) (cost t h) (step t h)
    rw [← flow t h] at hstep
    exact sub_le_iff_le_add.mpr hstep
  rw [sum_range_sub' risk] at bound
  exact sub_le_iff_le_add.mp bound

end Transport
end AkitaHalfRows
