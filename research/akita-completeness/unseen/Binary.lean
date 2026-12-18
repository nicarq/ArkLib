import Prefix

open Finset Module

namespace AkitaBinary

theorem recurrence {V : Type*} {n : ℕ} (next : (Fin n → V) → V) (x y : ℕ → V)
    (hx : ∀ j, x (j+n) = next (fun i => x (j+i)))
    (hy : ∀ j, y (j+n) = next (fun i => y (j+i)))
    (h : ∀ i < n, x i = y i) : x = y := by
  funext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < n
    · exact h j hj
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [Nat.add_comm n, hx, hy]
    exact congrArg next (funext fun i => ih _ (by omega))

theorem stepInjective {K : Type*} [Field K] (a b : K) (ha : a ≠ 0)
    (x y : ℕ → K) (h : ∀ j, a*x (j+1)+b*x j = a*y (j+1)+b*y j)
    (seed : x 0 = y 0) : x = y := by
  funext j
  induction j with
  | zero => exact seed
  | succ j ih =>
    have g := h j
    rw [ih] at g
    exact mul_left_cancel₀ ha (add_right_cancel g)

theorem shiftedCycle (i : ℕ) : (27*(9*i))%11 = i%11 := by omega

theorem repeatLookback (r : ℕ) (hr : 66 ≤ r) :
    (256*(r+11)-16768)%88 = (256*r-16768)%88 := by omega

theorem stripIndex (j : ℕ) (lo : 88 ≤ j) (hi : j < 176) :
    66 ≤ 55+j/8 ∧ 82+j/8 ≤ 103 ∧
      (82+j/8-66)%11 = (55+j/8-66+5)%11 ∧ j+616 < 1408 ∧
      640 ≤ j+616 ∧ (j+616)%88 = j%88 := by omega

theorem tapPeriod (j : ℕ) : (j+616)%11 = j%11 ∧ (j+616)%8 = j%8 := by omega

theorem pathCancellation {V : Type*} [AddCommGroup V] (a b c d e f : V)
    (u : a = b) (v : c = d) (w : e = f) : a-b+c-d+e-f = 0 := by
  rw [u,v,w]
  abel

theorem separate256 {F : Type*} [Field F] [NeZero (2 : F)] (i : F)
    (hi : i^2 = -1) (x : ℕ → F) (period : ∀ j, x (j+16) = -x j)
    (pairs : ∀ j, x (2*j+1) = i*x (2*j))
    (cross : ∀ j, x (2*j+2) = i*x (2*j+1)) (j : ℕ) :
    x j = 0 := by
  have step (k : ℕ) : x (k+1) = i*x k := by
    by_cases h : k%2 = 0
    · simpa only [show 2*(k/2) = k by omega] using pairs (k/2)
    · simpa only [show 2*(k/2)+1 = k by omega, show 2*(k/2)+2 = k+1 by omega]
        using cross (k/2)
  have iter (k : ℕ) : x (j+k) = i^k*x j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, step, ih, pow_succ]
      ring
  have hi16 : i^16 = 1 := by rw [show 16 = 2*8 by decide, pow_mul, hi]; norm_num
  have h := iter 16
  rw [period, hi16, one_mul] at h
  exact (mul_eq_zero.mp (show 2*x j = 0 by linear_combination -h)).resolve_left two_ne_zero

theorem triangular {K : Type*} [Field K] (a b : K) (ha : a ≠ 0)
    (x y : ℕ → K) (start : ∀ j < 6, x j = y j)
    (eq : ∀ j < 16, a*x (j+6)+b*x j = a*y (j+6)+b*y j) :
    ∀ j < 22, x j = y j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hs : j < 6
    · exact start j hs
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hs)
    have g := eq i (by omega)
    rw [ih i (by omega) (by omega)] at g
    rw [Nat.add_comm 6]
    exact mul_left_cancel₀ ha (add_right_cancel g)

theorem packingCount {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (head : A → B) (tail : A → C)
    (decode : ∀ x y, head x = head y → tail x = tail y → x = y) :
    Fintype.card A ≤ Fintype.card B * Fintype.card C := by
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun x => (head x,tail x))
  intro x y h
  exact decode x y (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem dualBudget {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W E P : Submodule F V) (s t : ℕ)
    (hp : finrank F (W ⊓ P : Submodule F V) ≤ s) (he : finrank F E ≤ t) :
    finrank F ((W ⊔ E) ⊓ P : Submodule F V) ≤ s+t := by
  let U : Submodule F V := (W ⊔ E) ⊓ P
  have h₁ := W.finrank_sup_add_finrank_inf_eq U
  have h₂ := W.finrank_sup_add_finrank_inf_eq E
  have h₃ := Submodule.finrank_mono
    (show W ⊔ U ≤ W ⊔ E from sup_le le_sup_left inf_le_left)
  have h₄ := Submodule.finrank_mono
    (show W ⊓ U ≤ W ⊓ P from inf_le_inf_left W inf_le_right)
  change finrank F U ≤ _
  omega

theorem budget (one both other : ℕ)
    (hl : 2*one ≤ both) (hb : both ≤ 2*2048) (ho : other ≤ 255+2047+5*511) :
    one+other ≤ 6905 ∧ both+other ≤ 8953 := by omega

theorem shortCount (n c : ℕ) (hc : c ≤ 5) (hn : n = 8 ∨ n = 4 ∨ n = 2 ∨ n = 1) :
    3*c*n+2 ≤ 32*((n+1)/2) := by
  rcases hn with rfl|rfl|rfl|rfl <;> omega

noncomputable def major (p c x : ℝ) : ℝ := p+c*(x+5/4*x^2)+5/4*x^6

theorem nonnegative (p c x : ℝ) (hp : c/5 ≤ p) (hc : 0 ≤ c) :
    0 ≤ major p c x := by
  unfold major
  linarith only [hp,mul_nonneg hc (sq_nonneg (5*x+2)),sq_nonneg (x^3)]

theorem interval (c x a b : ℝ) (hc : 0 ≤ c) (hu : c ≤ 7/500)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hb' : 1/5 ≤ b)
    (hx : a ≤ x) (hy : x ≤ b) (test : 7/500*(5*b-1) ≤ 5*(1-b)*a^4) :
    c*(5*x-1) ≤ 5*(1-x)*x^4 := by
  calc
    _ ≤ 7/500*(5*b-1) := (mul_le_mul_of_nonneg_left (by linarith : 5*x-1 ≤ 5*b-1) hc).trans
      (mul_le_mul_of_nonneg_right hu (by linarith))
    _ ≤ _ := test
    _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ ha hx 4)
      (by positivity) (by linarith)

theorem reserve (c x : ℝ) (hc : 0 ≤ c) (hu : c ≤ 7/500) (hx : x ≤ 97/100) :
    c*(5*x-1) ≤ 5*(1-x)*x^4 := by
  rcases le_total x (1/5) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)).trans
      (mul_nonneg (by linarith) (by positivity))
  rcases le_total x (28/100) with k|k
  · exact interval c x _ _ hc hu (by norm_num) (by norm_num) (by norm_num) h k (by norm_num)
  rcases le_total x (44/100) with j|j
  · exact interval c x _ _ hc hu (by norm_num) (by norm_num) (by norm_num) k j (by norm_num)
  rcases le_total x (75/100) with v|v
  · exact interval c x _ _ hc hu (by norm_num) (by norm_num) (by norm_num) j v (by norm_num)
  rcases le_total x (96/100) with u|u
  · exact interval c x _ _ hc hu (by norm_num) (by norm_num) (by norm_num) v u (by norm_num)
  exact interval c x _ _ hc hu (by norm_num) (by norm_num) (by norm_num) u hx (by norm_num)

theorem reciprocal (p c x z : ℝ) (hp : c/5 ≤ p) (hc : 0 ≤ c) (hu : c ≤ 7/500)
    (hz : z ≤ 1) (h : (1-x)*(z-p) ≤ c*x) : z ≤ major p c x := by
  unfold major
  rcases le_total x (97/100) with hx|hx
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-x)
    linarith only [h,mul_le_mul_of_nonneg_right (reserve c x hc hu hx) (sq_nonneg x)]
  · have h₆ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 97/100) hx 6
    have he := mul_nonneg hc (show 0 ≤ x+5/4*x^2 by nlinarith)
    linarith only [hz,h₆,he,hp,hc]

theorem support (p c x y : ℝ) (hc : 0 ≤ c) :
    major p c y + (c*(1+5/2*y)+15/2*y^5)*(x-y) ≤ major p c x := by
  have hs : 0 ≤ (x^2+x*y)^2 + 2*(x*y+y^2)^2 + 3*(y^2)^2 := by positivity
  unfold major
  linarith only [mul_nonneg (sq_nonneg (x-y)) hs,mul_nonneg hc (sq_nonneg (x-y))]

theorem average {ι : Type*} [Fintype ι] (p c : ℝ) (w d : ι → ℝ)
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    major p c (∑ i, w i*d i) ≤ ∑ i, w i*major p c (d i) := by
  let y := ∑ i, w i*d i
  let t := c*(1+5/2*y)+15/2*y^5
  calc
    major p c y = (∑ i, w i)*(major p c y-t*y) + (∑ i, w i*d i)*t := by
      rw [hs]
      change _ = 1*(major p c y-t*y)+y*t
      ring
    _ = ∑ i, w i*(major p c y+t*(d i-y)) := by
      rw [sum_mul,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (support p c (d i) y hc) (hw i)

theorem prefixBound {ι : Type*} [Fintype ι] (k a b m w p : ℝ) (weight d : ι → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 < k-a*m) (hc : 0 ≤ b*k/(a*(k-a*m))) (hu : b*k/(a*(k-a*m)) ≤ 7/500)
    (hbase : b*k/(a*(k-a*m))/5 ≤ b*m/(k-a*m))
    (hw : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (hcost : w ≤ m+∑ i, weight i*d i)
    (h : (k-a*w)*p ≤ b*w) :
    p ≤ ∑ i, weight i*major (b*m/(k-a*m)) (b*k/(a*(k-a*m))) (a*d i/(k-a*m)) := by
  have bound := reciprocal _ _ _ _ hbase hc hu hp'
    (AkitaPrefix.normalize k a b m _ w p ha hb hp hg hcost h)
  have eq : a*(∑ i, weight i*d i)/(k-a*m) =
      ∑ i, weight i*(a*d i/(k-a*m)) := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [eq] at bound
  exact bound.trans (average _ _ weight (fun i => a*d i/(k-a*m)) hc hw hs)

theorem fallback (p c x base : ℝ) (hb : p < base) (hc : 0 ≤ c) :
    max base (major p c x) ≤ base+(5*c/4+c^2/(4*(base-p)))*x^2+5/4*x^6 := by
  have gap : 0 < base-p := sub_pos.mpr hb
  have h : p+c*x ≤ base+c^2/(4*(base-p))*x^2 := by
    field_simp
    linarith only [sq_nonneg (2*(base-p)-c*x)]
  apply max_le
  · have hx := mul_nonneg (show 0 ≤ 5*c/4+c^2/(4*(base-p)) by positivity) (sq_nonneg x)
    linarith only [hx,sq_nonneg (x^3)]
  · unfold major
    linarith only [h]

theorem extraPart (r a h x : ℝ) (hr : 0 < r) :
    r*major a h (x/r) = r*a+h*(x+5/4*x^2/r)+5/4*x^6/r^5 := by
  unfold major
  field_simp

theorem fixedRemaining (total m actual residual : ℝ) (h : total ≤ m+actual+residual) :
    total ≤ m+max actual 0+residual := by linarith only [h,le_max_left actual (0:ℝ)]

theorem dropImages (total extra : ℕ)
    (h : total = 464738597680+extra) :
    total ≤ 470000000000 ↔ extra ≤ 5261402320 := by omega

end AkitaBinary
